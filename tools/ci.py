"""GitHub Actions 用的审计台后端（没有服务器，状态都在 data/*.json 里）。
  python3 tools/ci.py claim            领取：读 ISSUE_* 环境变量，写 data/claims.json
  python3 tools/ci.py add              推荐论文：标题 add <arXiv 编号>，查重、查分类后进待审区 data/proposals.json，
                                       审计台 AI 判断能用 Lean 审计才进待领池（tools/ai_desk.py screen）
  python3 tools/ci.py rerun <dir>      复跑：从提交里取出脚本，在无权限的 job 里逐个运行，结果写 <dir>/rerun.json
  python3 tools/ci.py record <dir>     记录：把提交和复跑结果写进 data/submissions.json
  python3 tools/ci.py review           维护者裁决：评论 /accept 标签列表 或 /reject（只在有争议时需要）
  python3 tools/ci.py expire           过期：超过 LEASE_HOURS 没提交的领取自动释放，并重算全部状态

审核规则（不需要人工）：
  复跑和提交不一致 → 退回，不计分，可以改了再交。
  复跑一致、没有 fail → 自动通过，1 分。
  有 fail → （停收前）这篇论文重新开放为「交叉复核」：另一个人领取，按原文独立重写脚本，对这些结论给出 pass/fail。
            Python 停收后交叉复核没人能做了（CROSS_CHECK_OPEN = False）：等复核的论文直接结案，单人 fail 不确认。
            两个不同的人都判 fail 的结论记为「交叉一致」，严重程度取两人里较轻的一档，两人都按这一档计分；
            交叉一致只是线索，要经 Lean 核实才在网站上算「确认」（见 AUDIT_STANDARD.md）。
            每篇最多 MAX_AUDITORS 人；满员后仍只有一人判 fail 的结论不确认（宁可漏报）。
  Lean 分的倍数见 fame（√引用数 ÷ 3，1～50，里程碑论文保底 20）；BOUNTY 只用于旧的线索分（权重 0）。
  推荐：推荐的论文被确认有实质性问题，推荐人加 RECOMMEND_POINTS 分。
所有命令把要回复给用户的话写到 comment.md；成功的结果另写 comment.quiet，机器人改写进 issue 正文，不发评论、不发邮件。"""
import ast, json, os, re, subprocess, sys, time, urllib.error, urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / 'data'
LEASE_HOURS = 24
MAX_CLAIMS = 50
# 质量闸门：最近 QUALITY_WINDOW 条被审计台 AI 审过的命题里，判 problem 的超过一半（且至少审过 QUALITY_MIN 条），
# 同时只能有 LOW_QUALITY_CAP 篇「还没有命题过审」的论文（领取中的也算），先改好重交再领新的
QUALITY_WINDOW, QUALITY_MIN, LOW_QUALITY_CAP, QUALITY_PER_PAPER, MAX_UNSOLVED_PAPERS = 30, 10, 5, 5, 10
MAX_AUDITORS = 3
CROSS_CHECK_OPEN = False   # Python 审计 2026-12-10 停收，交叉复核也做不了了
POINTS = {'实质性': 10, '轻微': 3, '笔误': 1}
MILD_FIRST = ['笔误', '轻微', '实质性']
PENDING_POINTS = 1
BOUNTY = [(100, 3), (50, 2)]  # 引用数至少这么多 → 确认问题的分数乘以这个倍数
RECOMMEND_POINTS = 5
# 命题状态码的白话（机器人回复里跟在状态码后面）。tools/desk.py 有同一份 CLAIM_STATUS，test_desk 核对两边一致。
# refuted 没确认前只说「按这份 Lean 写法不成立」，不说论文错了（AUDIT_STANDARD：Lean 确认才算）。
STATUS_ZH = {
    'pending': '等审计台 AI 审核',
    'disputed': '审核没通过（原因见 why），照 why 改好后重交',
    'frozen': '审核通过，Lean 写法定下来了；还没人证明它成立，也没人推翻它',
    'proved': '已证明成立：有 Lean 证明，按这份 Lean 写法这条结论成立',
    'refuted': '已被推翻：有 Lean 反例，按这份 Lean 写法这条结论不成立；'
               '还要有独立的第二版证明两版等价，并通过自动关卡（定性、核对版本、重算），才算 Lean 确认的问题',
    'retired': '已作废，不再算数',
    'second': '审计台 AI 照原文盲写的第二版，只用来和原版对照',
}
MAX_ADDS_PER_DAY = 100  # 每人每天（UTC）最多推荐几篇：只防脚本失控刷满待审区，正常推荐碰不到
# Lean 分（L2，见 AUDIT_STANDARD.md 和 docs/LEAN_PROCESS.md）：比线索分严格，按件计。明细在 data/lean_credits.json。
LEAN_POINTS = dict(
    # 统一积分（2026-12-12）：按篇给分，每项都乘知名度倍数（ci.fame）；每人每篇论文每项只算一次。
    # 人只做领取、形式化、提交；审核、第二版、等价是审计台 AI 做的，不计分。全部历史按这套规则重算。
    audit=20,           # 审完一篇论文：覆盖全部结论（审计台 AI 清点），没证完的（open）不超过三分之一，其余都证明或证伪
    main=30,            # 证出论文的主定理（审计台 AI 指出哪条是主定理；证明要过第二版等价）
    problem=30,         # 找到论文的错：自己写的命题被确认有问题（冻结 + 自己的 Lean 反例 + 审计台 AI 盲写的第二版证明等价）
    problem_misprint=5, # 同上，但自动关卡判为笔误（论文本意成立，只是写错了符号、下标、常数）
)
# 指出别人的形式化写错了（misformal 被采纳、命题作废）：核对形式化交给审计台 AI 的审核、第二版和等价，2026-12-13 起不再计分。
# 之前的报告（以报告时间为准，北京时间 2026-12-13 零点以前）保留旧分，显示为「指出形式化写错（旧）」；报告照收，只是不加分。
CORRECT_POINTS = 15
CORRECT_UNTIL = '2026-12-12T16:00:00Z'
FAME_MAX = 50           # 知名度倍数上限（22,500 次引用封顶）
LANDMARK_FAME = 20      # 里程碑论文保底倍数（高引按实际更高算）
# 贡献榜认的分项：现在的规则，加上旧规则的分项（早期记录和以前的明细仍按原样显示）
LEAN_KINDS = set(LEAN_POINTS) | {'correct', 'formalise', 'prove', 'review', 'equiv', 'refute', 'second', 'found', 'refute_misprint', 'second_misprint', 'found_misprint'}
STATUSES = {'pass', 'fail', 'untestable'}
KINDS = {'theorem': 'theorem', 'thm': 'theorem', 'lemma': 'lemma', 'lem': 'lemma', 'proposition': 'proposition',
         'prop': 'proposition', 'corollary': 'corollary', 'cor': 'corollary', 'example': 'example', 'ex': 'example',
         'definition': 'definition', 'def': 'definition', 'conjecture': 'conjecture', 'remark': 'remark',
         'table': 'table', 'figure': 'figure', 'algorithm': 'algorithm', 'construction': 'construction',
         'claim': 'claim', 'observation': 'observation', 'equation': 'equation', 'eq': 'equation', 'eqs': 'equation'}
CORE_KINDS = {'theorem', 'lemma', 'proposition', 'corollary'}
NON_CORE_TOKENS = {k for k, v in KINDS.items() if v not in CORE_KINDS} | {
    'fact', 'property', 'reduction', 'section', 'appendix', 'sublemma', 'scholium', 'notation', 'assumption', 'hypothesis',
}


def is_core_result(label):
    """覆盖率只认四类带编号主结论（Theorem / Lemma / Proposition / Corollary），
    排除 Example / Remark / Observation / Fact / Claim / Reduction / Equation / Section / Appendix 等。"""
    for tok in re.findall(r'[A-Za-z]+', str(label or '').lower()):
        if tok in NON_CORE_TOKENS:
            return False
        if tok in KINDS:
            return KINDS[tok] in CORE_KINDS
    return False


def core_results(labels):
    """从清点结果里只保留四类主结论。"""
    return [r for r in (labels or []) if is_core_result(r)]


def load(name, default):
    p = DATA / name
    return json.loads(p.read_text(encoding='utf-8')) if p.exists() else default


def save(name, obj):
    (DATA / name).write_text(json.dumps(obj, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')


def say(text, quiet=False):
    """quiet=True 用于成功的结果：机器人把它追加到 issue 正文末尾，而不是发评论。
    改正文不发通知，大家就不会因为每次领取、提交成功都收到邮件；出错、被拒才发评论（会发邮件）。"""
    (ROOT / 'comment.md').write_text(text, encoding='utf-8')
    (ROOT / 'comment.quiet').unlink(missing_ok=True)
    if quiet:
        (ROOT / 'comment.quiet').write_text('', encoding='utf-8')
    print(text)


def now():
    return datetime.now(timezone.utc).strftime('%Y-%m-%dT%H:%M:%SZ')


def later_than(at, days):
    return (datetime.strptime(at, '%Y-%m-%dT%H:%M:%SZ').replace(tzinfo=timezone.utc) + timedelta(days=days)).strftime('%Y-%m-%dT%H:%M:%SZ')


def later(days):
    return (datetime.now(timezone.utc) + timedelta(days=days)).strftime('%Y-%m-%dT%H:%M:%SZ')


def paper_owner(lean, pid):
    """论文归第一个交了形式化（写出了命题）的参与者：之后只有他能再交形式化。全部跳过的、审计台 AI 的第二版不算。"""
    forms = [f for f in (lean.get('forms') or {}).values()
             if f.get('paper') == pid and not f.get('all_skipped') and not f.get('second_of') and f.get('user') != 'desk-ai']
    return min(forms, key=lambda f: f.get('issue') or 0)['user'] if forms else None


COVER_DAYS = 0   # 未覆盖结论在审计台 AI 清点后立即开放给其他人接力（不再锁 7 天）


def coverage(f):
    """一份形式化覆盖了论文多少四类主结论（审计台 AI 审核时清点）：(比例, 缺的结论)。
    没清点过的算 0：不给全篇审计分，等审计台 AI 补清点（ai_desk.cover）。"""
    cov = f.get('coverage') or {}
    res = core_results(cov.get('results') or [])
    if not res:
        return 0.0, []
    missing = [m for m in cov.get('missing') or [] if is_core_result(m) and any(same(m, r) for r in res)]
    # 清点按 results 计数。同一结论缺多个子项时只扣一次，明细仍逐项返回。
    unique = set(res)
    gaps = sum(any(same(r, m) for m in missing) for r in unique)
    return (len(unique) - gaps) / len(unique), missing


def owner_cover(lean, pid):
    """论文主人覆盖得最好的那份形式化：(形式化, 比例, 缺的结论)。没有主人返回 None。"""
    who = paper_owner(lean, pid)
    if not who:
        return None
    forms = [f for f in (lean.get('forms') or {}).values() if f.get('paper') == pid and str(f.get('user', '')).lower() == who.lower()
             and not f.get('all_skipped')]
    f = max(forms, key=lambda f: (coverage(f)[0], f.get('issue') or 0))
    return (f, *coverage(f))


def open_missing(lean, pid, at=None):
    """论文已清点但还没被任何人覆盖的四类主结论：立即开放给其他人接力形式化。"""
    forms = [f for f in (lean.get('forms') or {}).values()
             if f.get('paper') == pid and not f.get('all_skipped') and not f.get('second_of')
             and str(f.get('user', '')).lower() != 'desk-ai' and (f.get('coverage') or {}).get('results')]
    if not forms:
        return []
    ref = max((core_results(f['coverage']['results']) for f in forms), key=len)
    if not ref:
        return []
    covered = set()
    for f in forms:
        _, miss = coverage(f)
        got = [r for r in core_results(f['coverage']['results']) if not any(same(r, x) for x in miss)]
        covered |= {r for r in ref if any(same(r, x) for x in got)}
    return [r for r in ref if r not in covered]


def open_claims(lean, pid=None):
    """已冻结但还没证明或证伪的命题（向所有人开放接力 prove / refute）。"""
    return [c for c in (lean.get('claims') or {}).values()
            if (pid is None or c.get('paper') == pid) and c.get('status') == 'frozen'
            and not c.get('result') and str(c.get('user') or '').lower() != 'desk-ai']


def published(c, claims):
    """这条 Lean 确认的问题能不能公示（进问题页）：维护者 /checked 过；或者通过了自动关卡（AI 定性、核对版本、重算反例），
    并且没有未处理的 misformal（开了就撤下，等审计台 AI 复核）。过了关卡就公示，没有公示期。"""
    if not lean_confirmed(c, claims) or any(r.get('status') == 'open' for r in c.get('reports', [])):
        return False
    if c.get('checked'):
        return True
    j = c.get('judge') or {}
    return bool(j.get('passed'))


def issue():
    return dict(number=int(os.environ.get('ISSUE_NUMBER', '0')), title=os.environ.get('ISSUE_TITLE', ''),
                body=os.environ.get('ISSUE_BODY', ''), user=os.environ.get('ISSUE_USER', ''))


def norm(label):
    return re.sub(r'\s+', ' ', str(label or '')).strip().lower()


ROMAN = {'i': 1, 'v': 5, 'x': 10, 'l': 50, 'c': 100, 'd': 500, 'm': 1000}


def _sub_item(tok):
    """子项编号归一：数字 ('n', 3)；罗马数字 ('r', 3)；单个字母 ('a', 3)。单字母 i、v、x 按罗马数字算。"""
    tok = tok.strip()
    if tok.isdigit():
        return ('n', int(tok))
    if re.fullmatch(r'[ivxlcdm]+', tok) and (len(tok) > 1 or tok in 'ivx'):
        vals = [ROMAN[ch] for ch in tok]
        return ('r', sum(-v if i + 1 < len(vals) and v < vals[i + 1] else v for i, v in enumerate(vals)))
    if re.fullmatch(r'[a-z]', tok):
        return ('a', ord(tok) - 96)
    return None


def _sub_range(a, b):
    if not a or not b or a[0] != b[0] or not 0 < b[1] - a[1] <= 50:
        return {x for x in (a, b) if x}
    return {(a[0], v) for v in range(a[1], b[1] + 1)}


def _subitems(rest):
    """编号后面紧跟的全部子项：(i)、(i),(ii)、(i)-(iii)、(i, ii)、(i-iii) 都收进来。返回 (子项集合或 None, 用掉的字符数)。"""
    items, pos, dash = set(), 0, False
    while True:
        m = re.match(r'\s*[(（]\s*([0-9a-z]+(?:\s*(?:,|，|-|–|—|and|or|to)\s*[0-9a-z]+)*)\s*[)）]', rest[pos:])
        if not m:
            break
        toks = re.split(r'\s*(,|，|-|–|—|and|or|to)\s*', m[1])
        vals, seps = [_sub_item(t) for t in toks[::2]], toks[1::2]
        if None in vals:
            break
        first = vals[0]
        if dash and items and last:
            items |= _sub_range(last, first)
        items.add(first)
        for sep, prev, nxt in zip(seps, vals, vals[1:]):
            items |= _sub_range(prev, nxt) if sep in '-–—to' else {nxt}
        last, pos = vals[-1], pos + m.end()
        sep = re.match(r'\s*(,|，|&|-|–|—|and|or|to)\s*(?=[(（])', rest[pos:])
        if not sep:
            break
        dash = sep[1] in '-–—to'
        pos += sep.end()
    return (frozenset(items) or None), pos


def _sub_match(p, q):
    """双方都指明子项时须有交集；子项写法风格不同（数字对字母）时只按编号比。"""
    if not p or not q:
        return True
    if not {s for s, _ in p} & {s for s, _ in q}:
        return True
    return bool(p & q)


def atoms(label):
    """标签里的「Theorem 5.2」「Lemma 4」这类编号，用来匹配两个人写法不同的同一条结论。"""
    label = str(label or '').lower()
    out, kind, end = set(), None, None
    for match in re.finditer(r'[a-z]+|\d+(?:\.\d+)*', label):
        tok = match.group()
        if end is not None and match.start() < end:   # 已被子项 (a)、(ii) 用掉
            continue
        if tok.isalpha():
            if tok not in ('and', 'or'):
                kind, end = KINDS.get(tok) or KINDS.get(tok.rstrip('s')), None
        elif kind:
            # 已取到编号后只接收并列编号，不能把 Theorem 2(1) 的子项 1 当成 Theorem 1。
            if end is not None and not re.fullmatch(r'\s*(?:[,，&/–—-]|,?\s*(?:and|or))\s*', label[end:match.start()]):
                kind = None
                continue
            part, used = _subitems(label[match.end():])
            out.add(((kind, tok), part))
            end = match.end() + used
    return out


def same(a, b):
    if norm(a) == norm(b):
        return True
    # 整条与子项可以对应，双方都指明子项时须一致。
    left, right = atoms(a), atoms(b)
    return any(x == y and _sub_match(p, q) for x, p in left for y, q in right)


def milder(a, b):
    """两个严重程度里较轻的一档；不认识的写法当作笔误。"""
    ra = MILD_FIRST.index(a) if a in MILD_FIRST else 0
    rb = MILD_FIRST.index(b) if b in MILD_FIRST else 0
    return MILD_FIRST[min(ra, rb)]


def fails(s):
    return [c for c in s.get('claims', []) if c.get('status') == 'fail']


def bounty(citations):
    """按引用数给的赏金倍数；没有引用数当 0。"""
    return next((m for least, m in BOUNTY if (citations or 0) >= least), 1)


def fame(citations, landmark=False):
    """知名度倍数：√引用数 ÷ 3，最低 1、最高 FAME_MAX（50），保留一位小数；里程碑论文保底 LANDMARK_FAME（20，高引按实际更高算）。
    100 次引用约 ×3.3，1000 次约 ×10.5，3600 次 ×20，22500 次封顶 ×50。没有引用数当 0。"""
    try:
        c = max(0.0, float(citations or 0))
    except (TypeError, ValueError):
        c = 0.0
    base = min(float(FAME_MAX), max(1.0, round(c ** 0.5 / 3, 1)))
    return max(float(LANDMARK_FAME), base) if landmark else base


def landmark(task):
    """待领池里标为里程碑的论文（spotlight 以「里程碑」开头）。"""
    return str((task or {}).get('spotlight') or '').startswith('里程碑')


def score(s, mult=1):
    """一篇提交的分值：退回 0 分；有确认问题按最高档乘赏金倍数；其余（通过、等交叉复核）1 分。"""
    if s['status'] == 'rejected' or not s.get('rerun_ok'):
        return 0
    vals = [c['severity'] for c in s.get('confirmed') or [] if isinstance(c, dict) and c.get('severity') in POINTS]
    return max((POINTS[v] * mult for v in vals), default=PENDING_POINTS)


def refresh():
    """按规则从 submissions.json 重算每篇提交的状态、确认问题和分数，同步 claims.json 和贡献榜。
    结果只取决于提交本身，所以随时重算都一样。维护者的裁决（override）优先。"""
    subs = load('submissions.json', [])
    claims = load('claims.json', {})
    tasks = load('tasks.json', [])
    mult = {t['id']: bounty(t.get('citations')) for t in tasks}
    by_paper = {}
    for s in subs:
        by_paper.setdefault(s['paper'], []).append(s)
    for pid, group in by_paper.items():
        valid = [s for s in group if s.get('rerun_ok') and s.get('override') != 'reject']
        open_labels = []
        for s in group:
            if s.get('override') == 'reject' or not s.get('rerun_ok'):
                s.update(status='rejected', confirmed=[], points=0)
                continue
            if isinstance(s.get('override'), list):
                sev = {c['label']: c.get('severity') for c in fails(s)}
                s['confirmed'] = [dict(label=l, severity=sev.get(l) if sev.get(l) in POINTS else '笔误') for l in s['override']]
                continue
            s.pop('unconfirmed', None)
            confirmed, waiting = [], []
            for c in fails(s):
                peers = [d for o in valid if o['user'] != s['user'] for d in fails(o) if same(c['label'], d['label'])]
                if peers:
                    sev = c.get('severity')
                    for d in peers:
                        sev = milder(sev, d.get('severity'))
                    confirmed.append(dict(label=c['label'], severity=sev))
                else:
                    waiting.append(c['label'])
            s['confirmed'] = confirmed
            s['waiting'] = waiting
            open_labels += [l for l in waiting if not any(same(l, x) for x in open_labels)]
        auditors = {s['user'] for s in valid}
        still_open = CROSS_CHECK_OPEN and bool(open_labels) and len(auditors) < MAX_AUDITORS
        for s in valid:
            if isinstance(s.get('override'), list):
                s['status'] = 'accepted'
            else:
                s['status'] = 'needs_check' if still_open and s.get('waiting') else 'accepted'
                if not still_open:
                    s['unconfirmed'] = s.pop('waiting', [])
            s['points'] = score(s, mult.get(pid, 1))
        c = claims.get(pid)
        if c and c['status'] == 'claimed':
            continue  # 有人正在做，等他提交或过期
        if not valid:
            claims.pop(pid, None)
        elif still_open:
            claims[pid] = dict(status='check', check=open_labels, auditors=sorted(auditors),
                               user=valid[-1]['user'], at=valid[-1]['at'])
        else:
            claims[pid] = dict(status='done', auditors=sorted(auditors), user=valid[-1]['user'], at=valid[-1]['at'])
    queue = lean_queue(subs)
    mark_leads(claims, queue)
    save('submissions.json', subs)
    save('claims.json', claims)
    save('leaderboard.json', board(subs, tasks))
    save('lean_queue.json', queue)
    return subs, claims


def mark_leads(claims, queue):
    """Python 时期审完（done）、但还有历史线索没人形式化（Lean 状态 queued）的论文，在 claims 里记上 leads，
    重新开放领取并排在最前（实质性优先）。线索被形式化后 leads 自动去掉。"""
    open_ = {}
    for x in queue:
        if (x.get('lean') or {}).get('status') == 'queued':
            open_.setdefault(x['paper'], []).append(dict(label=x['label'], severity=x['severity']))
    for pid, c in claims.items():
        if c.get('status') == 'done' and open_.get(pid):
            c['leads'] = open_[pid]
        else:
            c.pop('leads', None)
    return claims


def lead_rank(c):
    """领取排序用：0 有实质性线索 · 1 有其他线索 · 2 没有。"""
    leads = (c or {}).get('leads') or []
    return 0 if any(x.get('severity') == '实质性' for x in leads) else 1 if leads else 2


def equivalent(c, claims):
    """另一人独立写的形式化与这条被证明等价（对方那条也没作废）。"""
    for e in c.get('equiv', []):
        d = claims.get(e['other'])
        if d and d['status'] != 'retired' and d['user'].lower() != c['user'].lower():
            return True
    return False


def lean_confirmed(c, claims):
    """命题已冻结并被 Lean 证伪，且另一人独立写的形式化与它被证明等价（对方那条也没作废）。claims 是 lean.json 的 claims。"""
    return c.get('status') == 'refuted' and equivalent(c, claims)


def lean_status(lead, claims):
    """一条线索的 Lean 状态，由本仓库 Lean 流程的 data/lean.json 推出（同一论文、标签匹配的命题）：
    queued 还没人形式化 · in_progress 已形式化，未出结论 · lean_confirmed 证伪、独立第二版等价且维护者 /checked ·
    claim_holds 被 Lean 证明成立 · formalisations_disagree 有的版本被证明、有的被证伪。"""
    mine = [c for c in claims.values() if c.get('paper') == lead['paper'] and c.get('status') != 'retired'
            and any(same(a, c.get('label')) for a in lead['aliases'] or [lead['label']])]
    if not mine:
        return dict(status='queued')
    names = sorted(c['id'] for c in mine)
    proved = any(c['status'] == 'proved' for c in mine)
    refuted = any(c['status'] == 'refuted' for c in mine)
    done = [c for c in mine if published(c, claims)]
    if proved and refuted:
        return dict(status='formalisations_disagree', names=names)
    if done:
        c = done[0]
        j = c.get('judge') or {}
        return dict(status='lean_confirmed', names=names, detail=j.get('fact') or c.get('plain') or c.get('original', ''),
                    checks=dict(lean=True, python=bool((j.get('recompute') or {}).get('ok')), version=True, human=False, author=False),
                    at=(c.get('checked') or {}).get('at') or j.get('publish_at'))
    return dict(status='claim_holds' if proved else 'in_progress', names=names)


def lean_queue(subs, lean=None):
    """Lean 核实队列：每条交叉一致（两人都判 fail）的结论一项，按 (论文, 结论) 合并。
    状态由本仓库的 Lean 流程（data/lean.json）推出，见 lean_status 和 AUDIT_STANDARD.md。"""
    claims = (lean if lean is not None else load('lean.json', {})).get('claims', {})
    leads = []
    for s in subs:
        if s['status'] == 'rejected':
            continue
        for c in s.get('confirmed') or []:
            lead = next((x for x in leads if x['paper'] == s['paper'] and same(x['label'], c['label'])), None)
            if not lead:
                lead = dict(id=f"{s['paper']}#{c['label']}", paper=s['paper'], label=c['label'], severity=c['severity'],
                            users=[], issues=[], aliases=[])
                leads.append(lead)
            if c['label'] not in lead['aliases']:
                lead['aliases'].append(c['label'])
            lead['severity'] = milder(lead['severity'], c['severity'])
            if s['user'] not in lead['users']:
                lead['users'].append(s['user'])
                lead['issues'].append(s['issue'])
    for lead in leads:
        lead['lean'] = lean_status(lead, claims)
    order = {'实质性': 0, '轻微': 1, '笔误': 2}
    return sorted(leads, key=lambda x: (order.get(x['severity'], 3), x['paper'], x['label']))


def board(subs, tasks=(), credits=None):
    """贡献榜。总分只算 Lean 分（data/lean_credits.json）。
    Python 时期（2026-12-10 停收）的线索分照旧算出来放在 clue_points，只作荣誉记录，权重 0；那段工作的回报是「审计先驱者」徽章。
    Lean 流程上线前用内部流水线（AI4math）记的分（source=AI4math）也一样：明细保留，放在 early_points，只作「早期贡献」记录，
    不进总分。一视同仁：那些论文想拿分，要按现在的流程重新走一遍。"""
    credits = load('lean_credits.json', []) if credits is None else credits
    agg = {}
    new = lambda u: agg.setdefault(u, dict(user=u, points=0, clue_points=0, lean_points=0, early_points=0, reviewed=0, pending=0,
                                           recommended=0, lean={}, sev={k: 0 for k in (*POINTS, '无确认')}))
    for c in credits:
        if not isinstance(c, dict) or c.get('kind') not in LEAN_KINDS or not c.get('user'):
            continue
        b = new(c['user'])
        pts = int(c.get('points', 0))
        if c.get('source') == 'AI4math':   # 早期内部流水线的分：只作荣誉记录，不进总分
            b['early_points'] += pts
            continue
        b['points'] += pts
        b['lean_points'] += pts
        b['lean'][c['kind']] = b['lean'].get(c['kind'], 0) + int(c.get('count', 1))
    for s in subs:
        if s['status'] not in ('accepted', 'needs_check') or not s.get('points'):
            continue
        b = new(s['user'])
        b['clue_points'] += s['points']   # Python 时期的分：只作荣誉记录，权重 0，不进总分
        if s['status'] == 'accepted':
            b['reviewed'] += 1
            vals = [c['severity'] for c in s.get('confirmed') or [] if c.get('severity') in POINTS]
            b['sev'][max(vals, key=POINTS.get) if vals else '无确认'] += 1
        else:
            b['pending'] += 1
    hit = {s['paper'] for s in subs if s['status'] != 'rejected'
           and any(c.get('severity') == '实质性' for c in s.get('confirmed') or [])}
    for t in tasks:
        if t.get('added_by') and t['id'] in hit:
            b = new(t['added_by'])
            b['clue_points'] += RECOMMEND_POINTS
            b['recommended'] += 1
    return sorted(agg.values(), key=lambda b: (-b['points'], b['user']))


# arXiv 编号：2007 年 4 月以后是 1807.06376；以前是 math/0207208（可能带子类，如 math.CO/0207208，子类不算编号的一部分）
ARXIV_ID = r'(?:\d{4}\.\d{4,5}|[a-z][a-z-]*(?:\.[A-Z]{2})?/\d{7})'


def norm_id(pid):
    """去掉版本号和旧编号里的子类：math.CO/0207208v2 → math/0207208。"""
    pid = re.sub(r'v\d+$', '', str(pid).strip())
    return re.sub(r'^([a-z-]+)\.[A-Z]{2}/', r'\1/', pid)


def paper_id(text):
    m = re.search(rf'\b({ARXIV_ID})\b', text)
    return norm_id(m.group(1)) if m else None


def deepmind_path(pid):
    """DeepMind formal-papers 里的位置：(仓库年份后缀, arxiv/ 下的目录名)。
    旧编号按年份分仓库（90 年代合在 1990s），目录名把斜杠换成短横线：math/0612500 → formal-papers-2006/arxiv/math-0612500。"""
    m = re.fullmatch(r'([a-z-]+)/(\d\d)(\d{5})', pid)
    if m:
        return ('1990s' if m.group(2) >= '90' else '20' + m.group(2)), f'{m.group(1)}-{m.group(2)}{m.group(3)}'
    return '20' + pid[:2], pid


ARXIV_API = 'https://export.arxiv.org/api/query?id_list='
DEEPMIND = 'https://api.github.com/repos/google-deepmind/formal-papers-{repo}/contents/arxiv/{path}'
UA = {'User-Agent': 'paper-audit-desk-bot/1.0'}


def _get(url, headers=None):
    """GET，返回 (状态码, 文本)；网络出错返回 (0, 错误)。"""
    import urllib.error, urllib.request
    try:
        with urllib.request.urlopen(urllib.request.Request(url, headers={**UA, **(headers or {})}), timeout=30) as r:
            return r.status, r.read().decode()
    except urllib.error.HTTPError as e:
        return e.code, ''
    except Exception as e:  # noqa: BLE001
        return 0, str(e)


def latest_version(pid):
    """arXiv 上的最新版本号（如 v3）；查不到返回 None。DESK_NO_ARXIV=1 时不查（测试用）。"""
    if os.environ.get('DESK_NO_ARXIV'):
        return None
    code, text = _get(ARXIV_API + pid)
    m = re.search(r'<id>\s*https?://arxiv\.org/abs/' + re.escape(pid) + r'(v\d+)\s*</id>', text or '') if code == 200 else None
    return m.group(1) if m else None


def paper_version(pid, user, given=None):
    """这篇论文照哪一版形式化，由论文池定：领取时记下的最新版；没有领取记录就现查 arXiv；都查不到才用提交里写的。"""
    lease = load('claims.json', {}).get(pid) or {}
    if lease.get('version') and str(lease.get('user', '')).lower() == str(user).lower():
        return lease['version']
    return latest_version(pid) or given


def arxiv_meta(pid):
    """arXiv 上的标题、主分类、年份；论文不存在返回 None。"""
    code, text = _get(ARXIV_API + pid)
    if code != 200:
        raise RuntimeError(f'arXiv 暂时连不上（{code}）')
    entries = re.findall(r'<entry>(.*?)</entry>', text, re.S)
    if not entries or '<title>Error</title>' in entries[0]:
        return None
    e = entries[0]
    title = re.sub(r'\s+', ' ', (re.search(r'<title>(.*?)</title>', e, re.S) or [None, ''])[1]).strip()
    cat = (re.search(r'arxiv:primary_category[^>]*term="([^"]+)"', e) or [None, ''])[1]
    year = (re.search(r'<published>(\d{4})', e) or [None, None])[1]
    abstract = re.sub(r'\s+', ' ', (re.search(r'<summary>(.*?)</summary>', e, re.S) or [None, ''])[1]).strip()
    return dict(title=title, field=cat, year=int(year) if year else None, abstract=abstract) if title else None


def in_deepmind(pid):
    token = os.environ.get('GH_TOKEN') or os.environ.get('GITHUB_TOKEN')
    repo, path = deepmind_path(pid)
    code, _ = _get(DEEPMIND.format(repo=repo, path=path), {'Authorization': f'Bearer {token}'} if token else None)
    return code == 200


def citations_of(pid):
    code, text = _get(f'https://api.semanticscholar.org/graph/v1/paper/ARXIV:{pid}?fields=citationCount')
    try:
        return json.loads(text).get('citationCount') if code == 200 else None
    except ValueError:
        return None


TOPICS = [('ai', r'neural|machine learning|deep learning|reinforcement learning|differential privacy|federated|generalization bound|bandit|transformer|alignment'),
          ('econ', r'auction|mechanism design|game theory|\bgames?\b|equilibri|fair division|envy-free|optimal control|convex optimi|primal-?dual|online optimi|control system'),
          ('seq', r'sequence|boolean|bent|nonlinear|differential|apn|cipher|crypt|correlation|walsh|s-box|zcz|complementary|ambiguity|spectrum'),
          ('code', r'\bcodes?\b|coding|mds|reed|cyclic|self-dual|lcd|hull|decod|weight distribution|locally repairable|lrc|quantum|stabilizer|qubit'),
          ('graph', r'graph|design|combinator|matroid|hypergraph|ramsey|zarankiewicz|latin|tree|coloring|colouring|permutation|partition|extremal|set system|intersecting'),
          ('nt', r'prime|polynomial|finite field|number|modular|group|ring|algebra|elliptic|character|gauss|quadratic|equation|matri|integer|inequalit|identity|sum'),
          ('alg', r'algorithm|complexity|np-|approximation|scheduling|data structure|communication complexity|protocol|automat|language|computab')]


def topic_of(title):
    t = (title or '').lower()
    return next((k for k, pat in TOPICS if re.search(pat, t)), 'other')


def add_tag(text, status, **extra):
    return f'{text}\n\n<!-- desk-result {json.dumps(dict(kind="add", status=status, **extra), ensure_ascii=False)} -->'


def add():
    """推荐一篇没人审过的论文。机器人只做能机械判断的：编号、查重（待领池、待审区、已审、DeepMind formal-papers）、
    arXiv 主分类、每人每天的上限；通过的进待审区 data/proposals.json，由审计台 AI 判断能不能用 Lean 审计，能才进待领池。
    待领池里的说明是 AI 写的要形式化的结论，后面接推荐理由。"""
    import screen   # noqa: PLC0415  只在这里用：主分类白名单和方向
    it = issue()
    pid = paper_id(it['title'])
    if not pid:
        return say(add_tag('标题里没有找到 arXiv 编号。标题写成 `add 2501.01234` 这样。', 'rejected', reason='bad_id'))
    rej = lambda text, reason: say(add_tag(text, 'rejected', paper=pid, reason=reason))
    props = load('proposals.json', [])
    today = now()[:10]
    if sum(p.get('user', '').lower() == it['user'].lower() and p.get('at', '')[:10] == today for p in props) >= MAX_ADDS_PER_DAY:
        return rej(f'你今天（UTC）已经推荐了 {MAX_ADDS_PER_DAY} 篇，明天再推荐。', 'limit')
    if any(t['id'] == pid for t in load('tasks.json', [])):
        return rej(f'`{pid}` 已经在待领池里了，谢谢！可以直接领取它。', 'duplicate')
    if any(p['id'] == pid and p.get('status') == 'pending' for p in props):
        return rej(f'`{pid}` 已经有人推荐，正在等审计台 AI 判断。', 'duplicate')
    if any(p['id'] == pid for p in load('papers.json', [])) or any(s['paper'] == pid for s in load('submissions.json', [])):
        return rej(f'`{pid}` 已经审计过了，结果在审计台的「审计结果」里。', 'audited')
    try:
        meta = arxiv_meta(pid)
    except RuntimeError as e:
        return say(add_tag(f'{e}，这次没能登记。过一会儿重新开一个 `add {pid}` 的 issue 即可。', 'fault', paper=pid))
    if not meta:
        return rej(f'arXiv 上找不到 `{pid}`，请检查编号。', 'not_found')
    if meta['field'] not in screen.KEEP:
        return rej(f'`{pid}` 的 arXiv 主分类是 {meta["field"] or "未知"}，审计台只收数学、理论计算机、经济博弈、量子控制及纯理论 AI 方向。', 'category')
    if in_deepmind(pid):
        return rej(f'`{pid}` 已被 Google DeepMind formal-papers 整篇形式化过，不再收录。谢谢推荐！', 'deepmind')
    props.append(dict(id=pid, title=meta['title'], year=meta['year'], field=meta['field'],
                      topic=screen.topic(meta['field'], meta['title']), abstract=meta.get('abstract', '')[:3000],
                      note=re.sub(r'\s+', ' ', it['body'] or '').strip()[:500],
                      user=it['user'], issue=int(it['number']), at=now(), status='pending'))
    save('proposals.json', props)
    say(add_tag(f'已收到推荐：{meta["title"]}\n\n'
                '审计台 AI 会读摘要，判断它的主要结论能不能忠实地写成 Lean 命题，通常一小时内在这里回复。'
                '能写才放进待领池。',
                'ok', paper=pid, screen='pending', next=f'python3 desk.py status {it["number"]} --wait --json'), quiet=True)


def sync_counts(tasks):
    ov = load('overview.json', {})
    if ov:
        ov['open_tasks'] = len(tasks)
        save('overview.json', ov)
    dirs = load('directions.json', [])
    for d in dirs:
        d['open'] = sum(t.get('topic') == d['id'] for t in tasks)
    if dirs:
        save('directions.json', dirs)


def tag(text, status, **extra):
    """回复末尾加一行隐藏的 JSON 给 Agent 看（desk.py 读它）：status 是 ok / rejected / fail / fault。"""
    return f'{text}\n\n<!-- desk-result {json.dumps(dict(kind="claim", status=status, **extra), ensure_ascii=False)} -->'


def quality(lean, user):
    """user 最近被审计台 AI 审过的命题：(审过几条, 判 problem 几条)。
    只算命题本身翻译不合格的 problem：排除历史「覆盖不全，整份退回」连坐记录和历史 (intended) 命题；
    单篇论文最多占窗口里的 QUALITY_PER_PAPER 条（超过时按该篇实际 problem 比例折算，不偏置 verdict）。"""
    u, by_paper = user.lower(), {}
    for c in (lean.get('claims') or {}).values():
        if (c.get('user') or '').lower() != u:
            continue
        if '(intended)' in str(c.get('label') or '').lower():
            continue
        ai = [r for r in c.get('reviews') or [] if r.get('user') == 'desk-ai' and r.get('verdict') in ('ok', 'problem')]
        if not ai:
            continue
        last = ai[-1]
        note = str(last.get('note') or '')
        if last['verdict'] == 'problem' and '覆盖不全，整份退回' in note and '这条本身也有问题' not in note:
            continue
        by_paper.setdefault(c.get('paper') or '', []).append((last.get('at') or '', c.get('id') or '', last['verdict']))
    rows = []
    for paper, xs in by_paper.items():
        xs.sort(key=lambda x: (x[0], x[1]))
        if len(xs) <= QUALITY_PER_PAPER:
            rows.extend((at, paper, i, v) for i, (at, _, v) in enumerate(xs))
        else:
            at = xs[-1][0]
            bad_n = round(QUALITY_PER_PAPER * sum(v == 'problem' for _, _, v in xs) / len(xs))
            ok_n = QUALITY_PER_PAPER - bad_n
            verdicts = []
            for k in range(QUALITY_PER_PAPER):
                if (k % 2 == 0 and ok_n > 0) or bad_n == 0:
                    verdicts.append('ok')
                    ok_n -= 1
                else:
                    verdicts.append('problem')
                    bad_n -= 1
            rows.extend((at, paper, i, v) for i, v in enumerate(verdicts))
    rows.sort(key=lambda x: (x[0], x[1], x[2]))
    rows = rows[-QUALITY_WINDOW:]
    return len(rows), sum(v == 'problem' for _, _, _, v in rows)


def unresolved_papers(lean, user, leases=None):
    """user 名下还没有任何命题过审的论文：自己的形式化全是 pending/disputed 的，加上领取中、还没交的。"""
    u, alive, have = user.lower(), set(), set()
    for c in (lean.get('claims') or {}).values():
        if (c.get('user') or '').lower() == u:
            have.add(c['paper'])
            if c.get('status') in ('frozen', 'proved', 'refuted'):
                alive.add(c['paper'])
    leased = {k for k, v in (leases or {}).items() if (v.get('user') or '').lower() == u and v.get('status') == 'claimed'}
    return (have - alive) | (leased - alive)


def unsolved_statement_papers(lean, user):
    """user 已过审（有 frozen 命题）但整篇还没交过任何 prove/refute、且存在未标 open/stuck 命题的新论文（package=True）。
    只统计新流程提交的 package 形式化，不追溯历史旧数据；防脚本只批量交 0 证明空壳刷审稿算力，
    正常两步法（先审陈述再 solve）同时只跑几篇，不会碰到上限。"""
    u, forms, frozen_unmarked, solved = user.lower(), lean.get('forms') or {}, {}, set()
    for k, c in (lean.get('claims') or {}).items():
        if (c.get('user') or '').lower() != u:
            continue
        fid = c.get('form') or k.split('.')[0]
        if not (forms.get(fid) or {}).get('package'):
            continue
        p = c.get('paper')
        if c.get('status') in ('proved', 'refuted') or c.get('result'):
            solved.add(p)
        elif c.get('status') == 'frozen' and not str(c.get('open') or '').strip():
            frozen_unmarked.setdefault(p, fid)
    return {p: fid for p, fid in frozen_unmarked.items() if p not in solved}


def quality_gate(lean, user, pid, leases=None):
    """质量闸门 + 未求解陈述上限：
    1) 最近判 problem 过半时，「还没有命题过审」的论文到 LOW_QUALITY_CAP 篇就不能再领新的；
    2) 已冻结但一条证明/反例都没交（且未标 open）的论文达到 MAX_UNSOLVED_PAPERS 篇时，先用 solve 补证明/反例再领新论文。
    改自己已有的论文不受限。返回拒绝原因或 None。"""
    unsolved = {p: fid for p, fid in unsolved_statement_papers(lean, user).items() if p != pid}
    if len(unsolved) >= MAX_UNSOLVED_PAPERS:
        sample_p, sample_f = sorted(unsolved.items())[0]
        return (f'你名下已有 {len(unsolved)} 篇已冻结、但还没有交过任何证明或反例的论文（上限 {MAX_UNSOLVED_PAPERS} 篇）：'
                f'{", ".join(sorted(unsolved)[:10])}。请先对其中几篇运行 '
                f'python3 desk.py solve {sample_f} proofs.lean --wait --json（或用 stuck 标明证不出），再开新论文。')
    n, bad = quality(lean, user)
    if n < QUALITY_MIN or bad * 2 <= n:
        return None
    stuck = unresolved_papers(lean, user, leases) - {pid}
    if len(stuck) < LOW_QUALITY_CAP:
        return None
    return (f'你最近被审计台 AI 审过的 {n} 条命题里有 {bad} 条判了 problem（超过一半）。这种情况下同时只能有 {LOW_QUALITY_CAP} 篇'
            f'还没有命题过审的论文，你现在有 {len(stuck)} 篇：{", ".join(sorted(stuck)[:10])}。先照 AI 的意见改好其中几篇重新 formalise'
            f'（python3 desk.py mine 看原因），过审后再领新的。最常见的问题：原文对所有 n 成立，Lean 只写了几个特例，见 prompt/lean-zh.md 开头。')


def claim():
    it = issue()
    pid = paper_id(it['title'])
    tasks = {t['id'] for t in load('tasks.json', [])}
    claims = load('claims.json', {})
    if not pid or pid not in tasks:
        return say(tag(f'没有找到可领取的论文 `{pid}`。请从审计台的任务列表里选一篇还没审计的论文。', 'rejected', paper=pid))
    c = claims.get(pid)
    lean = load('lean.json', {})
    owner = paper_owner(lean, pid)
    if owner and owner.lower() != it['user'].lower() and not open_missing(lean, pid):
        oc = open_claims(lean, pid)
        if oc:
            return say(tag(f'`{pid}` 的全部主结论已由 @{owner} 等人形式化，但还有 {len(oc)} 条待接力的 open 命题'
                           f'（例如 `{oc[0]["id"]}`）。不用重新 claim 或 formalise，直接交证明或反例即可。',
                           'rejected', paper=pid, open_claims=[x['id'] for x in oc[:20]],
                           next=f'python3 desk.py prove {oc[0]["id"]} solution.lean --wait --json'))
        return say(tag(f'`{pid}` 已经由 @{owner} 形式化了，请换一篇。', 'rejected', paper=pid))
    if c and c['status'] == 'claimed' and c['user'] != it['user']:
        return say(tag(f'`{pid}` 已经被 @{c["user"]} 领取，请换一篇。', 'rejected', paper=pid))
    if c and c['status'] == 'done' and not c.get('leads'):
        return say(tag(f'`{pid}` 已经审完，请换一篇。', 'rejected', paper=pid))
    if c and c['status'] == 'check' and it['user'] in c.get('auditors', []):
        return say(tag(f'`{pid}` 你已经审过了，交叉复核要由别人来做。请换一篇。', 'rejected', paper=pid))
    mine = [k for k, v in claims.items() if v['user'] == it['user'] and v['status'] == 'claimed']
    gate = None if pid in mine or (owner and owner.lower() == it['user'].lower()) else quality_gate(lean, it['user'], pid, claims)
    if gate:
        return say(tag(gate, 'rejected', paper=pid, next='python3 desk.py mine --json'))
    if len(mine) >= MAX_CLAIMS and pid not in mine:
        return say(tag(f'每人最多同时领取 {MAX_CLAIMS} 篇。你正在审：{", ".join(mine)}。先提交其中一篇再领。', 'rejected', paper=pid))
    # 要覆盖的结论：Python 时期的历史线索（两人都判 fail）或单人判 fail、等复核的结论
    leads = (c or {}).get('leads') or (c or {}).get('lead_for') or []
    check = c.get('check', []) if c and c['status'] == 'check' else (c or {}).get('check_for', [])
    claims[pid] = dict(user=it['user'], status='claimed', at=now(), issue=it['number'])
    version = latest_version(pid)   # 论文池定版本：照领取时 arXiv 上的最新版形式化
    if version:
        claims[pid]['version'] = version
    if check:
        claims[pid].update(check_for=check, auditors=c.get('auditors', []))
    if leads:
        claims[pid]['lead_for'] = leads
    save('claims.json', claims)
    labels = [f"{x['label']}（参与者标注：{x['severity']}）" for x in leads] + [l for l in check if not any(same(l, x['label']) for x in leads)]
    extra = ''
    if labels:
        extra = ('Python 时期有人认为下面这些结论有错。这只是线索，不代表论文有错，也不要照搬他们的反例。'
                 '形式化时务必把它们写进去（照原文写，不要为了能证伪而改写；确实没法忠实写出的放进 skipped 并说明原因），'
                 'label 用论文里的编号：\n\n' + '\n'.join(f'- {l}' for l in labels) + '\n\n')
    until = later(LEASE_HOURS / 24)
    say(tag(f'已领取 `{pid}`，有效期 {LEASE_HOURS} 小时（到 {until[:16]} UTC）。'
        f'领取期间只有你能形式化这篇；交了形式化之后，这篇一直归你。\n\n'
        f'论文：https://arxiv.org/abs/{pid}{version or ""}' + (f'（照这一版 {version} 形式化，版本由审计台记下，meta.json 不用写）' if version else '') + f'\n\n{extra}'
        f'做法：`python3 desk.py prompt {pid}` 拿 Lean 形式化提示词，写好后 '
        f'`python3 desk.py formalise {pid} meta.json claims.lean --wait` 提交（规则见 docs/LEAN_PROCESS.md）。', 'ok', paper=pid, until=until, version=version,
            next=f'python3 desk.py prompt {pid}，形式化后 python3 desk.py formalise {pid} meta.json claims.lean --wait'), quiet=True)


MAX_ATTACHED = 5_000_000
ATTACHMENT = re.compile(r'https://github\.com/user-attachments/files/\d+/[^\s)\]]+')
LEAN_ATTACHMENT = ('.lean', '.lean.txt', '.lean.json')


def is_lean_attachment(url):
    """GitHub 不收 .lean 后缀的附件，Lean 文件改名成 x.lean.txt 或 x.lean.json 再拖进 issue。"""
    return url.lower().endswith(LEAN_ATTACHMENT)


GIST = re.compile(r'https://gist\.github\.com/([A-Za-z0-9-]+)/([0-9a-f]{20,})')


_FETCHED = {}   # 同一次运行里同一个地址只取一次（记录时 form_meta / lean_text 会读好几遍 Gist）
GIST_API = re.compile(r'https://api\.github\.com/gists/([0-9a-f]{20,})$')


def _gist_by_git(gid):
    """不走 API 读 Gist：git clone。Gist API 不带用户 token 时按出口 IP 限流（每小时 60 次，Actions 的 IP 是共用的），
    Actions 自带的 GITHUB_TOKEN 又没有读 Gist 的权限。返回和 API 一样形状的 JSON 文本。"""
    import tempfile
    with tempfile.TemporaryDirectory() as d:
        subprocess.run(['git', 'clone', '-q', '--depth', '1', f'https://gist.github.com/{gid}.git', d],
                       check=True, timeout=120, capture_output=True)
        files, total = {}, 0
        for f in sorted(Path(d).iterdir()):
            if f.is_file():
                total += f.stat().st_size
                if total > MAX_ATTACHED:
                    raise ValueError(f'Gist 超过 {MAX_ATTACHED // 1_000_000} MB')
                files[f.name] = dict(filename=f.name, content=f.read_text(encoding='utf-8', errors='replace'), truncated=False)
    return json.dumps(dict(files=files))


def _fetch_text(url):
    if url in _FETCHED:
        return _FETCHED[url]
    req = urllib.request.Request(url, headers={'User-Agent': 'paper-audit-desk', 'Accept': 'application/json'})
    try:
        with urllib.request.urlopen(req, timeout=60) as r:
            data = r.read(MAX_ATTACHED + 1)
    except urllib.error.HTTPError as e:
        g = GIST_API.match(url)
        if not g or e.code not in (403, 429):
            raise
        _FETCHED[url] = _gist_by_git(g.group(1))   # 被限流：改用 git 读
        return _FETCHED[url]
    if len(data) > MAX_ATTACHED:
        raise ValueError(f'附件超过 {MAX_ATTACHED // 1_000_000} MB')
    _FETCHED[url] = data.decode('utf-8')
    return _FETCHED[url]


def submission_text(body, user, fetch=_fetch_text):
    """提交的 JSON 文本。GitHub issue 正文最多 65536 字，放不下时可以：
    把 .json 文件拖进 issue 作附件，或放进自己的 Gist，正文里只留链接。"""
    # 附件优先：网页模板里的示例代码块没删时，也以拖进来的文件为准。
    # Lean 文件的附件（.lean.txt / .lean.json）不是 JSON，跳过。
    atts = [u for u in ATTACHMENT.findall(body) if not is_lean_attachment(u)]
    good = [u for u in atts if u.lower().endswith(('.json', '.txt'))]
    if good:
        return fetch(good[0])
    m = re.search(r'```json\s*\n(.*?)\n```', body, re.S)
    if m:
        return m.group(1)
    if atts:
        raise ValueError('附件要是 .json 或 .txt 文件')
    g = GIST.search(body)
    if g:
        if g.group(1).lower() != (user or '').lower():
            raise ValueError('Gist 要放在你自己的账号下')
        meta = json.loads(fetch(f'https://api.github.com/gists/{g.group(2)}'))
        files = [f for f in meta.get('files', {}).values() if f.get('filename', '').endswith('.json')]
        if not files:
            raise ValueError('Gist 里没有 .json 文件')
        f = files[0]
        return fetch(f['raw_url']) if f.get('truncated') or not f.get('content') else f['content']
    raise ValueError('提交里没有 ```json 代码块，也没有 .json 附件或 Gist 链接')


def extract(body, user='', fetch=_fetch_text):
    d = json.loads(submission_text(body, user, fetch))
    if not isinstance(d, dict) or not isinstance(d.get('claims'), list):
        raise ValueError('JSON 里缺少 claims 列表')
    for c in d['claims']:
        if c.get('status') not in STATUSES:
            raise ValueError(f'status 只能是 pass/fail/untestable：{c.get("label")}')
        if c.get('status') == 'fail' and not c.get('script'):
            raise ValueError(f'fail 的结论必须附脚本：{c.get("label")}')
    return d


def hollow(src):
    """脚本除了 print 之外没有用到任何变量、函数或运算（比如照抄模板的 print('CHECK pass ...')），就是空跑。
    在 851 个真实脚本上只命中 4 个，都是空跑；只算一次常数的正经脚本也有变量或运算，不受影响。"""
    try:
        tree = ast.parse(src)
    except SyntaxError:
        return False  # 语法错误交给复跑去暴露
    return not any((isinstance(n, ast.Name) and n.id != 'print')
                   or isinstance(n, (ast.Attribute, ast.BinOp, ast.Import, ast.ImportFrom)) for n in ast.walk(tree))


def rerun(out):
    """在没有任何 token 的 job 里跑提交者的脚本。只记录 CHECK 行是否与提交一致。"""
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    it = issue()
    res = dict(ok=True, error='', paper=paper_id(it['title']), claims=[])
    try:
        d = extract(it['body'], it.get('user', ''))
    except Exception as e:  # noqa: BLE001
        res.update(ok=False, error=str(e))
        (out / 'rerun.json').write_text(json.dumps(res, ensure_ascii=False))
        return
    res['submitted'] = d
    for i, c in enumerate(d['claims']):
        row = dict(label=c.get('label'), status=c.get('status'), severity=c.get('severity', ''), rerun='', agrees=None)
        if c.get('script'):
            f = out / f'claim{i}.py'
            f.write_text(c['script'], encoding='utf-8')
            try:
                p = subprocess.run([sys.executable, '-I', f.name], cwd=out, capture_output=True, text=True, timeout=120)
                lines = [l for l in p.stdout.splitlines() if l.startswith('CHECK ')]
                row['rerun'] = lines[-1][:300] if lines else f'没有 CHECK 行（退出码 {p.returncode}）'
            except subprocess.TimeoutExpired:
                row['rerun'] = '超时（120 秒）'
            row['agrees'] = row['rerun'].split()[1:2] == [c.get('status')]
            if c.get('status') in ('pass', 'fail') and hollow(c['script']):
                row.update(rerun='脚本只打印结果，没有任何计算：' + row['rerun'][:200], agrees=False)
        res['claims'].append(row)
    (out / 'rerun.json').write_text(json.dumps(res, ensure_ascii=False))


def record(out):
    it = issue()
    res = json.loads((Path(out) / 'rerun.json').read_text(encoding='utf-8'))
    if not res['ok']:
        return say(f'提交格式有误：{res["error"]}\n\n请按审计提示词里的 JSON 格式重新提交。')
    pid = res['paper']
    claims = load('claims.json', {})
    c = claims.get(pid)
    if not c or c['user'] != it['user'] or c['status'] != 'claimed':
        return say(f'你现在没有领取 `{pid}`。请先领取再提交。')
    d = res.pop('submitted')
    checked = [x['agrees'] for x in res['claims'] if x['agrees'] is not None]
    rerun_ok = bool(checked) and all(checked)
    rows = '\n'.join(f"| {x['label']} | {x['status']} | {x['severity'] or ''} | {x['rerun'] or '无脚本'} | "
                     f"{'✓' if x['agrees'] else ('✗' if x['agrees'] is False else '—')} |" for x in res['claims'])
    table = f'| 结论 | 提交状态 | 严重程度 | 复跑结果 | 一致 |\n|---|---|---|---|---|\n{rows}\n\n'
    if not rerun_ok:
        why = '没有任何脚本' if not checked else '有脚本的复跑结果和你写的 status 不一致（见 ✗）'
        return say(f'`{pid}` 退回：{why}。领取还在，修好后重新提交即可。\n\n{table}')
    subs = [s for s in load('submissions.json', []) if not (s['paper'] == pid and s['user'] == it['user'])]
    subs.append(dict(paper=pid, user=it['user'], issue=it['number'], at=now(), status='needs_check',
                     summary=str(d.get('summary', ''))[:500], n=len(res['claims']),
                     fails=sum(x['status'] == 'fail' for x in res['claims']), rerun_ok=True,
                     claims=res['claims']))
    c.update(status='submitted', submitted_at=now(), submission=it['number'])
    save('claims.json', claims)
    save('submissions.json', subs)
    subs, claims = refresh()
    s = next(x for x in subs if x['issue'] == it['number'])
    conf = '、'.join(f"{x['label']}（{x['severity']}）" for x in s.get('confirmed', []))
    if s['status'] == 'accepted':
        tail = f'已自动通过，记 {s["points"]} 分。' + (f'与他人独立结果一致的 fail（记为线索，等 Lean 核实后才算确认）：{conf}。' if conf else '')
        if s.get('unconfirmed'):
            tail += f'没有得到第二个人确认的：{"、".join(s["unconfirmed"])}（不计分）。'
    else:
        tail = (f'暂记 {s["points"]} 分。' + (f'与他人一致的 fail（待 Lean 核实）：{conf}。' if conf else '')
                + f'下面这些 fail 等另一个人独立复核：{"、".join(s.get("waiting", []))}。两人都判 fail 就按该档计分，并进入 Lean 核实。')
    say(f'收到 `{pid}` 的审计结果，脚本已在隔离环境复跑，全部一致。\n\n{table}{tail}')


def review():
    """维护者裁决，只在有争议时需要：/accept 标签1, 标签2 （指定确认哪些） 或 /reject（作废这份提交）。"""
    it = issue()
    line = os.environ.get('COMMENT', '').splitlines()[0].strip() if os.environ.get('COMMENT') else ''
    subs = load('submissions.json', [])
    s = next((x for x in subs if x['issue'] == it['number']), None)
    if not s:
        return say('没有找到这个 issue 对应的提交。')
    if line.startswith('/reject'):
        s['override'] = 'reject'
    else:
        s['override'] = [l.strip() for l in line[len('/accept'):].split(',') if l.strip()]
    s['reviewed_at'] = now()
    save('submissions.json', subs)
    subs, _ = refresh()
    s = next(x for x in subs if x['issue'] == it['number'])
    say(f'维护者已裁决 `{s["paper"]}`：' + ('作废，不计分。' if s['status'] == 'rejected' else
        f'记 {s["points"]} 分。' + (f'计分的问题：{"、".join(c["label"] for c in s["confirmed"])}（待 Lean 核实）。' if s['confirmed'] else '')))


def release_formalised(claims, lean):
    """领取人在领取之后已经交了这篇的形式化：释放领取，不再占名额（论文已归他，别人也领不走）。
    原地改 claims，返回释放的论文。"""
    forms = [(f.get('paper'), (f.get('user') or '').lower(), f.get('at') or '') for f in (lean.get('forms') or {}).values()]
    gone = [k for k, v in claims.items() if v.get('status') == 'claimed'
            and any(p == k and u == (v.get('user') or '').lower() and at >= v.get('at', '') for p, u, at in forms)]
    for k in gone:
        del claims[k]
    return gone


def expire():
    claims = load('claims.json', {})
    t = time.time()
    gone = [k for k, v in claims.items() if v['status'] == 'claimed'
            and t - datetime.strptime(v['at'], '%Y-%m-%dT%H:%M:%SZ').replace(tzinfo=timezone.utc).timestamp() > LEASE_HOURS * 3600]
    for k in gone:
        del claims[k]
    gone += release_formalised(claims, load('lean.json', {}))  # 兜底：交了形式化但当时没释放的
    save('claims.json', claims)
    try:  # 顺手给新推荐、还没取到引用数的论文补上（取不到就下次再试）
        import citations
        citations.main()
    except Exception as e:  # noqa: BLE001
        print('补引用数失败：', e)
    refresh()  # 过期的交叉复核领取会重新开放；赏金倍数随引用数更新
    import lean_desk  # Lean 分随规则和引用数变化，每小时全量重算一次；顺带自动复活存量旧账（有上限不死循环）
    st = lean_desk.state()
    revived = lean_desk.revive_stale(st)
    if revived:
        save(lean_desk.STATE, st)
        print('revived', revived)
    lean_desk.sync(st)
    print('released', gone)


STOPPED = ('Python 审计提交已于 2026-12-10 停收，审计台只收 Lean（和哥德巴赫台、DeepMind 一样）。\n\n'
           '请改用 Lean 流程：开标题为 `formalise <arXiv 编号>` 的 issue，交论文结论的 Lean 形式化。'
           '提示词：https://lizaixi01.github.io/paper-audit-desk/prompt/lean-zh.md ，'
           '规则：https://github.com/lizaixi01/paper-audit-desk/blob/main/docs/LEAN_PROCESS.md\n\n'
           '停收前的提交保留为历史记录，不再计分；停收前的贡献者都获得了「审计先驱者」荣誉徽章。')


def stopped():
    say(STOPPED)


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'stopped':
        stopped()
        sys.exit(0)
    {'claim': claim, 'add': add, 'review': review, 'expire': expire, 'refresh': refresh}.get(cmd, lambda: None)()
    if cmd == 'rerun':
        rerun(sys.argv[2])
    elif cmd == 'record':
        record(sys.argv[2])
