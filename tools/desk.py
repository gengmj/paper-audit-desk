"""论文审计台命令行（单文件，不用 clone 仓库；需要 python3 和已登录的 gh）。给 Agent 用：
下载：curl -O https://lizaixi01.github.io/paper-audit-desk/tools/desk.py （之后每次运行会自己更新）
  每次开工先运行 python3 desk.py mine：列出你的提交现在怎样了、哪些要你处理。
  所有命令都可以加 --json：只打印一个 JSON（status、next 告诉你下一步；命题状态码的白话在 meaning）。退出码：
    0 成功 · 1 没通过、被拒或用法错 · 2 机器问题（可重交）· 3 还在等结果 · 4 有回复但读不出结论
  python3 tools/desk.py login                                 第一次用：登录 GitHub（打印一个设备码，人在浏览器里点一下授权）
  python3 tools/desk.py mine [--user 名字]                      我的领取、形式化、命题现在的状态和下一步
  python3 tools/desk.py tasks [--topic 方向] [--limit 20] [--search 关键词] [--all]   列出可领取的论文（等交叉复核的排在前面）
      --all 也列出有人全部跳过、标了“暂时没法形式化”的论文（标「跳过」，排在最后），供第二人独立判断
  python3 tools/desk.py claim <arXiv 编号> [--wait] [--model …]  领取一篇（独占；交了形式化之后这篇一直归你）。--wait 等机器人登记，打印到期时间；
                                                               带 --model 就记在本机，之后的提交自动沿用
  python3 tools/desk.py claim --topic <方向>                   在某个方向里自动领下一篇
  方向：ai AI 理论 · econ 博弈、经济与运筹 · graph 图论与组合 · nt 数论与代数 · code 编码与量子信息 · seq 序列与密码函数 · alg 算法与复杂度 · other 分析、统计与几何
  python3 tools/desk.py prompt <arXiv 编号>                    打印完整的 Lean 形式化提示词（流程、规则、格式都在里面）
  python3 tools/desk.py todo [--severity 实质性] [--limit 20]   现在最缺人的 Lean 任务：等第二版、等证伪、等审核、等形式化的历史线索
  python3 tools/desk.py prompt tasks                          打印处理这些任务的提示词（给 AI 助手）
  python3 tools/desk.py formalise <arXiv 编号> <meta.json> <claims.lean>   交 Lean 形式化（可先只交陈述等审完冻结，也可顺手附证明/反例）；
      --wait 一直等到审计台 AI 审核完
  python3 tools/desk.py formalise <arXiv 编号> <meta.json>                全部写不出时（claims 为空、skipped 写明原因）只交 JSON
  python3 tools/desk.py solve A<n> <proofs.lean>                 批量提交整份已冻结命题的证明和反例（文件里写 theorem prove_claim_k / refute_claim_k）
  python3 tools/desk.py review A<n> <review.json>               审核别人的形式化（八项清单 + 读回，见 docs/LEAN_PROCESS.md）
  python3 tools/desk.py prove A<n>.claim_k <proof.lean>          单条交 Lean 证明（正文要有 theorem solution）
  python3 tools/desk.py refute A<n>.claim_k <proof.lean>         单条交 Lean 证伪（solution : ¬ 命题）
  python3 tools/desk.py equiv A<n>.claim_k A<m>.claim_j <proof.lean>   证明两份形式化等价
  python3 tools/desk.py misformal A<n>.claim_k <说明.md 或一句话>       报告形式化写错了
  python3 tools/desk.py appeal A<n>.claim_k                     自己的命题被审计台 AI 判 problem，觉得判错了：换一种提示复审一次
  python3 tools/desk.py stuck A<n>.claim_k "<卡在哪>"           自己冻结的命题证不出也找不到反例（例如缺 Mathlib 定理）：记下原因，mine 不再列进待办
  以上提交命令都可以加 --wait：等机器人回复，最后一行打印 JSON 结果。
  提交命令（formalise / prove / refute / misformal）请带上你是谁，进模型榜（网站「贡献榜」页）：
      --model <模型 id，如 gpt-6.2-sol、claude-opus-5-5、step-5；不带推理强度后缀，常用写法都认>
      --effort <minimal|low|medium|high|xhigh|max>   --harness <claude-code|codex|cursor|gemini-cli|…>
      Harness 按 tools/harnesses.json 的信号表认（AI_AGENT、CLAUDECODE、CODEX_*、OPENCODE、DSH_* 等），
      认不出就自己加 --harness <名字>；表里没有的名字记「其他」，原文留着。推理强度从 CLAUDE_EFFORT 等猜。
      也可以设环境变量 DESK_MODEL / DESK_HARNESS / DESK_EFFORT。提交必须报模型（不知道就 --model unknown），不影响计分。

  python3 tools/desk.py status <issue 号或链接> [--wait] [--timeout 秒]
      加 --wait 时，formalise 和 appeal 会继续等审计台 AI 的审核或复审结果。
      读机器人的结论，打印一行 JSON：{"status": "ok|fail|fault|rejected|pending", "id": …, "errors": [...]}
      退出码：0 ok · 1 fail/rejected · 2 fault（机器问题，可重交）· 3 还没回复 · 4 机器人回复了但没有 JSON（旧 issue）
  python3 tools/desk.py lean-check formalise <meta.json> <claims.lean>
  python3 tools/desk.py lean-check solve A<n> <proofs.lean>
  python3 tools/desk.py lean-check prove|refute A<n>.claim_k <proof.lean>
  python3 tools/desk.py lean-check equiv A<n>.claim_k A<m>.claim_j <proof.lean>
      提交前在本地跑和 CI 一样的检查（文本守卫、编译、类型、公理），打印 JSON。
      编译要在本仓库的 clone 里运行（lean/ 下先 lake exe cache get；目标命题要先 git pull 拿到）；
      没有 clone 或没装 Lean 时只做文本守卫，并说明跳过了编译。
  （Python 审计提交 submit/check 已于 2026-12-10 停收）
  python3 tools/desk.py add <arXiv 编号或链接> [为什么值得审] [--wait]
      推荐一篇没人审过的论文。机器人查重、查分类后进待审区，审计台 AI 读摘要判断能不能用 Lean 审计，能才进待领池。
      --wait 等到 AI 的判断：{"status": "ok|rejected", "screen": "ok|rejected", "claim": …, "why": …, "next": …}。
      每人每天最多推荐 100 篇。"""
import difflib, importlib.util, json, os, re, subprocess, sys, tempfile, time, urllib.request
from pathlib import Path

REPO = os.environ.get('PAPER_DESK_REPO', 'lizaixi01/paper-audit-desk')
SITE = os.environ.get('PAPER_DESK_SITE', f'https://{REPO.split("/")[0]}.github.io/{REPO.split("/")[1]}')
ROOT = Path(__file__).resolve().parents[1]


def fetch(path, timeout=30):
    with urllib.request.urlopen(f'{SITE}/{path}', timeout=timeout) as r:
        return r.read().decode()


def get(name):
    try:
        return json.loads(fetch(f'data/{name}'))
    except Exception:  # noqa: BLE001
        local = ROOT / 'data' / name
        if local.exists():
            return json.loads(local.read_text(encoding='utf-8'))
        sys.exit(f'读不到 {SITE}/data/{name}，检查网络')


def gh(*args, body=None):
    with tempfile.NamedTemporaryFile('w', suffix='.md', delete=False, encoding='utf-8') as f:
        f.write(body or '')
    out = subprocess.run(['gh', 'issue', 'create', '-R', REPO, *args, '--body-file', f.name], capture_output=True, text=True)
    os.unlink(f.name)
    if out.returncode:
        sys.exit(out.stderr.strip() or 'gh 失败：先运行 python3 desk.py login')
    url = out.stdout.strip().splitlines()[-1] if out.stdout.strip() else ''
    print(url, file=sys.stderr if JSON else sys.stdout)
    return url


JSON = False          # --json：只打印一个 JSON
AI = 'desk-ai'


def out(data, text=''):
    """--json 时打印 JSON，否则打印给人看的文字（没有文字时也打印 JSON）。"""
    print(json.dumps(data, ensure_ascii=False) if JSON or not text else text)


def now():
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())


def plus_days(at, days):
    import calendar
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime(calendar.timegm(time.strptime(at, '%Y-%m-%dT%H:%M:%SZ')) + days * 86400))


def owner(lean, pid):
    """论文归第一个交了形式化（写出了命题）的人（和 tools/ci.py 的 paper_owner 一致）。"""
    forms = [f for f in (lean.get('forms') or {}).values()
             if f.get('paper') == pid and not f.get('all_skipped') and not f.get('second_of') and f.get('user') != AI]
    return min(forms, key=lambda f: f.get('issue') or 0)['user'] if forms else None


COVER_DAYS = 0        # 和 tools/ci.py 一致：未覆盖的四类主结论在清点后立即开放给其他人接力
# 单文件运行，结论类别和简称与 ci.KINDS 保持一致。
KINDS = {'theorem': 'theorem', 'thm': 'theorem', 'lemma': 'lemma', 'lem': 'lemma', 'proposition': 'proposition',
         'prop': 'proposition', 'corollary': 'corollary', 'cor': 'corollary', 'example': 'example', 'ex': 'example',
         'definition': 'definition', 'def': 'definition', 'conjecture': 'conjecture', 'remark': 'remark',
         'table': 'table', 'figure': 'figure', 'algorithm': 'algorithm', 'construction': 'construction',
         'claim': 'claim', 'observation': 'observation', 'equation': 'equation', 'eq': 'equation', 'eqs': 'equation'}
CORE_TOKENS = {k for k, v in KINDS.items() if v in ('theorem', 'lemma', 'proposition', 'corollary')}
NON_CORE_TOKENS = (set(KINDS) - CORE_TOKENS) | {
    'fact', 'property', 'reduction', 'section', 'appendix', 'sublemma', 'scholium', 'notation', 'assumption', 'hypothesis',
}


def is_core_result(label):
    """覆盖率只认四类带编号主结论（Theorem / Lemma / Proposition / Corollary）。"""
    for tok in re.findall(r'[A-Za-z]+', str(label or '').lower()):
        if tok in NON_CORE_TOKENS:
            return False
        if tok in CORE_TOKENS:
            return True
    return False


def core_results(labels):
    return [r for r in (labels or []) if is_core_result(r)]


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


def _label_atoms(label):
    """和 ci.atoms 一样按类别和编号匹配，例如 Lem. 2.4 与 Lemma 2.4 (ii)。"""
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


def _norm_label(label):
    return re.sub(r'\s+', ' ', str(label or '')).strip().lower()


def _same_label(a, b):
    ka, kb = _norm_label(a), _norm_label(b)
    if ka == kb:
        return bool(ka)
    # 整条与子项可以对应，双方都指明子项时须一致。
    left, right = _label_atoms(ka), _label_atoms(kb)
    return any(x == y and _sub_match(p, q) for x, p in left for y, q in right)


def coverage(f):
    """(覆盖比例, 缺的主结论)：审计台 AI 审核时清点；只统计四类主结论，没清点过的算 0。"""
    cov = f.get('coverage') or {}
    res = core_results(cov.get('results') or [])
    if not res:
        return 0.0, []
    missing = [m for m in (cov.get('missing') or []) if is_core_result(m) and any(_same_label(m, r) for r in res)]
    # 清点按 results 计数。同一结论缺多个子项时只扣一次，明细仍逐项返回。
    unique = set(res)
    gaps = sum(any(_same_label(r, m) for m in missing) for r in unique)
    return (len(unique) - gaps) / len(unique), missing


def open_missing(lean, pid):
    """论文已清点但还没被任何人覆盖的四类主结论（立即开放接力）。"""
    forms = [f for f in (lean.get('forms') or {}).values()
             if f.get('paper') == pid and not f.get('all_skipped') and not f.get('second_of')
             and str(f.get('user', '')).lower() != AI and (f.get('coverage') or {}).get('results')]
    if not forms:
        return []
    ref = max((core_results(f['coverage']['results']) for f in forms), key=len)
    if not ref:
        return []
    covered = set()
    for f in forms:
        _, miss = coverage(f)
        got = [r for r in core_results(f['coverage']['results']) if not any(_same_label(r, x) for x in miss)]
        covered |= {r for r in ref if any(_same_label(r, x) for x in got)}
    return [r for r in ref if r not in covered]


def open_claims(lean, pid=None):
    """已冻结但还没证明或证伪的命题（向所有人开放接力 prove / refute）。"""
    return [c for c in (lean.get('claims') or {}).values()
            if (pid is None or c.get('paper') == pid) and c.get('status') == 'frozen'
            and not c.get('result') and str(c.get('user') or '').lower() != AI]


def login():
    """第一次用：装好 gh 后登录。gh 会打印一个设备码和网址，人在浏览器里输入设备码、点授权，之后全交给 Agent。"""
    if subprocess.run(['sh', '-c', 'command -v gh'], capture_output=True).returncode:
        sys.exit('没有找到 gh（GitHub 命令行）。安装：macOS `brew install gh`；Windows `winget install GitHub.cli`；'
                 'Ubuntu `sudo apt install gh`；其他见 https://cli.github.com 。装好后再运行 python3 desk.py login')
    who = me()
    if who:
        return out(dict(status='ok', user=who, next='python3 desk.py mine'), f'已登录：@{who}。下一步：python3 desk.py mine')
    print('下面会打印一个 8 位设备码和网址：请人打开网址、输入设备码、点授权（只需要做这一次）。', file=sys.stderr)
    code = subprocess.run(['gh', 'auth', 'login', '-h', 'github.com', '-p', 'https', '-w', '-s', 'gist']).returncode
    who = me()
    if code or not who:
        sys.exit('登录没有完成，再运行一次 python3 desk.py login')
    out(dict(status='ok', user=who, next='python3 desk.py mine'), f'已登录：@{who}。下一步：python3 desk.py mine')


def self_update():
    """单独下载的 desk.py 每 5 分钟最多查一次新版本，有就换成新版并重新运行（在仓库 clone 里、或设了 DESK_NO_UPDATE 时不查）。
    查一次只取一个文件，最多等 5 秒，没网就用旧的。"""
    me_file = Path(__file__).resolve()
    if os.environ.get('DESK_NO_UPDATE') or (ROOT / 'lean' / 'lakefile.toml').is_file():
        return
    stamp = me_file.with_name('.desk.py.checked')
    if stamp.exists() and time.time() - stamp.stat().st_mtime < 300:
        return
    try:
        new = fetch(f'tools/desk.py?t={int(time.time()) // 300}', timeout=5)   # 带时间参数，绕过 CDN 缓存
        stamp.write_text(now(), encoding='utf-8')
    except Exception:  # noqa: BLE001  没网就用旧的
        return
    if new.startswith('"""') and new != me_file.read_text(encoding='utf-8'):
        me_file.write_text(new, encoding='utf-8')
        print('desk.py 已更新到最新版，重新运行。', file=sys.stderr)
        os.execv(sys.executable, [sys.executable, str(me_file)] + sys.argv[1:])


def full_prompt(pid):
    """一份完整、自足的提示词：流程 + Lean 形式化的规则和格式。prompt tasks 给处理别人命题的任务。"""
    head = ('# 论文审计台：你要做的事\n\n'
            '1. 每次开工先运行 `python3 desk.py mine --json`，有要你处理的（disputed 的命题、自己冻结了还没证明或证伪的命题）先处理。\n'
            '2. 领取：`python3 desk.py claim <arXiv 编号> --wait --json --model <你的模型 id> --effort <推理强度>`。领到后这篇只归你；模型报一次就记下，之后的提交自动沿用。\n'
            '3. 形式化：按下面的规则写 meta.json 和 claims.lean；认为某条结论有问题，在同一个 claims.lean 里附上反例\n'
            '   `theorem refute_claim_k : ¬ claim_k := …`。先 `python3 desk.py lean-check formalise meta.json claims.lean --json`。\n'
            '4. 提交：`python3 desk.py formalise <arXiv 编号> meta.json claims.lean --wait --json`，会一直等到审计台 AI 审核完。\n'
            '   结果里 disputed 的命题照 why 改好后重新 formalise；确信 AI 判错了，可以 `python3 desk.py appeal A<n>.claim_k --wait --json` 复审一次。\n'
            '5. 之后的第二版、等价、定性、核对版本、重算、公示都是自动的（过了自动关卡当场公示）。冻结后 7 天内，你自己的命题只有你能交 prove / refute。\n'
            '6. 每个命令都看 JSON 里的 status 和 next；退出码 0 成功、1 没通过、2 机器问题可重交、3 还在等。\n\n')
    if pid in ('tasks', 'leads'):
        return head + fetch('prompt/tasks-zh.md')
    return head + f'论文：https://arxiv.org/abs/{pid}\n\n' + fetch('prompt/lean-zh.md')


def me():
    out = subprocess.run(['gh', 'api', 'user', '--jq', '.login'], capture_output=True, text=True)
    return out.stdout.strip()


def lead_rank(c):
    """0 有实质性历史线索 · 1 有其他历史线索 · 2 没有（和 ci.lead_rank 一致）。"""
    leads = (c or {}).get('leads') or []
    return 0 if any(x.get('severity') == '实质性' for x in leads) else 1 if leads else 2


def free(claims, user='', flagged=False, lean=None):
    """可领取或可接力的论文：有历史线索等形式化的最先（实质性优先），然后是等交叉复核的（自己没审过），最后是没人审过或有未完成部分可接力的。
    已经全覆盖且没有 open 命题的，以及别人正在领取的不列出。
    有人全部跳过、标了“暂时没法形式化”的（skip_reports）默认不列出；flagged=True 时列出并排在最后。"""
    lean = get('lean.json') if lean is None else lean

    def ok(t):
        c = claims.get(t['id'])
        if owner(lean, t['id']):
            return bool(open_missing(lean, t['id'])) or bool(open_claims(lean, t['id']))
        return (flagged or not t.get('skip_reports')) and (
            not c or (c['status'] == 'check' and user not in c.get('auditors', [])) or (c['status'] == 'done' and c.get('leads')))
    rows = [t for t in get('tasks.json') if ok(t)]
    # 线索优先，再交叉复核，其余按引用数从高到低（知名论文有赏金）
    return sorted(rows, key=lambda t: (bool(t.get('skip_reports')), lead_rank(claims.get(t['id'])),
                                       claims.get(t['id'], {}).get('status') != 'check', -(t.get('citations') or 0)))


FAME_MAX = 50
LANDMARK_FAME = 20


def bounty(t):
    """知名度倍数（和 tools/ci.py 的 fame 一致）：√引用数 ÷ 3，最低 1、最高 50；里程碑论文保底 20（高引按实际更高算）。"""
    try:
        cites = max(0.0, float(t.get('citations') or 0))
    except (TypeError, ValueError):
        cites = 0.0
    base = min(float(FAME_MAX), max(1.0, round(cites ** 0.5 / 3, 1)))
    return max(float(LANDMARK_FAME), base) if str(t.get('spotlight') or '').startswith('里程碑') else base


def tasks(argv):
    limit = int(argv[argv.index('--limit') + 1]) if '--limit' in argv else 20
    q = argv[argv.index('--search') + 1].lower() if '--search' in argv else ''
    tp = argv[argv.index('--topic') + 1] if '--topic' in argv else ''
    claims, lean = get('claims.json'), get('lean.json')
    rows = [t for t in free(claims, me(), '--all' in argv, lean=lean)
            if q in ((t.get('title') or '') + (t.get('field') or '')).lower() and (not tp or t.get('topic') == tp)]
    if JSON:
        items = []
        for t in rows[:limit]:
            row = dict(id=t['id'], title=t.get('title'), field=t.get('field'), topic=t.get('topic'),
                       citations=t.get('citations') or 0, bounty=bounty(t),
                       leads=len((claims.get(t['id']) or {}).get('leads') or []),
                       skipped_before=bool(t.get('skip_reports')))
            if owner(lean, t['id']):
                miss = open_missing(lean, t['id'])
                oc = open_claims(lean, t['id'])
                row['relay'] = True
                if miss:
                    row['missing'] = miss[:20]
                if oc:
                    row['open_claims'] = [x['id'] for x in oc[:20]]
                    if not miss:
                        row['next'] = f'python3 desk.py prove {oc[0]["id"]} solution.lean --wait --json'
            items.append(row)
        return out(dict(status='ok', total=len(rows), next='python3 desk.py claim <id> --wait --json', tasks=items))
    print(f'可领取 / 可接力 {len(rows)} 篇（标「线索」的有历史线索、「接力」的有未覆盖结论或 open 命题可接力）：')
    for t in rows[:limit]:
        c = claims.get(t['id'])
        tag = '接力' if owner(lean, t['id']) else '跳过' if t.get('skip_reports') else '线索' if (c or {}).get('leads') else '复核' if c else '    '
        b = f'赏金×{bounty(t):g}' if bounty(t) > 1 else ''
        print(f"{t['id']:15} {tag} {b:6} 引用{t.get('citations') or 0:<5} {(t.get('field') or '')[:16]:16} {(t.get('title') or '')[:70]}")


def todo(argv, user=None):
    """不领新论文时能做的事（审核、第二版、等价由审计台 AI 做）：
    ① 还没人形式化的历史线索；② 待接力的冻结 open 命题（可直接 prove / refute）；③ 还没覆盖的四类主结论。"""
    limit = int(argv[argv.index('--limit') + 1]) if '--limit' in argv else 20
    sev = argv[argv.index('--severity') + 1] if '--severity' in argv else ''
    user = (me() if user is None else user).lower()
    lean = get('lean.json')
    forms = lean.get('forms', {})
    paper_main = {}
    for f in forms.values():
        m_lbl = ((f.get('coverage') or {}).get('main') or '').strip()
        if m_lbl and f.get('paper') and f['paper'] not in paper_main:
            paper_main[f['paper']] = m_lbl
    open_list = []
    for c in open_claims(lean):
        if (c.get('user') or '').lower() == user:
            continue
        m_lbl = paper_main.get(c.get('paper') or '', '')
        # 仅引用主定理的例子也含相同编号，主定理标记仍要求完整标签相同。
        is_main = bool(m_lbl and _norm_label(m_lbl) == _norm_label(c.get('label')))
        open_list.append(dict(claim=c['id'], paper=c['paper'], label=c.get('label'), author=c.get('user'),
                              is_main=is_main, why=str(c.get('open') or '')[:200],
                              next=f'python3 desk.py prove {c["id"]} solution.lean --wait --json（找到反例则用 refute）'))
    open_list.sort(key=lambda x: (not x['is_main'], x['paper'], x['claim']))
    gaps = [dict(paper=pid, missing=miss, owner=owner(lean, pid),
                 next=f'python3 desk.py formalise {pid} … 只写这几条；在补上的结论里找到错或证出主定理照常计分')
            for pid in sorted({f.get('paper') for f in forms.values() if f.get('paper')}) if (miss := open_missing(lean, pid))
            and (owner(lean, pid) or '').lower() != user]
    leads = [dict(paper=x['paper'], severity=x.get('severity'), label=x.get('label'),
                  next=f'python3 desk.py claim {x["paper"]} --wait --json')
             for x in get('lean_queue.json') if (x.get('lean') or {}).get('status') == 'queued' and (not sev or x.get('severity') == sev)
             and not owner(lean, x['paper'])]
    if JSON:
        return out(dict(status='ok', leads=leads[:limit], open_claims=open_list[:limit], gaps=gaps[:limit]))
    print(f'① 历史线索等形式化 {len(leads)} 条（python3 desk.py claim <arXiv 编号> 领取，照常 formalise，务必覆盖这条结论）：')
    for x in leads[:limit]:
        print(f"{x['paper']:12} {x['severity'] or '':4} {str(x['label'] or '')[:70]}")
    print(f'\n② 待接力的冻结 open 命题 {len(open_list)} 条（直接 prove / refute，证出主定理或找到错接力者拿 80% 分）：')
    for x in open_list[:limit]:
        star = '[主定理] ' if x['is_main'] else ''
        print(f"{x['claim']:14} {x['paper']:12} {star}{str(x['label'] or '')[:50]}")
    print(f'\n③ 未覆盖的主结论 {len(gaps)} 篇（立即开放接力，formalise 这篇论文、只写这几条即可）：')
    for x in gaps[:limit]:
        print(f"{x['paper']:12} @{x['owner']} 缺：{'、'.join(x['missing'][:8])}")
    print('\n其余时候：python3 desk.py tasks 领一篇新论文。')


def mine(user):
    """我的领取、形式化和命题：现在什么状态、下一步做什么。--json 给 Agent。"""
    lean, leases = get('lean.json'), get('claims.json')
    claims, forms = lean.get('claims', {}), lean.get('forms', {})
    u = user.lower()
    todo_items, waiting, done = [], [], []
    for pid, c in sorted(leases.items()):
        if c.get('status') == 'claimed' and c.get('user', '').lower() == u and not owner(lean, pid):
            todo_items.append(dict(paper=pid, status='claimed', since=c.get('at'),
                                   next=f'python3 desk.py prompt {pid}；写好后 python3 desk.py formalise {pid} meta.json claims.lean --wait --json'))
    latest = {}  # 同一作者同一篇论文只给最新版的证明排第二版，和 lean_desk.active_second_claims 一致
    disputed = {c.get('form') for c in claims.values() if c.get('status') == 'disputed'}
    for f in sorted(forms.values(), key=lambda f: f.get('issue') or 0):
        pid = f.get('paper')
        if str(f.get('user', '')).lower() != u:
            continue
        latest[pid] = f
        if (owner(lean, pid) or '').lower() != u or f.get('all_skipped'):
            continue
        mine_forms = [g for g in forms.values() if g.get('paper') == pid and str(g.get('user', '')).lower() == u]
        best = max(mine_forms, key=lambda g: (coverage(g)[0], g.get('issue') or 0))
        if best is not f or not coverage(f)[1]:
            continue
        frac, miss = coverage(f)
        still = open_missing(lean, pid)
        if not still:
            continue
        todo_items.append(dict(paper=pid, form=f.get('id'), status='incomplete', coverage=round(frac, 3), missing=still,
                               next=f'想拿全篇审计分可补全 {pid}：重交一份 formalise，写上 {"、".join(still[:10])}（写不出的在 skipped 写明原因）；'
                                    f'已过审的命题照常有效，未覆盖结论也已向所有人开放接力'))
    for c in sorted(claims.values(), key=lambda c: c['id']):
        if c.get('user', '').lower() != u:
            continue
        st = c.get('status')
        form = forms.get(c.get('form')) or {}
        row = dict(claim=c['id'], paper=c['paper'], label=c.get('label'), status=st)
        if st == 'disputed':
            ai = [r for r in c.get('reviews', []) if r.get('verdict') == 'problem']
            row['why'] = (ai[-1].get('note') if ai else '') or ''
            if (c.get('appeal') or {}).get('status') == 'open':
                row.update(status='appealing', issue=c['appeal'].get('issue'), next='python3 desk.py mine --json')
                waiting.append(row)
                continue
            row['next'] = (f'照 why 改好后重新 python3 desk.py formalise {c["paper"]} …' +
                           ('' if c.get('appeal') else f'；确信判错了：python3 desk.py appeal {c["id"]} --wait --json'))
            todo_items.append(row)
        elif st == 'frozen' and c.get('open'):
            row.update(status='stuck', why=str(c['open'])[:500],
                       next=(f'已记为 open（原因见 why），不再催你补证；其他人或审计台 AI 可以接力证明或找反例，你以后做出来也照常 '
                             f'python3 desk.py prove|refute {c["id"]} proof.lean --wait --json'))
            waiting.append(row)
        elif st == 'frozen':
            row['next'] = (f'还没证明或证伪：可一次批量提交 python3 desk.py solve {c["form"]} proofs.lean --wait --json'
                           f'（或单条 prove|refute {c["id"]} proof.lean --wait --json）。试过证不出也找不到反例：'
                           f'python3 desk.py stuck {c["id"]} "<卡在哪、缺哪条定理>" --wait --json，之后不再列进待办')
            todo_items.append(row)
        elif st == 'pending':
            row['next'] = '等审计台 AI 审核（一般一小时内）'
            waiting.append(row)
        elif st == 'refuted' or (st == 'proved' and form.get('package') and form is latest.get(c['paper'])):
            j = c.get('judge') or {}
            conf = any((claims.get(e['other']) or {}).get('status') not in (None, 'retired')
                       and claims[e['other']].get('user', '').lower() != u for e in c.get('equiv', []))
            reports = any(r.get('status') == 'open' for r in c.get('reports', []))
            d = c.get('differ') or {}
            if st == 'proved' and conf:
                done.append(row)
            elif not conf and d.get('outcome') == 'original':
                why = '；'.join(str(x.get('difference') or x.get('why') or '')[:300] for x in d.get('verdicts') or [])
                row.update(status='misformal_suspected', why=why[:500], next=f'python3 desk.py prompt {c["paper"]}')
                todo_items.append(row)
            elif st == 'proved':
                # Lean 证明通过后，审计包还要有独立等价才能计分（lean_desk.proof_counts）。
                row['why'] = ('两版差异还没有定论，等人核对' if d else
                              '同一份形式化还有争议命题，第二版暂缓' if c['form'] in disputed else
                              '还没有有效的独立第二版等价证明，暂未计分')
                row['next'] = 'python3 desk.py mine --json'
                waiting.append(row)
            elif not conf:
                row['next'] = ('两版证不出等价，模型也没判出是哪一版读错了，等人来看' if d else
                               '等审计台 AI 写第二版并证明等价' if (c.get('ai_second') or {}).get('tries', 0) < 3
                               else '审计台 AI 写不出第二版，等别人独立再写一份')
                waiting.append(row)
            elif reports:
                row.update(status='confirmed', next='有人提了异议，已撤下公示，等审计台 AI 复核')
                waiting.append(row)
            elif c.get('checked') or j.get('passed'):
                row.update(status='published', severity=c.get('severity'))
                done.append(row)
            elif j:
                row.update(status='confirmed', severity=c.get('severity'),
                           next=('已在 ' + j['version']['corrected_in'] + ' 改正，不进展示厅') if (j.get('version') or {}).get('corrected_in')
                           else '自动关卡没通过（重算没确认反例或版本核对没过），不进展示厅')
                done.append(row)
            else:
                row.update(status='confirmed', next='等自动关卡（定性、核对版本、重算）')
                waiting.append(row)
        else:
            done.append(row)
    for r in todo_items + waiting + done:
        r['meaning'] = CLAIM_STATUS.get(r['status'], '')
    points = sum(r.get('points', 0) for r in get('lean_credits.json') if str(r.get('user', '')).lower() == u)
    auth_errs = latest_ai_auth_errors()
    data = dict(status='ok', user=user, points=points, todo=todo_items, waiting=waiting, done=done,
                next=todo_items[0]['next'] if todo_items else '没有要你处理的；python3 desk.py tasks 领新论文')
    if auth_errs:
        data['ai_auth_errors'] = auth_errs
    if JSON:
        return out(data)
    print(f'@{user}：{points} 分')
    if auth_errs:
        print('\n⚠ 审计台 AI 密钥异常（401/403，请维护者检查对应 GitHub Secret）：')
        for e in auth_errs:
            print(f"  {e['provider']}: {e['error']}（{e['lane']} {e['at']}）")
    for title, rows in (('要你处理', todo_items), ('等结果', waiting), ('已结束', done)):
        print(f'\n{title} {len(rows)} 项：')
        for r in rows:
            print(f"  {r.get('claim') or r.get('paper'):16} {r['status']:10} {r.get('next', '')}" +
                  (f"\n      含义：{r['meaning']}" if r.get('meaning') else '') + (f"\n      why：{r['why'][:200]}" if r.get('why') else ''))
    print('\n下一步：' + data['next'])


def latest_ai_auth_errors():
    """读取 data/ai_usage.json 各车道最近一轮的 401/403 密钥报错；恢复后新一轮无报错即自动消失。"""
    try:
        rows = get('ai_usage.json') or []
    except Exception:  # noqa: BLE001
        return []
    latest_by_lane = {}
    for r in rows:
        if isinstance(r, dict) and r.get('at'):
            lane = r.get('lane') or 'all'
            if lane not in latest_by_lane or str(r['at']) >= str(latest_by_lane[lane]['at']):
                latest_by_lane[lane] = r
    out_errs, seen = [], set()
    for lane, r in sorted(latest_by_lane.items()):
        for provider, err in sorted((r.get('auth_errors') or {}).items()):
            if provider not in seen:
                seen.add(provider)
                out_errs.append(dict(provider=provider, error=str(err), lane=lane, at=r.get('at', '')))
    return out_errs


def check(path):
    d = json.loads(Path(path).read_text(encoding='utf-8'))
    ok = True
    for c in d.get('claims', []):
        if c.get('status') not in ('pass', 'fail', 'untestable'):
            print('✗ status 只能是 pass/fail/untestable：', c.get('label')); ok = False; continue
        if not c.get('script'):
            print('·', c.get('label'), c['status'], '（无脚本）'); ok = ok and c['status'] != 'fail'; continue
        with tempfile.TemporaryDirectory() as tmp:
            Path(tmp, 'c.py').write_text(c['script'], encoding='utf-8')
            try:
                p = subprocess.run([sys.executable, '-I', 'c.py'], cwd=tmp, capture_output=True, text=True, timeout=120)
                line = ([l for l in p.stdout.splitlines() if l.startswith('CHECK ')] or ['没有 CHECK 行'])[-1]
            except subprocess.TimeoutExpired:
                line = '超时'
        agree = line.split()[1:2] == [c['status']]
        ok = ok and agree
        print('✓' if agree else '✗', c.get('label'), c['status'], '|', line[:160])
    print('可以提交' if ok else '有问题，先修好再提交')
    return ok


CLAIM = re.compile(r'^A\d+(?:s\d+)?\.claim_\d+$')
FORM_ID = re.compile(r'^A\d+$')
FORM = re.compile(r'^A\d+$')
BOT = 'github-actions[bot]'
RESULT = re.compile(r'<!-- desk-result (\{.*?\}) -->', re.S)
BODY_SEP = '\n\n---\n\n**审计台机器人**：'   # 和 .github/actions/commit-and-reply 追加到正文的分隔一致
EXIT = {'ok': 0, 'fail': 1, 'rejected': 1, 'fault': 2, 'pending': 3, 'unknown': 4}
# 状态码的白话：mine、status 的输出里放在 meaning。前 8 个和 tools/ci.py 的 STATUS_ZH 一致（机器人回复用那份）。
CLAIM_STATUS = {
    'pending': '等审计台 AI 审核',
    'disputed': '审核没通过（原因见 why），照 why 改好后重交',
    'frozen': '审核通过，Lean 写法定下来了；还没人证明它成立，也没人推翻它',
    'proved': '已证明成立：有 Lean 证明，按这份 Lean 写法这条结论成立',
    'refuted': '已被推翻：有 Lean 反例，按这份 Lean 写法这条结论不成立；'
               '还要有独立的第二版证明两版等价，并通过自动关卡（定性、核对版本、重算），才算 Lean 确认的问题',
    'retired': '已作废，不再算数',
    'second': '审计台 AI 照原文盲写的第二版，只用来和原版对照',
    # 下面这些只出现在 mine 里
    'claimed': '论文领到了，等你交形式化',
    'incomplete': '形式化还缺几条结论没写',
    'appealing': '复审申请已受理，等审计台 AI 回复',
    'stuck': '你记过证不出，等审计台 AI 找反例',
    'misformal_suspected': '两家模型都认为原来的 Lean 写法和原文不符，照 why 改好后重新 formalise；有异议可用 misformal 说明',
    'confirmed': 'Lean 证伪，独立的第二版也证明了等价；还要通过自动关卡（定性、核对版本、重算）才算 Lean 确认的问题',
    'published': 'Lean 确认的问题：通过了自动关卡，已公示在问题页',
}


def need(ok, usage):
    if not ok:
        sys.exit('用法：python3 desk.py ' + usage)


def fit(body, files, title):
    """issue 正文上限 65536 字：太长就把文件放进自己的 Gist（不公开列出），正文只留链接，机器人会去取。
    files：[(文件名, 内容)]，文件名的后缀要对（.json / .lean），机器人按后缀找。"""
    if len(body) <= 60000:
        return body
    if not files:
        sys.exit('正文超过 6 万字，写短一点')
    with tempfile.TemporaryDirectory() as t:
        paths = []
        for name, text in files:
            Path(t, name).write_text(text, encoding='utf-8')
            paths.append(str(Path(t, name)))
        out = subprocess.run(['gh', 'gist', 'create', *paths], capture_output=True, text=True)
    if out.returncode:
        sys.exit(f'正文太长，自动放进 Gist 失败：{out.stderr.strip()}。也可以在网页上开 {title} 的 issue，把文件拖进正文作附件'
                 '（GitHub 不收 .lean，先把 Lean 文件改名成 xxx.lean.txt）')
    url = out.stdout.strip().splitlines()[-1]
    print('正文较长，已放进 Gist：', url, file=sys.stderr)
    return f'正文较长，文件放在 Gist：{url}\n'


def issue_number(ref):
    # 评论链接末尾的 #issuecomment-123 是评论号；#42、owner/repo#42 则是 issue 简写。
    value = ref.strip()
    if '://' in value or '/issues/' in value:
        value = re.split(r'[?#]', value, maxsplit=1)[0]
    m = re.search(r'(\d+)\s*$', value.rstrip('/'))
    if not m:
        sys.exit(f'看不出 issue 号：{ref}')
    return int(m.group(1))


def body_result(n):
    """成功的结论不发评论（免得发邮件），机器人把它追加在 issue 正文末尾。
    只在正文最后一次是机器人改的时候才信，取最后一个 desk-result（机器人追加在最末尾）。"""
    owner, name = REPO.split('/')
    query = ('query($o:String!,$r:String!,$n:Int!){repository(owner:$o,name:$r)'
             '{issue(number:$n){body url editor{login}}}}')
    out = subprocess.run(['gh', 'api', 'graphql', '-f', f'query={query}', '-F', f'o={owner}', '-F', f'r={name}',
                          '-F', f'n={n}'], capture_output=True, text=True)
    if out.returncode:
        return None
    try:
        it = json.loads(out.stdout)['data']['repository']['issue'] or {}
    except (ValueError, KeyError, TypeError):
        return None
    if ((it.get('editor') or {}).get('login') or '') not in (BOT, BOT.removesuffix('[bot]')):
        return None
    body = it.get('body') or ''
    if BODY_SEP not in body:
        return None
    # 只看机器人最后追加的那一段：前面是提交者写的，里面的标记不算
    tail = body.rsplit(BODY_SEP, 1)[1]
    m = RESULT.search(tail)
    if not m:
        return None
    return dict(json.loads(m.group(1)), issue=n, url=it.get('url'), text=RESULT.sub('', tail).strip())


def paginated_comments(text):
    """gh api --paginate 会连续输出多个 JSON 数组。按页解码，保留评论正文里的 ][。"""
    decoder = json.JSONDecoder()
    pos = 0
    while pos < len(text):
        if text[pos].isspace():
            pos += 1
            continue
        page, pos = decoder.raw_decode(text, pos)
        yield from page


def result(n, kind=None):
    """机器人对 issue n 的结论：出错、被拒在机器人评论里，成功的在 issue 正文末尾；都没有就是 pending。
    kind：只要这一类的结论（例如审计台 AI 之后补的 ai-review），没有就是 pending。"""
    out = subprocess.run(['gh', 'api', '--paginate', f'repos/{REPO}/issues/{n}/comments'], capture_output=True, text=True)
    if out.returncode:
        sys.exit(out.stderr.strip() or 'gh 失败：先运行 python3 desk.py login')
    found = last = None
    for c in paginated_comments(out.stdout):
        if (c.get('user') or {}).get('login') != BOT:   # 只信机器人，别人在评论里写的不算
            continue
        last = c
        m = RESULT.search(c.get('body') or '')
        k = json.loads(m.group(1)).get('kind', '') if m else ''
        if m and (k == kind if kind else not str(k).startswith('ai-')):   # 审计台 AI 之后补的结论只按 kind 取
            found = dict(json.loads(m.group(1)), issue=n, url=c.get('html_url'),
                         text=RESULT.sub('', c['body']).strip())
    if found:
        return found
    if kind:
        return dict(status='pending', issue=n)
    quiet = body_result(n)
    if quiet:
        return quiet
    if last:   # 旧 issue 或别的流程的回复，没有 JSON：原样给出，让人或 Agent 自己读
        return dict(status='unknown', issue=n, url=last.get('html_url'), text=(last.get('body') or '').strip())
    return dict(status='pending', issue=n)


def poll_result(n, wait, end, kind=None, interval=30):
    """各阶段共用一个截止时间；即使超时也先读一次已有的回复。"""
    r = result(n, kind)
    while wait and r['status'] == 'pending':
        remaining = end - time.monotonic()
        if remaining <= 0:
            break
        time.sleep(min(interval, remaining))
        r = result(n, kind)
    return r


def status(ref, wait=False, timeout=3600, then=None):
    """then：结论是 ok 之后，再等审计台 AI 补的那一类结论（formalise 等 ai-review，appeal 等 ai-appeal），合在一起打印。"""
    n = issue_number(ref)
    end = time.monotonic() + timeout
    r = poll_result(n, wait, end)
    if r['status'] == 'pending':
        r['next'] = f'python3 desk.py status {n} --wait --json'
    if r.get('kind') == 'add' and r['status'] == 'ok' and r.get('screen') == 'pending':
        return add_status(r, wait, end)
    # 直接运行 status --wait 也要接着等，与提交时加 --wait 的行为一致。
    then = then or {'formalise': 'ai-review', 'appeal': 'ai-appeal'}.get(r.get('kind'))
    if then and wait and r['status'] == 'ok' and r.get('claims'):
        a = poll_result(n, wait, end, then)
        if a['status'] == 'pending':
            r.update(status='pending', review='pending', message='审计台 AI 还没回复，过一会儿再查',
                     next=f'python3 desk.py status {n} --wait --json')
        else:
            r.update(status=a['status'], review=a.get('claims'), why=a.get('why') or {}, next=a.get('next') or '')
            for key in ('coverage', 'missing', 'incomplete', 'errors'):
                if key in a:
                    r[key] = a[key]
    states = r.get('review') if isinstance(r.get('review'), dict) else r.get('claims') if isinstance(r.get('claims'), dict) else {}
    if states:   # {命题: 状态码} 旁边给白话，不用去查 refuted 是什么意思
        r['meaning'] = {k: CLAIM_STATUS.get(v, '') for k, v in states.items()}
    print(json.dumps(r, ensure_ascii=False))
    return EXIT.get(r['status'], 1)


def add_status(r, wait, end):
    """推荐：机器人收下后（screen=pending）再等审计台 AI 的判断（ai-add），合在一起打印。"""
    a = poll_result(r['issue'], wait, end, 'ai-add', interval=60)
    if a['status'] == 'pending':
        r.update(status='pending', message='审计台 AI 还没判断，过一会儿再查',
                 next=f'python3 desk.py status {r["issue"]} --wait --json')
    else:
        r.update(status=a['status'], screen=a['status'], claim=a.get('claim', ''), why=a.get('why', ''), next=a.get('next', ''))
    print(json.dumps(r, ensure_ascii=False))
    return EXIT.get(r['status'], 1)


def arxiv_id(ref):
    """arXiv 编号的各种写法 → 不带版本号的编号：2501.01234、arXiv:2501.01234v2、https://arxiv.org/abs/…、/pdf/….pdf、math/0207208。"""
    x = re.sub(r'^(?:https?://)?(?:www\.)?arxiv\.org/(?:abs|pdf)/', '', ref.strip(), flags=re.I)
    x = re.sub(r'^arxiv:\s*', '', x, flags=re.I).removesuffix('.pdf').strip('/')
    x = re.sub(r'v\d+$', '', x)
    return x if re.fullmatch(r'\d{4}\.\d{4,5}|[a-z-]+(?:\.[A-Z]{2})?/\d{7}', x) else None


def add(argv, wait):
    need(argv, 'add <arXiv 编号或链接> [为什么值得审]')
    pid = arxiv_id(argv[0])
    need(pid, f'看不出 arXiv 编号：{argv[0]}（写成 2501.01234 或 https://arxiv.org/abs/2501.01234）')
    if any(t.get('id') == pid for t in get('tasks.json') or []):
        out(dict(status='rejected', paper=pid, reason='duplicate', next=f'python3 desk.py claim {pid} --wait --json'),
            f'{pid} 已经在待领池里，可以直接领取')
        sys.exit(EXIT['rejected'])
    if any(p.get('id') == pid for p in get('papers.json') or []):
        out(dict(status='rejected', paper=pid, reason='audited', next=''), f'{pid} 已经审计过')
        sys.exit(EXIT['rejected'])
    url = gh('--title', f'add {pid}', body=' '.join(argv[1:]))
    if wait:
        sys.exit(status(url, wait=True, timeout=7200))
    out(dict(status='pending', paper=pid, url=url, next=f'python3 desk.py status {url} --wait --json'), url)


AGENT = {}   # main() 从 --model / --harness / --effort 读进来
MODEL_ENV = ('ANTHROPIC_MODEL', 'CLAUDE_MODEL', 'CODEX_MODEL', 'OPENAI_MODEL', 'GEMINI_MODEL', 'STEP_MODEL')
DATE_SUFFIX = re.compile(r'-(?:19|20)\d{6}$')                       # claude-opus-4-5-20251101
SOFT_SUFFIX = re.compile(r'[-_](?:thinking|think|fast|latest|preview)$')   # 推理模式/别名，不是另一个模型
# claude-4-5-sonnet → claude-sonnet-4.5；claude-opus4-5 → claude-opus-4.5
CLAUDE_VARIANT = (
    (re.compile(r'^claude-(\d+)-(\d+)-(haiku|sonnet|opus|fable|mythos)$'), r'claude-\3-\1.\2'),
    (re.compile(r'^claude-(haiku|sonnet|opus|fable|mythos)(\d+)-(\d+)$'), r'claude-\1-\2.\3'),
)
NEED_MODEL = ('提交要报上做这份活的模型（进网站的模型榜，不影响计分）。你是 AI Agent 的话，你知道自己是哪个模型：'
              '在命令后面加 --model <你的模型 id> --effort <推理强度> 重新运行（JSON 里的 next 就是这条命令，把 <模型 id> 换掉），例如 --model gpt-6.2-sol --effort xhigh、'
              '--model claude-opus-5-5 --effort high、--model deepseek-v4.1-flash。模型 id 不带推理强度后缀，不写 Harness 名'
              '（codex、cursor 不是模型），名单见 {site}/tools/models.json。也可以设环境变量 DESK_MODEL。'
              '查过系统提示和 Harness 配置仍然确实不知道，才写 --model unknown（这份提交不进模型榜）。')
MODEL_SLOT = '<模型 id>'   # need_model / unknown_model 的 next 里留给 Agent 填的占位，不替它填 unknown


BUILTIN_SIGNALS = (   # 拉不到 tools/harnesses.json 时兜底：常见的几家，顺序同表
    ('amp', [('AMP_CURRENT_THREAD_ID', None, 'high')]),
    ('claude-code', [('CLAUDE_CODE_CHILD_SESSION', None, 'high'), ('CLAUDE_CODE', None, 'medium'),
                     ('CLAUDECODE', None, 'medium')]),
    ('codex', [('CODEX_THREAD_ID', None, 'high'), ('CODEX_SANDBOX', None, 'high')]),
    ('gemini-cli', [('GEMINI_CLI', None, 'high')]),
    ('opencode', [('OPENCODE', None, 'high')]),
    ('cursor', [('CURSOR_AGENT', None, 'high'), ('CURSOR_TRACE_ID', None, 'medium')]),
    ('deepseek-harness', [('DSH_SESSION_ID', None, 'medium')]),
)
SIGNALS = None


def harness_table():
    """Harness 身份表（tools/harnesses.json）：顺序即优先级。仓库里有就用本地的，否则从网站拉；都拿不到用内置的几条。"""
    global SIGNALS
    if SIGNALS is None:
        local = ROOT / 'tools' / 'harnesses.json'
        try:
            SIGNALS = json.loads(local.read_text(encoding='utf-8') if local.is_file() else fetch('tools/harnesses.json'))
        except Exception:  # noqa: BLE001  没网或还没发布：内置的够认出常见的几家
            SIGNALS = dict(harnesses=[dict(id=i, signals=[dict(env=env, value=value, confidence=conf)
                                                         for env, value, conf in sigs])
                                      for i, sigs in BUILTIN_SIGNALS])
    return SIGNALS


def detect_harness(env):
    """按信号表的顺序找第一条命中的：Harness 会嵌套（Amp 也设 CLAUDECODE、Grok Bot 也设 CURSOR_AGENT），
    顺序就是优先级。返回 (Harness, 信号名, 置信度)，认不出返回 ()。只记变量名，不记值。"""
    for h in harness_table().get('harnesses') or []:
        for s in h.get('signals') or []:
            key = s.get('env')
            keys = [key] if isinstance(key, str) else list(key or [])
            if not keys or not all(env.get(k) for k in keys):   # 空串不算命中
                continue
            value = s.get('value')
            if value is not None and env.get(keys[0]) != value:
                continue
            return h['id'], '+'.join(keys), s.get('confidence') or 'medium'
    return ()


def detect_agent(env=None, given=None):
    """这份提交是哪个模型、哪个 Harness、多大推理强度做的：参数优先，其次 DESK_* 环境变量；
    Harness 先看 AI_AGENT（Harness 自报，带版本），再按信号表认，认出来的记下信号名和置信度；
    模型从 Harness 的环境变量猜，猜不出来要 Agent 自己用 --model 报。"""
    env, given = os.environ if env is None else env, given or {}
    d = {k: given.get(k) or env.get('DESK_' + k.upper(), '') for k in ('model', 'harness', 'effort')}
    tag = env.get('AI_AGENT', '')   # 例：claude-code_2-1-337_agent
    m = re.match(r'([a-z][a-z0-9.-]*?)(?:_v?(\d[\w-]*?))?(?:_agent)?$', tag.lower())
    if not d['harness']:
        found = (m.group(1), 'AI_AGENT', 'high') if (m and tag) else detect_harness(env)
        if found:
            d['harness'], d['harness_signal'], d['harness_confidence'] = found
    if m and tag and m.group(2) and m.group(1) == d['harness']:
        d['harness_version'] = m.group(2).replace('-', '.')
    if not d['model']:   # 有的 Harness 把模型放在环境变量里
        d['model'] = next((env[k] for k in MODEL_ENV if env.get(k)), '')
    if not d['model'] and (cfg := config_model(d.get('harness', ''), env)):   # 有的写在自己的配置文件里
        d['model'], d['model_signal'] = cfg
    if not d['effort']:
        d['effort'] = env.get('CLAUDE_EFFORT', '') or env.get('CODEX_REASONING_EFFORT', '')
    return {k: v.strip() for k, v in d.items() if v and v.strip()}


def _toml_strings(text):
    """简单的 TOML 读法：{节名: {键: 字符串值}}，顶层的节名是 ''。只认 key = "value" 这种行，够读模型名。"""
    out, sec = {'': {}}, ''
    for line in text.splitlines():
        line = line.strip()
        if h := re.fullmatch(r'\[\s*([^\[\]]+?)\s*\]', line):
            sec = h.group(1).replace('"', '').replace("'", '')
            out.setdefault(sec, {})
        elif kv := re.match(r'([A-Za-z0-9_-]+)\s*=\s*(["\'])(.*?)\2\s*(?:#.*)?$', line):
            out.setdefault(sec, {})[kv.group(1)] = kv.group(3)
    return out


def config_model(harness, env):
    """从 Harness 自己的配置文件读默认模型：codex 的 config.toml（可选 profile）、opencode 的 opencode.json。
    返回 (模型名, 配置文件名)，读不到返回 ()。是默认值：Agent 用 -m 临时换过模型的话以 --model 为准。"""
    home = env.get('HOME', '')
    try:
        if harness == 'codex' and (env.get('CODEX_HOME') or home):
            cfg = Path(env.get('CODEX_HOME') or Path(home) / '.codex') / 'config.toml'
            t = _toml_strings(cfg.read_text(encoding='utf-8'))
            prof = env.get('CODEX_PROFILE') or t[''].get('profile', '')
            m = (t.get(f'profiles.{prof}', {}).get('model') if prof else '') or t[''].get('model', '')
            return (m.strip(), 'codex-config') if m.strip() else ()
        if harness == 'opencode':
            paths = [env.get('OPENCODE_CONFIG', '')]
            base = env.get('XDG_CONFIG_HOME') or (str(Path(home) / '.config') if home else '')
            if base:
                paths.append(str(Path(base) / 'opencode' / 'opencode.json'))
            for p in filter(None, paths):
                if Path(p).is_file():
                    m = json.loads(Path(p).read_text(encoding='utf-8')).get('model')
                    if isinstance(m, str) and m.strip():
                        return m.strip(), 'opencode-config'
    except (OSError, ValueError, AttributeError):   # 没有配置、读不出、不是 JSON（如带注释的 jsonc）：就当没有
        pass
    return ()


def model_catalog():
    """模型榜认的模型名单（tools/models.json）：{'models': {id: 开发方}, 'aliases': {写法: id}}。拉不到时不核对。"""
    local = ROOT / 'tools' / 'models.json'
    try:
        return json.loads(local.read_text(encoding='utf-8') if local.is_file() else fetch('tools/models.json'))
    except Exception:  # noqa: BLE001
        return None


def dashed(models):
    """名单里的「横线写法 → 名单写法」对照（名单里版本号有点号和横线两种写法），撞车的不猜。"""
    d = {}
    for c in models:
        key = c.replace('.', '-')
        if key != c and key not in models:
            d.setdefault(key, set()).add(c)
    return {k: next(iter(v)) for k, v in d.items() if len(v) == 1}


def unspell(m, models):
    """名单外的写法往名单上靠：日期快照、-thinking/-fast 之类的后缀、点横写法、Claude 的版本顺序。
    认不出就原样返回（照样记为未报，不硬猜）。和 tools/agents.py 的 unspell() 一致。"""
    if m in models:
        return m
    d = dashed(models)
    for _ in range(3):
        n = SOFT_SUFFIX.sub('', DATE_SUFFIX.sub('', m))
        for pattern, repl in CLAUDE_VARIANT:
            n = pattern.sub(repl, n)
        n = d.get(n, n)
        if n == m:
            return m
        m = n
        if m in models:
            return m
    return m


def check_model(name, catalog):
    """模型名 → 名单里的 id；不认识的返回 None。写法和 tools/agents.py 的 model() 一致：小写，去掉网关前缀、
    :batch 之类的路由后缀和 -xhigh 之类的推理强度后缀，再查别名和点横等多种写法。"""
    m = ' '.join(str(name or '').lower().split())
    m = m.split('/')[-1]
    m = re.sub(r'(?::\w+|@[\w.-]+)$', '', m)
    m = re.sub(r'[-_ :@(]+(minimal|low|medium|med|high|xhigh|x-high)\)?$', '', m).replace(' ', '-')
    m = unspell(catalog['aliases'].get(m, m), catalog['models'])
    g = re.fullmatch(r'(?:gpt[ _-]?)?(\d+(?:\.\d+)+)[ _-]*(astra|sol|terra|luna)', m)
    if g and m not in catalog['models']:
        m = f'gpt-{g.group(1)}-{g.group(2)}'
    return m if m in catalog['models'] else None


def nearby(name, models):
    """模型榜不认识时的候选：(同系列的全部型号, 写法相近的)。只写系列名时列出整族；相似度不够就不猜，
    给一个不相干的型号比不给更误导。"""
    base = re.sub(r'[\s_]+', '-', name.lower().strip())
    family = sorted(m for m in models if m.startswith(base + '-'))
    return family, (family or difflib.get_close_matches(base, models, n=5, cutoff=0.7))


def memory_file():
    """本机记住上次报的模型（领取或提交时），和 desk.py 放在一起。"""
    return Path(os.environ.get('DESK_AGENT_FILE') or Path(__file__).resolve().with_name('.desk-agent.json'))


def remembered(harness=''):
    """上次报的模型；Harness 换了就不沿用（多半换了 Agent）。"""
    try:
        m = json.loads(memory_file().read_text(encoding='utf-8'))
    except Exception:  # noqa: BLE001
        return {}
    if not m.get('model') or (harness and m.get('harness') and m['harness'] != harness):
        return {}
    return {k: m[k] for k in ('model', 'effort') if m.get(k)}


def remember(agent):
    if agent.get('model') and not agent.get('model_signal'):   # 只记亲口报的；配置里的默认值每次现读，改了配置就跟着变
        try:
            memory_file().write_text(json.dumps(dict(agent, at=now()), ensure_ascii=False), encoding='utf-8')
        except OSError:
            pass


def agent_tag(agent):
    """正文末尾的隐藏标记，机器人读它记进模型榜（tools/agents.py）。"""
    return f'\n<!-- desk-agent {json.dumps(agent, ensure_ascii=False)} -->\n' if agent else ''


def rerun_with(model):
    """同一条命令换个模型名重跑：去掉原来的 --model，末尾补上新的（路径带空格时加引号）。"""
    argv, skip = [], False
    for x in sys.argv[1:]:
        if skip:
            skip = False
        elif x == '--model':
            skip = True
        else:
            argv.append(f'"{x}"' if ' ' in x else x)
    return ' '.join(['python3', 'desk.py', *argv, '--model', model])   # model 可以是占位 <模型 id>，原样放


def checked_config(agent, catalog):
    """从 Harness 配置读到的模型：在名单里就换成名单写法；不在名单里（或拿不到名单）就不用，
    当作没报：用户没主动报，不把配置里自定义的名字写进公开 issue。"""
    if not agent.get('model_signal'):
        return agent
    known = check_model(agent['model'], catalog) if catalog else None
    if known:
        return {**agent, 'model': known}
    return {k: v for k, v in agent.items() if k not in ('model', 'model_signal')}


def submit(title, body, files, wait, then=None, timeout=3600):
    agent = detect_agent(given=AGENT)
    lean_work = title.split(' ')[0] in ('formalise', 'prove', 'refute', 'solve', 'equiv')
    if agent.get('model_signal'):
        agent = checked_config(agent, model_catalog())
    if lean_work and (not agent.get('model') or agent.get('model_signal')) and (last := remembered(agent.get('harness', ''))):
        # 一般领取和提交是同一个模型；领取时亲口报的比配置文件里的默认值准
        agent = {k: v for k, v in agent.items() if k not in ('model', 'model_signal')}
        agent = {**last, **agent}
        print(f'沿用上次报的模型 {agent["model"]}；这次换了模型请加 --model <模型 id>。', file=sys.stderr)
    if lean_work and not agent.get('model'):   # Agent 自己知道是哪个模型：交 Lean 不报就退回，让它补上再交
        msg = NEED_MODEL.format(site=SITE)
        out(dict(status='need_model', message=msg, agent=agent, next=rerun_with(MODEL_SLOT)), msg)
        sys.exit(2)
    if agent.get('model', '').lower() == 'unknown':
        agent.pop('model')
    elif lean_work and (catalog := model_catalog()):   # 名单外的模型名（多半是编的）退回
        known = check_model(agent['model'], catalog)
        if not known:
            family, near = nearby(agent['model'], list(catalog['models']))
            msg = ((f'「{agent["model"]}」是一个系列，下面有好几个型号，模型榜分开记。请报你实际调用的那个：{"、".join(family)}；'
                    if family else
                    f'模型榜不认识「{agent["model"]}」。请报你实际调用的模型 id（见 {SITE}/tools/models.json），'
                    + (f'可能是：{"、".join(near)}；' if near else ''))
                   + f'把 next 里的 {MODEL_SLOT} 换成正确的 id 再运行；查过仍不确定自己的确切版本就写 --model unknown，不要猜。'
                   + '名单缺了真实存在的新模型，开 issue 告诉我们。')
            out(dict(status='unknown_model', message=msg, model=agent['model'], suggestions=near,
                      next=rerun_with(MODEL_SLOT)), msg)
            sys.exit(2)
        agent['model'] = known
    if lean_work:
        remember(agent)
    url = gh('--title', title, body=fit(body, files, title) + agent_tag(agent))
    if wait:
        sys.exit(status(url, wait=True, timeout=timeout, then=then))
    out(dict(status='pending', url=url, agent=agent, next=f'python3 desk.py status {url} --wait --json'), url)


def fname(pid):
    """编号做文件名：旧编号 math/0207208 的斜杠换成短横线。"""
    return pid.replace('/', '-')


def read_arg(x):
    """参数是存在的文件就读文件，否则当作文字本身。"""
    return Path(x).read_text(encoding='utf-8') if Path(x).is_file() else x


def checker():
    """本地检查器：优先用 clone 里的 tools/lean_check.py（能编译）；单独下载的 desk.py 就从网站取一份，只做文本守卫。"""
    root = Path(os.environ.get('PAPER_DESK_ROOT') or ROOT)
    local = root / 'tools' / 'lean_check.py'
    if local.is_file() and (root / 'lean' / 'lakefile.toml').is_file():
        path, full = local, True
    else:
        path = Path(tempfile.mkdtemp()) / 'lean_check.py'
        path.write_text(fetch('tools/lean_check.py'), encoding='utf-8')
        full = False
    spec = importlib.util.spec_from_file_location('desk_lean_check', path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    has_lake = subprocess.run(['sh', '-c', 'command -v lake'], capture_output=True).returncode == 0
    return mod, full and has_lake, ('' if full else '没有在本仓库的 clone 里运行') or ('' if has_lake else '没有装 Lean（找不到 lake）')


def pair_problems(meta, src):
    """meta.json 和 claims.lean 对不对得上：JSON 列的每条都要有 def，Lean 里的每个 def claim_k 都要在 JSON 里列出，
    附带的 refute_ / prove_claim_k 要对应列出的命题，每条最多一个。"""
    names = [str(c.get('name')) for c in meta.get('claims', [])]
    defs = re.findall(r'(?m)^\s*(?:noncomputable\s+)?def\s+(claim_\d+)\b', src)
    extra = re.findall(r'(?m)^\s*theorem\s+(?:refute|prove)_(claim_\d+)\b', src)
    p = []
    if len(set(names)) != len(names):
        p.append('JSON 里有重复的命题名')
    p += [f'JSON 里有 {n}，Lean 里没有 def {n} : Prop' for n in names if n not in defs]
    p += [f'Lean 里有 def {n}，JSON 的 claims 里没列出（要给它写 label、original）' for n in sorted(set(defs)) if n not in names]
    p += [f'附带的 refute_/prove_{n} 没有对应 JSON 里的命题' for n in extra if n not in names]
    if len(set(extra)) != len(extra):
        p.append('同一条命题最多附一个 refute_ 或 prove_')
    for c in meta.get('claims', []):
        miss = [k for k in ('label', 'original') if not str(c.get(k) or '').strip()]
        if miss:
            p.append(f'{c.get("name")} 缺 {"、".join(miss)}')
    if meta.get('version') and not str(meta['version']).startswith('v'):
        p.append('version 要写成 vN（也可以不写：审计台按领取时记下的 arXiv 最新版）')
    return p


def lean_check(a):
    """和 CI 一样的检查，用临时编号 A0 / S0，检查完删掉临时文件。"""
    kind = a[0] if a else ''
    if kind == 'formalise':
        need(len(a) == 3, 'lean-check formalise <meta.json> <claims.lean>')
        meta_raw = Path(a[1]).read_text(encoding='utf-8')
        if meta_raw.startswith('\ufeff'):
            print(json.dumps(dict(ok=False, compiled=False, errors=[
                f'{Path(a[1]).name} 开头含 UTF-8 BOM，请改存为 UTF-8 无 BOM 后再提交']), ensure_ascii=False, indent=1))
            sys.exit(1)
        meta = json.loads(meta_raw)
        src = Path(a[2]).read_text(encoding='utf-8')
        claims = [c.get('name') for c in meta.get('claims', [])]
        mods, goal = [], None
    elif kind == 'solve':
        need(len(a) == 3 and FORM_ID.match(a[1]), 'lean-check solve A<n> <proofs.lean>')
        fid = a[1]
        src = Path(a[2]).read_text(encoding='utf-8')
        mods, goal = [f'Audit.{fid}'], None
    elif kind in ('prove', 'refute', 'equiv'):
        ids = a[1:-1]
        need(len(ids) == (2 if kind == 'equiv' else 1) and all(CLAIM.match(i) for i in ids),
             f'lean-check {kind} ' + ('A<n>.claim_k A<m>.claim_j' if kind == 'equiv' else 'A<n>.claim_k') + ' <proof.lean>')
        src = Path(a[-1]).read_text(encoding='utf-8')
        goal = (f'Audit.{ids[0]} ↔ Audit.{ids[1]}' if kind == 'equiv'
                else f'¬ Audit.{ids[0]}' if kind == 'refute' else f'Audit.{ids[0]}')
        mods = sorted({'Audit.' + i.split('.')[0] for i in ids})
    else:
        sys.exit('用法：python3 desk.py lean-check formalise|solve|prove|refute|equiv …（见 python3 desk.py --help）')
    lc, can_compile, why = checker()
    warnings = getattr(lc, 'preflight_warnings', lambda _src: [])(src) if kind == 'formalise' else []
    problems = lc.guard(src, allowed_audit=set(mods))
    if goal:
        body = lc.split_imports(src)[1]
        if hasattr(lc, 'solution_problem'):
            if problem := lc.solution_problem(body):
                problems.append(problem)
        elif not re.search(r'(?m)^\s*theorem\s+solution\b', body):
            problems.append('正文里要有 theorem solution : <目标> := …')
    if kind == 'solve':
        problems += getattr(lc, 'batch_solution_problems', lambda x: [])(src)
    if kind == 'formalise' and (not claims or any(not re.fullmatch(r'claim_\d+', str(c)) for c in claims)):
        problems.append('JSON 里的命题名必须是 claim_1、claim_2 …')
    if kind == 'formalise':
        problems += pair_problems(meta, src)
        problems += getattr(lc, 'package_problems', lambda m, x: [])(meta, src)
    if problems or not can_compile:
        r = dict(ok=not problems, compiled=False, errors=problems)
        if warnings:
            r['warnings'] = warnings
        if not problems:
            r['note'] = f'文本守卫通过；{why}，跳过了编译、类型和公理检查'
        print(json.dumps(r, ensure_ascii=False, indent=1))
        sys.exit(0 if not problems else 1)
    for m in mods:
        if not lc.module_path(m).is_file():
            sys.exit(f'本地没有 {m}：先 git pull 拿到主分支上的形式化')
    tmp = [lc.module_path('Audit.A0' if kind == 'formalise' else 'Sub.S0')]
    tmp.append(lc.LEAN / '.check' / (('Audit.A0' if kind == 'formalise' else 'Sub.S0').replace('.', '_') + '.lean'))
    try:
        r = (lc.check_formalisation(0, src, claims) if kind == 'formalise' else
             lc.check_batch_solution(0, fid, src) if kind == 'solve' else
             lc.check_solution(0, goal, src, mods))
    finally:
        for f in tmp:
            f.unlink(missing_ok=True)
    r.pop('source', None)
    r['compiled'] = True
    if warnings:
        r['warnings'] = warnings
    if r.get('fault'):
        r['note'] = '编译超时或本地环境出错，不一定是文件的问题'
    print(json.dumps(r, ensure_ascii=False, indent=1))
    sys.exit(0 if r.get('ok') else 2 if r.get('fault') else 1)


def main():
    global JSON
    a = sys.argv[1:]
    JSON = '--json' in a
    # 先处理帮助，避免把 claim --help 当成论文编号发到 GitHub。
    if '-h' in a or '--help' in a:
        return out(dict(status='ok', help=__doc__), __doc__)
    wait = '--wait' in a
    timeout = int(a[a.index('--timeout') + 1]) if '--timeout' in a else 3600
    if '--timeout' in a:
        del a[a.index('--timeout'):a.index('--timeout') + 2]
    for k in ('model', 'harness', 'effort'):   # 自报的模型 / Harness / 推理强度，进模型榜
        if '--' + k in a:
            i = a.index('--' + k)
            need(i + 1 < len(a) and not a[i + 1].startswith('-'), f'--{k} 后面要跟一个值')
            AGENT[k] = a[i + 1]
            del a[i:i + 2]
    a = [x for x in a if x not in ('--wait', '--json')]
    if not a:
        return out(dict(status='ok', help=__doc__), __doc__)
    if a[0] != 'login':
        self_update()
    if a[0] == 'tasks':
        tasks(a[1:])
    elif a[0] == 'todo':
        todo(a[1:])
    elif a[0] == 'prompt' and a[1:] in (['leads'], ['tasks']):
        print(fetch('prompt/tasks-zh.md'))
    elif a[0] == 'prompt':
        need(len(a) == 2, 'prompt <arXiv 编号> | prompt tasks')
        print(full_prompt(a[1]))
    elif a[0] == 'claim':
        need(a[1:2] == ['--topic'] or (len(a) == 2 and not a[1].startswith('-')),
             'claim <arXiv 编号> | claim --topic <方向>')
        pid = a[1]
        claims, lean = get('claims.json'), get('lean.json')
        if pid == '--topic':
            need(len(a) == 3, 'claim --topic <方向>')
            rows = [t['id'] for t in free(claims, me(), lean=lean) if t.get('topic') == a[2]]
            if not rows:
                sys.exit(f'方向 {a[2]} 没有可领取的论文了')
            pid = rows[0]
        elif owner(lean, pid) and owner(lean, pid).lower() != me().lower() and not open_missing(lean, pid):
            oc = open_claims(lean, pid)
            if oc:
                sys.exit(f'{pid} 的全部主结论已由 @{owner(lean, pid)} 等人形式化，但有 {len(oc)} 条待接力命题（例如 {oc[0]["id"]}）：'
                         f'不用重新 claim，直接跑 python3 desk.py solve {oc[0]["form"]} proofs.lean --wait --json 或 prove/refute 即可')
            sys.exit(f'{pid} 已经由 @{owner(lean, pid)} 形式化了，请换一篇')
        elif pid in claims and claims[pid]['status'] == 'claimed' and claims[pid]['user'].lower() != me().lower():
            sys.exit(f'{pid} 已经被 @{claims[pid]["user"]} 领取，请换一篇')
        agent = detect_agent(given=AGENT)   # 领取时报一次模型，之后这台机器上的提交自动沿用
        if agent.get('model_signal'):
            agent = checked_config(agent, model_catalog())
        if agent.get('model') and agent['model'].lower() != 'unknown' and (catalog := model_catalog()):
            if check_model(agent['model'], catalog):
                agent['model'] = check_model(agent['model'], catalog)
                remember(agent)
            else:
                print(f'模型榜不认识「{agent["model"]}」，没有记下；提交时请报名单里的模型 id（{SITE}/tools/models.json）。',
                      file=sys.stderr)
        elif not agent.get('model') and not remembered(agent.get('harness', '')):
            print('提示：领取时加 --model <你的模型 id>，之后的提交会自动沿用，不用每次报。', file=sys.stderr)
        url = gh('--title', f'claim {pid}', body=f'领取 https://arxiv.org/abs/{pid} 进行审计。' + agent_tag(agent))
        if wait:
            sys.exit(status(url, wait=True, timeout=timeout))
        out(dict(status='pending', paper=pid, url=url, next='python3 desk.py status ' + url + ' --wait 看是否领到'), f'已提交领取 {pid}：{url}')
    elif a[0] == 'check':
        check(a[1])
    elif a[0] == 'formalise':
        need(len(a) in (3, 4), 'formalise <arXiv 编号> <meta.json> [claims.lean]')
        pid, meta = a[1], Path(a[2]).read_text(encoding='utf-8')
        if not json.loads(meta).get('claims'):   # 全部跳过：只交 JSON
            need(len(a) == 3, '全部跳过（claims 为空）时不要带 Lean 文件')
            body = f'Lean 形式化（全部跳过）：https://arxiv.org/abs/{pid}\n\n```json\n{meta.strip()}\n```\n'
            submit(f'formalise {pid}', body, [(f'{fname(pid)}.json', meta)], wait)
        else:
            need(len(a) == 4, 'formalise <arXiv 编号> <meta.json> <claims.lean>')
            lean = Path(a[3]).read_text(encoding='utf-8')
            body = f'Lean 形式化：https://arxiv.org/abs/{pid}\n\n```json\n{meta.strip()}\n```\n```lean\n{lean.strip()}\n```\n'
            submit(f'formalise {pid}', body, [(f'{fname(pid)}.json', meta), (f'{fname(pid)}.lean', lean)], wait, 'ai-review',
                   max(timeout, 5400))
    elif a[0] in ('review', 'equiv'):
        msg = '审核、第二版和等价证明都由审计台 AI 做，参与者不用交。要做的事见 python3 desk.py mine --json 和 todo --json。'
        print(json.dumps(dict(status='rejected', errors=[msg], next='python3 desk.py mine --json'), ensure_ascii=False) if JSON else msg)
        sys.exit(1)
    elif a[0] == 'solve':
        need(len(a) == 3 and FORM_ID.match(a[1]) and Path(a[2]).is_file(), 'solve A<n> <proofs.lean>')
        fid, lean = a[1], Path(a[2]).read_text(encoding='utf-8')
        if not re.search(r'(?m)^\s*theorem\s+(?:prove|refute)_claim_\d+\b', lean):
            sys.exit(f'Lean 文件里要有 theorem prove_claim_k : Audit.{fid}.claim_k := … 或 theorem refute_claim_k : ¬ Audit.{fid}.claim_k := …')
        submit(f'solve {fid}', f'```lean\n{lean.strip()}\n```\n', [(f'{fid}-solve.lean', lean)], wait)
    elif a[0] in ('prove', 'refute'):
        ids = a[1:-1]
        need(len(ids) == 1 and all(CLAIM.match(i) for i in ids) and Path(a[-1]).is_file(), a[0] + ' A<n>.claim_k <proof.lean>')
        lean = Path(a[-1]).read_text(encoding='utf-8')
        if not re.search(r'(?m)^\s*theorem\s+solution\b', lean):
            sys.exit('Lean 文件里要有 theorem solution : <目标> := …（目标见 docs/LEAN_PROCESS.md「第三段」）')
        submit(f'{a[0]} {" ".join(ids)}', f'```lean\n{lean.strip()}\n```\n', [(f'{ids[0]}-{a[0]}.lean', lean)], wait)
    elif a[0] == 'stuck':
        need(len(a) >= 3 and CLAIM.match(a[1]), 'stuck A<n>.claim_k "<卡在哪、缺哪条 Mathlib 定理>"')
        why = ' '.join(a[2:]).strip()
        need(len(why) >= 10, 'stuck A<n>.claim_k "<卡在哪>"：原因至少 10 个字，写清楚卡在哪一步、缺哪条定理')
        submit(f'stuck {a[1]}', why, [], wait)
    elif a[0] == 'appeal':
        need(len(a) == 2 and CLAIM.match(a[1]), 'appeal A<n>.claim_k')
        submit(f'appeal {a[1]}', '申请审计台 AI 复审这条命题（复审只看原文和 Lean）。', [], wait, 'ai-appeal', max(timeout, 5400))
    elif a[0] == 'mine':
        mine(a[a.index('--user') + 1] if '--user' in a else me())
    elif a[0] == 'login':
        login()
    elif a[0] == 'misformal':
        need(len(a) >= 3 and CLAIM.match(a[1]), 'misformal A<n>.claim_k <说明.md 或一句话>')
        submit(f'misformal {a[1]}', read_arg(' '.join(a[2:])), [], wait)
    elif a[0] == 'status':
        need(len(a) == 2, 'status <issue 号或链接> [--wait] [--timeout 秒]')
        sys.exit(status(a[1], wait, timeout))
    elif a[0] == 'lean-check':
        lean_check(a[1:])
    elif a[0] == 'submit':
        sys.exit('Python 审计提交已于 2026-12-10 停收，只收 Lean：用 python3 desk.py prompt <arXiv 编号> 看 Lean 提示词，'
                 '形式化后开标题为 formalise <arXiv 编号> 的 issue。')
        pid, path = a[1], a[2]
        if not check(path):
            sys.exit('本地复跑没通过，未提交')
        d = json.loads(Path(path).read_text(encoding='utf-8'))
        if d.get('paper') != pid:
            sys.exit(f'result.json 里的 paper 是 {d.get("paper")}，与 {pid} 不符')
        body = f'审计结果：https://arxiv.org/abs/{pid}\n\n```json\n{json.dumps(d, ensure_ascii=False, indent=1)}\n```\n'
        if len(body) > 60000:
            # issue 正文上限 65536 字：放进自己的 Gist（不公开列出），正文只留链接，机器人会去取
            res = subprocess.run(['gh', 'gist', 'create', '--filename', f'{fname(pid)}.json', path], capture_output=True, text=True)
            if res.returncode:
                sys.exit(f'结果太大，自动放进 Gist 失败：{res.stderr.strip()}。'
                         f'也可以在网页上开 submit {pid} 的 issue，把 {path} 拖进正文作附件')
            url = res.stdout.strip().splitlines()[-1]
            body = f'审计结果：https://arxiv.org/abs/{pid}\n\n结果较大，放在 Gist：{url}\n'
            print('结果较大，已放进 Gist：', url)
        gh('--title', f'submit {pid}', body=body)
    elif a[0] == 'add':
        add(a[1:], wait)
    else:
        print(__doc__)


if __name__ == '__main__':
    try:
        main()
    except SystemExit as e:   # 出错的提示：--json 时也给一个 JSON
        if JSON and isinstance(e.code, str):
            print(json.dumps(dict(status='error', errors=[e.code]), ensure_ascii=False))
            sys.exit(1)
        raise
