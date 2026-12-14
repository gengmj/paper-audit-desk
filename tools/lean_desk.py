"""审计台的 Lean 流程（见 docs/LEAN_PROCESS.md）。状态在 data/lean.json，形式化在 lean/Audit/，通过的证明在 lean/Sub/。

issue 标题                                  做什么
  formalise <arXiv 编号>                    交一份形式化：```json 元数据 + ```lean 文件，每条结论一个 def claim_k : Prop
  review A<n>                               审核别人的形式化：逐条按清单判 ok / problem；ok 即冻结（审计台 AI 会先自动审，人工审核可选）
  prove A<n>.claim_k / refute A<n>.claim_k  对冻结的命题交 Lean 证明或证伪（theorem solution），最先通过的算数
  equiv A<n>.claim_k A<m>.claim_j           证明两份独立形式化等价（theorem solution : … ↔ …）
  misformal A<n>.claim_k                    报告命题形式化写错了（审计台 AI 复核，判不一致就作废；维护者也可 /retire）
维护者在全部跳过的 formalise issue 下评论 /unformalisable（确认移出待领池）、/freeze claim_k（推翻 AI 的 problem，冻结这条）；
在上述 issue 下评论：/retire（作废这条命题）、/misprint、/minor 或 /substantive（给证伪定性：笔误 / 轻微 / 实质性；机器人同时查 arXiv 最新版，没有新版本就记为 L2、进展示厅）、
/checked（有新版本时，维护者核对新版没改这条后手工补上）。

  python3 tools/lean_desk.py check <dir>    无权限 job：编译检查（formalise/prove/refute/equiv），结果写 <dir>/verdict.json
  python3 tools/lean_desk.py record <dir>   有写权限的 job：按检查结果更新状态
  python3 tools/lean_desk.py review | misformal | maintain
  python3 tools/lean_desk.py ai_record <dir>  有写权限的 job：记录审计台 AI 的审核或第二版（tools/ai_desk.py 产出 <dir>/ai.json）
"""
import hashlib, json, os, re, sys, urllib.request
from datetime import datetime, timedelta, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import agents  # noqa: E402
import ci  # noqa: E402
import lean_check  # noqa: E402

STATE = 'lean.json'
PACKAGE = True   # 审计包规则：支持先交纯陈述过审冻结，再用 solve A<n> 批量补证明/反例（也可在 formalise 时顺手附带）；逐条审核冻结
AI_USER = 'desk-ai'   # 审计台自己运行的 AI（tools/ai_desk.py）：审核、盲写第二版；不计分
CHECKLIST = {
    'quantifiers': '量词的顺序和范围与原文一致；原文说对所有 n，不能只在几个 n 上检查',
    'bounds': '严格 / 非严格不等号、边界与原文一致',
    'hypotheses': '假设齐全，蕴含方向没有反',
    'conventions': '论文的全局约定、记号、默认条件都带上了',
    'definitions': '定义没有读错（下标、归一化、符号指什么）',
    'satisfiable': '前提能被满足，命题不是空洞成立',
    'junk_values': '没有落进除以 0、自然数减法、sInf ∅ 之类的默认值陷阱',
    'as_printed': '照印刷版写，没有顺手改掉原文的笔误（漏项、重复的下标、写错的常数都要原样保留）',
}
READBACK_MIN = 10   # 判 ok 时 readback 至少这么多字
CLAIM = r'A(\d+(?:s\d+)?)\.(claim_\d+)'   # A<n>s<k> 是审计台 AI 给 A<n>.claim_k 盲写的第二版
TITLES = [
    ('formalise', re.compile(rf'^formalise\s+({ci.ARXIV_ID})(?:v\d+)?\b')),
    ('review', re.compile(r'^review\s+A(\d+)\s*$')),
    ('prove', re.compile(rf'^prove\s+{CLAIM}\s*$')),
    ('refute', re.compile(rf'^refute\s+{CLAIM}\s*$')),
    ('solve', re.compile(r'^solve\s+A(\d+)\s*$')),
    ('equiv', re.compile(rf'^equiv\s+{CLAIM}\s+{CLAIM}\s*$')),
    ('misformal', re.compile(rf'^misformal\s+{CLAIM}\s*$')),
    ('appeal', re.compile(rf'^appeal\s+{CLAIM}\s*$')),
    ('stuck', re.compile(rf'^stuck\s+{CLAIM}\s*$')),
]
STUCK_MIN = 10   # stuck 的原因至少这么多字：要写出卡在哪
OPEN = ('pending', 'disputed', 'frozen', 'proved', 'refuted', 'second')   # 没作废的；second = 审计台 AI 盲写的第二版，只用来证等价


def result_tag(kind, status, **extra):
    return f'\n\n<!-- desk-result {json.dumps(dict(kind=kind, status=status, **extra), ensure_ascii=False)} -->'


def reply(text, status, **extra):
    """机器人回复：正文给人看，末尾一行隐藏的 JSON 给 Agent 看（desk.py status 读它）。
    status：ok 已记录 · fail 没通过检查 · fault 检查出错（不算提交者的错，可重交）· rejected 格式或条件不符，没有记录。"""
    kind, _ = parse_title(ci.issue()['title'])
    data = dict(kind=kind, status=status, **extra)
    ci.say(f'{text}\n\n<!-- desk-result {json.dumps(data, ensure_ascii=False)} -->', quiet=status == 'ok')


def parse_title(title):
    for kind, pattern in TITLES:
        m = pattern.match(title.strip())
        if m:
            return kind, ((ci.norm_id(m.group(1)),) if kind == 'formalise' else m.groups())
    return None, ()


def upgrade_models(s):
    """名单补录后，把历史记录里已经认得的自报模型从「未报」改成正式型号（模型榜跟着补分）。
    只改 model 还是 unknown、model_claimed 现在名单里认得的那几条；幂等。见 issue #2609。"""
    fixed = 0

    def fix(a):
        nonlocal fixed
        if a.get('model', agents.UNKNOWN) != agents.UNKNOWN:
            return a
        m, _ = agents.model(a.get('model_claimed') or '')
        if m not in agents.CATALOG:
            return a
        fixed += 1
        return dict({k: v for k, v in a.items() if k != 'model_claimed'}, model=m)

    def walk(v):
        if isinstance(v, dict):
            for k, x in v.items():
                if k == 'agent' and isinstance(x, dict):
                    v[k] = fix(x)
                else:
                    walk(x)
        elif isinstance(v, list):
            for x in v:
                walk(x)

    walk(s)
    return fixed


def state():
    s = ci.load(STATE, {})
    s.setdefault('forms', {})
    s.setdefault('claims', {})
    upgrade_models(s)   # 名单补齐后，历史自报的模型跟着升级（模型榜补分），保存时一起写回
    return s


def lean_text(body, user, fetch=None):
    """提交里的 Lean 文件：```lean 代码块；放不下时用附件或自己 Gist 里的 .lean 文件。
    GitHub 不收 .lean 附件，要改名成 x.lean.txt 或 x.lean.json；有这样的附件时以附件为准。"""
    fetch = fetch or ci._fetch_text
    a = [u for u in ci.ATTACHMENT.findall(body) if ci.is_lean_attachment(u)]
    if a:
        return fetch(a[0])
    m = re.search(r'```lean4?\s*\n(.*?)\n```', body, re.S)
    if m:
        return m.group(1)
    g = ci.GIST.search(body)
    if g:
        if g.group(1).lower() != (user or '').lower():
            raise ValueError('Gist 要放在你自己的账号下')
        meta = json.loads(fetch(f'https://api.github.com/gists/{g.group(2)}'))
        files = [f for f in meta.get('files', {}).values() if f.get('filename', '').endswith('.lean')]
        if files:
            f = files[0]
            return fetch(f['raw_url']) if f.get('truncated') or not f.get('content') else f['content']
    raise ValueError('提交里没有 ```lean 代码块，也没有 .lean.txt / .lean.json 附件或 Gist')


def form_meta(body, user, pid=None):
    """提交的 meta.json。给了 pid 就由论文池定版本（ci.paper_version：领取时记下的 arXiv 最新版），参与者不用填。"""
    d = json.loads(ci.submission_text(body, user))
    claims, skipped = d.get('claims', []), d.get('skipped', [])
    if not isinstance(claims, list) or not isinstance(skipped, list):
        raise ValueError('JSON 里的 claims 和 skipped 都要是列表')
    if not claims and not skipped:
        raise ValueError('JSON 里要有 claims 列表；一条都写不出时，在 skipped 里逐条写明原因')
    for k in skipped:
        if not isinstance(k, dict) or not k.get('label') or not str(k.get('why', '')).strip():
            raise ValueError('skipped 里每条都要有 label（论文里的编号）和 why（写不出的原因）')
    names = [c.get('name') for c in claims]
    if any(not isinstance(n, str) or not re.fullmatch(r'claim_\d+', n) for n in names) or len(set(names)) != len(names):
        raise ValueError('每条要有不重复的 name：claim_1、claim_2 …')
    for c in claims:
        if not c.get('label') or not c.get('original'):
            raise ValueError(f'{c.get("name")} 缺少 label（论文里的编号）或 original（原文）')
    if pid:
        d['version'] = ci.paper_version(pid, user, d.get('version'))
        if not re.fullmatch(r'v\d+', str(d.get('version') or '')):
            raise ValueError('查不到这篇论文在 arXiv 上的版本（网络问题）。过一会儿重交，或在 JSON 里写 "version": "vN"（arXiv 最新版）')
    d['claims'], d['skipped'] = claims, skipped
    return d


def submission_src(kind, it):
    """提交的 Lean 文件。全部跳过的形式化（claims 为空）不用交 Lean 文件，返回空串。"""
    if kind == 'formalise' and not form_meta(it['body'], it['user'])['claims']:
        return ''
    return lean_text(it['body'], it['user'])


def digest(body, src):
    """检查时和记录时各算一次：issue 正文或 Gist 在两步之间被改过，就不记录。"""
    return hashlib.sha256((body + '\0' + src).encode('utf-8')).hexdigest()


def goal_of(kind, groups):
    if kind == 'equiv':
        a, b = f'A{groups[0]}.{groups[1]}', f'A{groups[2]}.{groups[3]}'
        return f'Audit.{a} ↔ Audit.{b}', [a, b]
    c = f'A{groups[0]}.{groups[1]}'
    return (f'¬ Audit.{c}' if kind == 'refute' else f'Audit.{c}'), [c]


def precheck(kind, groups, user, s, src=None):
    """按当前状态判断这份提交能不能收（检查前、记录前各做一次：两次之间别人可能先交了）。返回问题或 None。"""
    if kind == 'formalise':
        pid = groups[0]
        owner = ci.paper_owner(s, pid)
        if owner and owner.lower() != user.lower() and not ci.open_missing(s, pid):
            oc = ci.open_claims(s, pid)
            if oc:
                return (f'{pid} 的全部主结论已由 @{owner} 等人形式化，但还有 {len(oc)} 条待接力的 open 命题'
                        f'（例如 {oc[0]["id"]}）：不用重新 formalise，直接交 solve {oc[0]["form"]} 或 prove/refute 即可')
            return f'{pid} 的全部主结论已经由 @{owner} 等人形式化了（有未覆盖结论时才会开放补交形式化）'
        leases = ci.load('claims.json', {})
        lease = leases.get(pid) or {}
        if not owner and lease.get('status') == 'claimed' and lease.get('user', '').lower() != user.lower():
            return f'{pid} 已经被 @{lease["user"]} 领取了，请换一篇'
        if not (owner and owner.lower() == user.lower()):   # 新论文过质量闸门；改自己的论文不受限
            return ci.quality_gate(s, user, pid, leases)
        return None
    if kind == 'solve':
        fid = f'A{groups[0]}'
        if fid not in s['forms']:
            return f'没有 {fid} 这份形式化'
        if src is not None:
            probs = lean_check.batch_solution_problems(src)
            if probs:
                return '；'.join(probs)
            for _, cname in lean_check.attached(src):
                cid = f'{fid}.{cname}'
                c = s['claims'].get(cid)
                if not c:
                    return f'没有 {cid} 这条命题'
                if c['status'] in ('proved', 'refuted'):
                    return f'{cid} 已经被{"证明" if c["status"] == "proved" else "证伪"}了（issue #{c["result"]["issue"]}），请从 proofs.lean 里删掉这一条'
                if c['status'] != 'frozen':
                    return f'{cid} 现在是 {c["status"]}，只有已冻结（frozen）的命题才能提交证明或反例'
        return None
    goal, ids = goal_of(kind, groups)
    for i in ids:
        if i not in s['claims']:
            return f'没有 {i} 这条命题'
    c = s['claims'][ids[0]]
    if kind in ('prove', 'refute'):
        if c['status'] in ('proved', 'refuted'):
            return f'{ids[0]} 已经被{"证明" if c["status"] == "proved" else "证伪"}了（issue #{c["result"]["issue"]}）'
        if c['status'] != 'frozen':
            return f'{ids[0]} 还没冻结（现在是 {c["status"]}），先要有人审核通过'
    if kind == 'equiv':
        return '等价证明由审计台 AI 做（证伪后它会盲写第二版并证明等价，证不出会换模型重试），参与者不用交 equiv'
        d = s['claims'][ids[1]]
        if c['form'] == d['form']:
            return '两条命题来自同一份形式化，不算独立'
        if c['paper'] != d['paper']:
            return '两条命题不是同一篇论文的'
        if c['status'] == 'retired' or d['status'] == 'retired':
            return '其中一条已经作废'
        if any(e['other'] == ids[1] for e in c.get('equiv', [])):
            return '这两条的等价已经证过了'
    return None


# ---- 无权限 job：编译检查 ----
def check(out):
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    it = ci.issue()
    kind, groups = parse_title(it['title'])
    res = dict(kind=kind, ok=False, fault=False, errors=[])
    src = None
    try:
        src = submission_src(kind, it)
        s = state()
        problem = precheck(kind, groups, it['user'], s, src=src)
        if problem:
            res.update(errors=[problem], rejected=True)   # 条件不符（没冻结、已被证明等），不是 Lean 没通过
        elif kind == 'formalise':
            meta = form_meta(it['body'], it['user'], groups[0])
            package = lean_check.package_problems(meta, src) if PACKAGE and meta['claims'] else []
            if not meta['claims']:
                res.update(ok=True)   # 全部跳过：没有命题要编译
            elif package:
                res.update(errors=package, rejected=True)   # 审计包不完整：先在本地 desk.py lean-check 查好
            else:
                res.update(lean_check.check_formalisation(it['number'], src, [c['name'] for c in meta['claims']]))
        elif kind == 'solve':
            res.update(lean_check.check_batch_solution(it['number'], f'A{groups[0]}', src))
        elif kind in ('prove', 'refute', 'equiv'):
            goal, ids = goal_of(kind, groups)
            mods = sorted({f'Audit.{i.split(".")[0]}' for i in ids})
            res.update(lean_check.check_solution(it['number'], goal, src, mods), goal=goal)
        else:
            res['errors'] = ['这类 issue 不需要编译检查']
    except Exception as e:  # noqa: BLE001  提交格式问题都回复给提交者
        res['errors'] = [str(e)[:500]]
    res.pop('source', None)  # 正文由记录 job 自己从 issue 重新取，不信任这里的产物
    if src is not None:
        res['sha256'] = digest(it['body'], src)
    (out / 'verdict.json').write_text(json.dumps(res, ensure_ascii=False), encoding='utf-8')


# ---- 有写权限的 job ----
def record(out):
    it = ci.issue()
    kind, groups = parse_title(it['title'])
    f = Path(out) / 'verdict.json'
    v = json.loads(f.read_text(encoding='utf-8')) if f.exists() else dict(ok=False, fault=True, errors=['检查的 job 没有完成'])
    s = state()
    if not v.get('ok'):
        why = '\n'.join(f'- {e}' for e in v.get('errors') or ['未知错误'])
        if v.get('fault'):
            reply(f'检查出错（超时或机器问题），不算你的问题，也不扣分。可以过一会儿重新开同样的 issue。\n\n{why}',
                  'fault', errors=v.get('errors') or [])
        else:
            reply(f'没有通过 Lean 检查：\n\n{why}\n\n改好后重新开一个 issue。', 'rejected' if v.get('rejected') else 'fail',
                  errors=v.get('errors') or [])
        return
    src = submission_src(kind, it)
    problem = precheck(kind, groups, it['user'], s, src=src)
    if problem:
        reply(f'Lean 检查通过，但没有记录：{problem}', 'rejected', errors=[problem])
        return
    if digest(it['body'], src) != v.get('sha256'):
        reply('issue 正文或 Gist 在检查之后被改过，没有记录。请重新开一个 issue。', 'rejected', errors=['正文在检查之后被改过'])
        return
    imports, body = lean_check.split_imports(src)
    n = it['number']
    agent = agents.agent_of(it['body'])   # 自报的模型 / Harness / 推理强度，给模型榜用（data/agents.json）
    if kind == 'formalise' and not form_meta(it['body'], it['user'])['claims']:
        record_all_skipped(it, groups[0], form_meta(it['body'], it['user'], groups[0]), s)
    elif kind == 'formalise':
        meta = form_meta(it['body'], it['user'], groups[0])
        fid = f'A{n}'
        lean_check.module_path(f'Audit.{fid}').parent.mkdir(parents=True, exist_ok=True)
        lean_check.module_path(f'Audit.{fid}').write_text(lean_check.wrap(f'Audit.{fid}', imports, body), encoding='utf-8')
        s['forms'][fid] = dict(id=fid, paper=groups[0], user=it['user'], issue=n, at=ci.now(), version=meta['version'],
                               skipped=meta.get('skipped', []), agent=agent, **({'package': True} if PACKAGE else {}))   # 审计包：全覆盖才冻结
        clear_skip_flag(groups[0])
        extra = dict((c, k) for k, c in lean_check.attached(src))
        for c in meta['claims']:
            s['claims'][f'{fid}.{c["name"]}'] = dict(
                id=f'{fid}.{c["name"]}', form=fid, paper=groups[0], user=it['user'], label=c['label'],
                original=str(c['original'])[:4000], plain=str(c.get('plain', ''))[:2000], status='pending',
                reviews=[], equiv=[], reports=[], result=None)
            if c['name'] not in extra and str(c.get('open') or '').strip():
                s['claims'][f'{fid}.{c["name"]}']['open'] = str(c['open'])[:2000]   # 提交者证不出也找不到反例：卡在哪
            if c['name'] in extra:
                k = extra[c['name']]
                s['claims'][f'{fid}.{c["name"]}']['attached'] = dict(
                    kind=k, user=it['user'], issue=n, at=ci.now(), module=f'Audit.{fid}', name=f'{k}_{c["name"]}',
                    agent=agent)
        names = '、'.join(f'`{fid}.{c["name"]}`（{c["label"]}）' + ('，附证伪' if extra.get(c['name']) == 'refute' else
                                                                   '，附证明' if extra.get(c['name']) == 'prove' else '')
                         for c in meta['claims'])
        reply(f'形式化通过 Lean 检查，编号 **{fid}**，共 {len(meta["claims"])} 条：{names}。\n\n'
               f'下一步全部自动：审计台 AI 审核（只看原文和 Lean）；通过的命题冻结，附带的证伪、证明同时生效；'
               f'还没附证明/反例的冻结命题，审核通过后可以用 `python3 desk.py solve {fid} proofs.lean --wait --json` 一次批量提交。'
               f'被证伪的命题由 AI 盲写第二版并证明等价，再自动定性、核对版本、重算反例，通过后公示（进问题页）。结果回复在这里。',
              'ok', id=fid, claims=[f'{fid}.{c["name"]}' for c in meta['claims']])
    elif kind == 'solve':
        fid = f'A{groups[0]}'
        extra = lean_check.attached(src)
        lean_check.module_path(f'Sub.S{n}').parent.mkdir(parents=True, exist_ok=True)
        lean_check.module_path(f'Sub.S{n}').write_text(
            lean_check.wrap(f'Sub.S{n}', list(dict.fromkeys(imports + [f'Audit.{fid}'])), body), encoding='utf-8')
        proved_ids, refuted_ids, items = [], [], []
        for k, cname in extra:
            cid = f'{fid}.{cname}'
            c = s['claims'][cid]
            c['status'] = 'proved' if k == 'prove' else 'refuted'
            c['result'] = dict(kind=k, user=it['user'], issue=n, at=ci.now(), module=f'Sub.S{n}', name=f'{k}_{cname}', agent=agent)
            if k == 'refute':
                c['severity'] = '实质性'
                refuted_ids.append(cid)
            else:
                proved_ids.append(cid)
            items.append(f'`{cid}`（{c["label"]}，{"证伪" if k == "refute" else "证明"}）')
        all_ids = [f'{fid}.{cname}' for _, cname in extra]
        reply(f'批量证明/证伪通过（**{fid}**，共 {len(extra)} 条，只用标准公理）：' + '、'.join(items) + '。\n\n'
               + ('证伪与证明的命题将由审计台 AI 自动盲写第二版、证明等价，证伪通过自动关卡后当场公示（进问题页）。'
                  if refuted_ids or proved_ids else ''),
              'ok', form=fid, claims=all_ids, proved=proved_ids, refuted=refuted_ids, module=f'Sub.S{n}',
              next='python3 desk.py mine --json')
    else:
        goal, ids = goal_of(kind, groups)
        lean_check.module_path(f'Sub.S{n}').parent.mkdir(parents=True, exist_ok=True)
        mods = sorted({f'Audit.{i.split(".")[0]}' for i in ids})
        lean_check.module_path(f'Sub.S{n}').write_text(
            lean_check.wrap(f'Sub.S{n}', list(dict.fromkeys(imports + mods)), body), encoding='utf-8')
        c = s['claims'][ids[0]]
        if kind in ('prove', 'refute'):
            c['status'] = 'proved' if kind == 'prove' else 'refuted'
            c['result'] = dict(kind=kind, user=it['user'], issue=n, at=ci.now(), module=f'Sub.S{n}', agent=agent)
            if kind == 'refute':
                c['severity'] = '实质性'
                reply(f'Lean 证伪通过：`{ids[0]}`（{c["label"]}）不成立，内核核对了 `solution : {goal}`，只用标准公理。\n\n'
                       + ('这条已经有独立的第二版并证明等价，是 **Lean 确认**。接着自动定性、核对版本、重算反例，通过后公示（进问题页）。'
                          if confirmed(c, s) else
                          '要记为 **Lean 确认**，还要一份独立的第二版并证明两版等价：审计台 AI 会不看这份 Lean、只按原文盲写第二版，'
                          '并自己尝试证明等价，结果回复在这里。之后自动定性、核对版本、重算反例，通过后公示（进问题页）。')
                       + '\n\n这只说明论文里这条结论按冻结的形式化是错的；是否属于笔误、作者本意如何，还要人工核实。',
                      'ok', claims=ids, module=f'Sub.S{n}')
            else:
                reply(f'Lean 证明通过：`{ids[0]}`（{c["label"]}）成立。', 'ok', claims=ids, module=f'Sub.S{n}')
        else:
            d = s['claims'][ids[1]]
            now = ci.now()
            c['equiv'].append(dict(other=ids[1], user=it['user'], issue=n, at=now))
            d['equiv'].append(dict(other=ids[0], user=it['user'], issue=n, at=now))
            reply(f'等价证明通过：`{ids[0]}` ↔ `{ids[1]}`。' + ('两份形式化出自不同的人，算独立的双人形式化。'
                                                             if c['user'] != d['user'] else '但两份形式化是同一个人写的，不算独立。'),
                  'ok', claims=ids, module=f'Sub.S{n}', independent=c['user'] != d['user'])
    ci.save(STATE, s)
    if kind == 'formalise':   # 交了就释放领取，不用等 24 小时过期
        leases = ci.load('claims.json', {})
        if ci.release_formalised(leases, s):
            ci.save('claims.json', leases)
    sync(s)


def record_all_skipped(it, paper, meta, s):
    """一条结论都写不出（例如 Mathlib 缺关键定义）：记下每条的原因。这不是审计结论，也不计分。
    和审计标准一样要两个人：第一人全部跳过，论文在待领池里标上 skip_reports、排到最后、默认不列出；
    另一人独立也全部跳过，或维护者在 issue 下评论 /unformalisable，才移出待领池。
    之后有人写出命题，标记就清掉；已移出的论文可以用 add 推荐回来。"""
    n = it['number']
    fid = f'A{n}'
    s['forms'][fid] = dict(id=fid, paper=paper, user=it['user'], issue=n, at=ci.now(), version=meta['version'],
                           skipped=meta['skipped'], all_skipped=True)
    tasks = ci.load('tasks.json', [])
    t = next((x for x in tasks if x['id'] == paper), None)
    why = '\n'.join(f'- {k["label"]}：{str(k["why"]).strip()[:300]}' for k in meta['skipped'])
    head = f'已记录 **{fid}**：{paper} 的 {len(meta["skipped"])} 条结论都写不成忠实的 Lean 命题，原因如下。\n\n{why}\n\n'
    tail = ('这只是“暂时没法形式化”的记录，不是审计结论，也不计分。觉得理由不成立，可以交一份写出命题的 `formalise`。')
    if t is None:
        return reply(head + '这篇本来就不在待领池里。' + tail, 'ok', id=fid, claims=[], all_skipped=True, pool='absent')
    reports = t.setdefault('skip_reports', [])
    if not any(r['user'].lower() == it['user'].lower() for r in reports):
        reports.append(dict(user=it['user'], issue=n, form=fid))
    if len({r['user'].lower() for r in reports}) >= 2:
        drop_task(paper, tasks)
        return reply(head + '已有两个人各自独立判断这篇暂时没法形式化，已移出待领池。' + tail + f'也可以开 `add {paper}` 把它推荐回来。',
                     'ok', id=fid, claims=[], all_skipped=True, pool='removed')
    ci.save('tasks.json', tasks)
    reply(head + '这篇在待领池里已标上“有人认为暂时没法形式化”，排到最后，默认不再列出。'
          '还要另一位参与者独立判断也全部跳过，或维护者在这里评论 `/unformalisable`，才会移出待领池。' + tail,
          'ok', id=fid, claims=[], all_skipped=True, pool='flagged')


def drop_task(paper, tasks=None):
    """把论文移出待领池并重算计数。返回是否真的移出了。"""
    tasks = ci.load('tasks.json', []) if tasks is None else tasks
    left = [x for x in tasks if x['id'] != paper]
    if len(left) == len(tasks):
        return False
    ci.save('tasks.json', left)
    ci.sync_counts(left)
    return True


def clear_skip_flag(paper):
    """有人写出了命题：撤掉待领池里“暂时没法形式化”的标记。"""
    tasks = ci.load('tasks.json', [])
    for x in tasks:
        if x['id'] == paper and x.pop('skip_reports', None) is not None:
            ci.save('tasks.json', tasks)


def review():
    """人工审核已取消：审核全部由审计台 AI 做（review_claims 由 apply_ai 调用）。"""
    reply('审核由审计台 AI 做，参与者不用审核。觉得 AI 判错了，形式化者可以 `appeal A<n>.claim_k` 申请复审一次；'
          '觉得某条冻结的命题写错了，可以开 `misformal A<n>.claim_k`。', 'rejected', errors=['审核由审计台 AI 做'],
          next='不用审核：领一篇论文形式化，或处理 python3 desk.py mine --json 里的待办')


def review_claims(s, fid, verdicts, user, issue):
    """把一份审核（人工的 review issue，或审计台 AI）记到各条命题上。返回 (每条的说明, 记了几条, {命题: 新状态})。"""
    lines, touched, result = [], 0, {}
    for name, r in verdicts.items():
        cid = f'{fid}.{name}'
        c = s['claims'].get(cid)
        if not c or not isinstance(r, dict):
            lines.append(f'- `{name}`：没有这条，跳过')
            continue
        if any(x['user'].lower() == user.lower() for x in c['reviews']):
            lines.append(f'- `{name}`：已经审过，跳过')
            continue
        missing = [k for k in CHECKLIST if (r.get('checklist') or {}).get(k) is not True]
        verdict = r.get('verdict')
        if verdict == 'ok' and missing:
            lines.append(f'- `{name}`：判 ok 但清单没有全部勾上（{", ".join(missing)}），不算数')
            continue
        if verdict not in ('ok', 'problem'):
            lines.append(f'- `{name}`：verdict 只能是 ok 或 problem')
            continue
        readback = r.get('readback') if isinstance(r.get('readback'), str) else ''
        if verdict == 'ok' and len(readback.strip()) < READBACK_MIN:
            lines.append(f'- `{name}`：判 ok 要在 readback 里写你自己从 Lean 读回的白话（至少 {READBACK_MIN} 字），不算数')
            continue
        if verdict == 'ok' and squash(readback) == squash(c.get('plain')):
            lines.append(f'- `{name}`：readback 照抄了形式化者的 plain，要自己从 Lean 读回，不算数')
            continue
        if verdict == 'problem' and not r.get('note'):
            lines.append(f'- `{name}`：判 problem 要在 note 里写清楚哪里不对')
            continue
        c['reviews'].append(dict(user=user, issue=issue, verdict=verdict, note=str(r.get('note', ''))[:1000],
                                 readback=readback[:1000], at=ci.now()))
        touched += 1
        if c['status'] in ('pending', 'disputed'):
            if verdict == 'ok' and c['status'] == 'pending':
                freeze(c)
            else:
                c['status'] = 'disputed'
        lines.append(f'- `{name}`：审核 {verdict}，现在 {c["status"]}（{ci.STATUS_ZH.get(c["status"], c["status"])}）' +
                     (f'。{str(r.get("note", ""))[:300]}' if verdict == 'problem' else ''))
        result[cid] = c['status']
    return lines, touched, result


def freeze(c):
    """冻结一条命题：记下时间，一次提交里附带的证伪或证明同时生效。"""
    c['status'] = 'frozen'
    c['frozen_at'] = ci.now()
    apply_attached(c)


def needs_human_second(s, pid):
    """这篇论文有没有被证伪、审计台 AI 试了 3 轮也写不出第二版的命题：这时别人可以独立再形式化一份。"""
    return any(c['paper'] == pid and c['status'] == 'refuted' and not confirmed(c, s)
               and (c.get('ai_second') or {}).get('tries', 0) >= 3 and second_id(c['id']) not in s['forms']
               for c in s['claims'].values())


def needs_second(c, s):
    """要审计台 AI 盲写第二版、证明等价的命题：证伪的都要；证明成立的，审计包里的也要
    （防止把命题写弱了好证：证明只过一次审核就拿分太松）。审计包之前交的证明照旧，不追溯。"""
    if c['status'] == 'refuted':
        return True
    return c['status'] == 'proved' and bool((s['forms'].get(c['form']) or {}).get('package'))


def proof_counts(c, s):
    """证明成立计分：审计包里的要等第二版等价，之前的照旧。"""
    return c['status'] == 'proved' and (not needs_second(c, s) or ci.equivalent(c, s['claims']))


def apply_attached(c):
    """命题刚冻结：一次提交里附带的证伪或证明同时生效（内核在形式化检查时已经核对过类型和公理）。"""
    a = c.get('attached')
    if c['status'] == 'frozen' and a and not c.get('result'):
        c['status'] = 'proved' if a['kind'] == 'prove' else 'refuted'
        c['result'] = dict(kind=a['kind'], user=a['user'], issue=a['issue'], at=ci.now(), module=a['module'], name=a['name'])
        if a.get('agent'):
            c['result']['agent'] = a['agent']
        if a['kind'] == 'refute':
            c['severity'] = '实质性'


def ai_hunt_id(cid):
    """审计台 AI 给 A<n>.claim_k 找的反例存在 Sub.S<n>h<k>（和 ai_desk.hunt_id 一致）。"""
    form, name = cid.split('.')
    return f'{form[1:]}h{name.split("_")[1]}'


def second_id(cid):
    """A<n>.claim_k 的 AI 第二版的形式化编号：A<n>s<k>。"""
    fid, name = cid.split('.')
    return f'{fid}s{name.split("_")[1]}'


def progress(issue, cid, text):
    """不需要提交者做什么的进度（第二版、等价）：不发评论（每条一封邮件），由 tools/issue_notes.py 写进 issue 正文里
    一块按命题编号覆盖的进度区，改正文不发通知。返回 (issue 号, 回复, 命题编号)。"""
    return issue, text, cid


def add_ai_equiv(s, c, sid, e, write, last):
    """审计台 AI 证出了原形式化和第二版等价：写进 Sub、记 equiv；试满了还没证出写进进度。last：这是最后一次重试。
    中间某一轮没证出不报：之后几轮还会再试，报了只会多一条马上过时的消息。"""
    notes, f, b = [], s['forms'][c['form']], f'{sid}.claim_1'
    if e.get('ok') and not lean_check.guard(e['source'], allowed_audit={f'Audit.{c["form"]}', f'Audit.{sid}'}):
        if write:
            imports, body = lean_check.split_imports(e['source'])
            mods = [f'Audit.{c["form"]}', f'Audit.{sid}']
            path = lean_check.module_path(f'Sub.S{sid[1:]}')
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(lean_check.wrap(f'Sub.S{sid[1:]}', list(dict.fromkeys(imports + mods)), body), encoding='utf-8')
        now = ci.now()
        c['equiv'].append(dict(other=b, user=AI_USER, issue=f['issue'], module=f'Sub.S{sid[1:]}', at=now))
        s['claims'][b]['equiv'].append(dict(other=c['id'], user=AI_USER, issue=f['issue'], module=f'Sub.S{sid[1:]}', at=now))
        notes.append(progress(c['result']['issue'], c['id'], f'审计台 AI 没看 `{c["id"]}` 的 Lean，按原文盲写了第二版 `{b}`，并证明了两版等价'
                              f'（内核核对）。' + ('这条的证明现在生效（算进「审完一篇」，是主定理的另加分）。' if c['status'] == 'proved'
                                                 else '这条现在是 Lean 确认，接着自动定性、核对版本、重算反例。')))
    elif last:
        notes.append(progress(c['result']['issue'], c['id'], f'审计台 AI 换了模型、每次从头开始又试了几轮，还是没证出 `{c["id"]}` 和第二版 `{b}` 等价。'
                              + ('这条的证明不计分：多半是命题比原文弱（少了条件、换成了特例），或者某一版读错了原文。'
                                 if c['status'] == 'proved' else
                                 f'这条停在「未确认」，不进问题页，也不计分。多半是某一版读错了原文；觉得是原来的形式化写错了，可以开 `misformal {c["id"]}`。')))
    return notes


def apply_differ(s, c, v, n, write):
    """等价试满后两家模型对照原文的判断（ai_desk.differ）。两次都说第二版读错了：删掉第二版重写一次（只重写一次）；
    两次都说原来的形式化读错了：记下来、通知提交者，这条不会被确认；其他（意见不一、说其实等价）留给人看。"""
    notes, sid = [], second_id(c['id'])
    info = c.setdefault('ai_differ', dict(tries=0))
    info['tries'] += n
    if v.get('error'):
        info['error'] = str(v['error'])[:300]
        return notes
    if c.get('equiv') or c.get('differ') or sid not in s['forms']:
        return notes
    vs = v.get('verdicts') or []
    agree = len(vs) >= 2 and not any(x.get('equivalent') for x in vs)
    says = {x.get('matches') for x in vs}
    gist = '；'.join(dict.fromkeys(str(x.get('difference') or x.get('why') or '')[:300] for x in vs if x.get('difference') or x.get('why')))
    b, issue = f'{sid}.claim_1', (c.get('result') or {}).get('issue') or s['forms'][c['form']].get('issue')
    if agree and says == {'first'} and not c.get('second_redone'):
        if write:
            path = lean_check.module_path(f'Audit.{sid}')
            if path.exists():
                path.unlink()
        s['forms'].pop(sid, None)
        s['claims'].pop(b, None)
        for k in ('ai_equiv', 'ai_differ'):
            c.pop(k, None)
        c['ai_second'] = dict(tries=0)
        c['second_redone'] = ci.now()
        notes.append(progress(issue, c['id'], f'审计台 AI 写的第二版 `{b}` 和 `{c["id"]}` 一直证不出等价。两家模型分别对照原文，都认为是第二版读错了原文'
                                             f'（{gist[:400]}）。已删掉第二版，之后的巡检会重新盲写一次。'))
        return notes
    outcome = 'original' if agree and says == {'second'} else 'unclear'
    c['differ'] = dict(outcome=outcome, verdicts=vs, at=ci.now())
    if outcome == 'original':
        f = s['forms'][c['form']]
        notes.append((issue, f'@{f["user"]} `{c["id"]}` 和审计台 AI 盲写的第二版 `{b}` 证不出等价。两家模型分别对照原文，'
                             f'都认为是原来的形式化和原文不符：{gist[:600]}\n\n这条的' +
                      ('证伪不会被确认，不进问题页，也不计分。' if c['status'] == 'refuted' else '证明不计分。') +
                      '觉得模型判错了，可以开 `misformal` 说明；同意的话照原文改好后重新 `formalise` 这篇论文。' +
                      result_tag('ai-differ', 'original', claims={c['id']: c['status']}, why={c['id']: gist[:500]},
                                 next='照 why 改好后重新 formalise')))
    else:
        notes.append(progress(issue, c['id'], f'`{c["id"]}` 和审计台 AI 盲写的第二版 `{b}` 证不出等价，两家模型对照原文也没有一致地指出是哪一版读错了'
                                             + (f'（{gist[:400]}）' if gist else '') + '。这条停在「未确认」，等人来看。'))
    return notes


def incomplete(s, f, v):
    """审计包漏了结论：一条都不冻结，全部记为 disputed，提交者补齐后重交。AI 对各条的意见一并告诉他，重交时一起改。"""
    frac, missing = ci.coverage(f)
    why, lines = {}, []
    for c in [c for c in s['claims'].values() if c['form'] == f['id']]:
        r = (v.get('reviews') or {}).get(c['id'].split('.')[1]) or {}
        note = f'覆盖不全，整份退回（漏了 {"、".join(missing[:10])}）'
        if r.get('verdict') == 'problem' and r.get('note'):
            note += f'；这条本身也有问题：{str(r["note"])[:300]}'
        c['reviews'].append(dict(user=AI_USER, issue=f['issue'], verdict='problem', note=note[:1000], readback='', at=ci.now()))
        if c['status'] == 'pending':
            c['status'] = 'disputed'
        why[c['id']] = note[:500]
        lines.append(f'- `{c["id"].split(".")[1]}`：' + (f'问题：{str(r["note"])[:300]}' if r.get('verdict') == 'problem' and r.get('note')
                                                        else '翻译本身看过没问题' if r.get('verdict') == 'ok' else '没审'))
    return [(f['issue'], f'@{f["user"]} 审计台 AI 清点了论文的全部结论：共 {len(f["coverage"]["results"])} 条，这份覆盖 {frac:.0%}。'
                         f'没有写、也没在 skipped 里写明原因的：{"、".join(missing[:30])}。\n\n'
                         f'审计包要求覆盖全部结论，所以这份**一条都没有冻结**。补齐后重新 `formalise`（写不出的放进 skipped，'
                         f'点名缺哪个定义）；下面是 AI 对已写各条的意见，重交时一起改：\n' + '\n'.join(lines) +
                         result_tag('ai-review', 'fail', incomplete=True, claims={c: 'disputed' for c in why}, why=why,
                                    coverage=round(frac, 3), missing=missing,
                                    next='补齐漏掉的结论（或在 skipped 写明原因）后重新 formalise'))]


# 401/403 是密钥失效或无权限，不归临时故障（会在 ai_usage 里单独记出来，免得静默卡死）；
# 402（余额耗尽）、429（限流）、5xx、网络/超时、本轮时长上限以及「缺少第二家独立模型渠道」才算临时故障，不扣重试次数。
TRANSIENT = re.compile(r'HTTP (402|408|429|5\d\d)|HTTP Error (402|408|429|5\d\d)|'
                       r'urlopen error|timed out|[Tt]imeout|Remote end closed|'
                       r'Connection (reset|refused|aborted)|IncompleteRead|空回复|'
                       r'已到本轮时长上限|下轮再证等价|'
                       r'缺少第二家独立模型渠道|没有可用的模型渠道')


def transient(err):
    """网络、超时、限流、本轮预算上限、对方服务器出错：不是这件活本身做不出，不占重试次数（下一轮照常再试）。"""
    return bool(err) and bool(TRANSIENT.search(str(err)))


def transient_errors(errs):
    """检查错误列表是否全为临时/预算/网络/限流故障（非空且每条都命中 TRANSIENT）。"""
    xs = [str(e) for e in (errs or []) if str(e).strip()]
    return bool(xs) and all(transient(x) for x in xs)


def apply_ai(s, v, write=False):
    """把审计台 AI 的一条结果（tools/ai_desk.py）记到状态 s 上，返回 [(issue 号, 回复)]。
    巡检时在内存里先用（write=False），好在同一轮接着做下一步；记录 job 在最新的状态上再用一次（write=True，写 Lean 文件）。
    审核按人工审核同样的规则校验；第二版、等价证明再过一次文本守卫。"""
    kind, notes = v.get('kind'), []
    n = 0 if transient(v.get('error')) else 1   # 这次算不算一次重试
    if kind == 'screen':
        return apply_screen(v, n) if write else notes
    if kind == 'review':
        f = s['forms'].get(v.get('form'))
        if not f:
            return notes
        f.setdefault('ai_review', dict(tries=0))['tries'] += n
        if v.get('error'):
            f['ai_review']['error'] = v['error']
            return notes
        f['ai_review'].pop('error', None)
        if v.get('coverage') and not f.get('coverage'):
            f['coverage'] = dict(v['coverage'], at=ci.now())
        lines, touched, result = review_claims(s, f['id'], v.get('reviews') or {}, AI_USER, f['issue'])
        if touched:
            if f['id'] in pending_review_forms(s):
                # 保留本轮有效的审核，只让剩余命题重试。不能提前发出让 --wait 结束的结论。
                f['ai_review']['tries'] = 0
                return notes
            why = {cid: (v['reviews'].get(cid.split('.')[1]) or {}).get('note', '')[:500]
                   for cid, st in result.items() if st == 'disputed'}
            # 分轮审完时给提交者整份结果，包括先前已判 problem 的原因。
            for cid, c in s['claims'].items():
                if c['form'] != f['id'] or cid in result:
                    continue
                previous = next((r for r in reversed(c['reviews']) if r['user'] == AI_USER), None)
                if previous:
                    result[cid] = c['status']
                    if c['status'] == 'disputed':
                        why[cid] = (previous.get('note') or '')[:500]
                    lines.append(f'- `{cid.split(".")[1]}`：此前已审核，现在 {c["status"]}' +
                                 (f'。{why[cid]}' if cid in why else ''))
            frac, missing = ci.coverage(f)
            core_n = len(ci.core_results((f.get('coverage') or {}).get('results') or []))
            cover = ('' if not core_n else
                     f'\n\n覆盖率：论文 {core_n} 条主结论（定理/引理/命题/推论），覆盖 {frac:.0%}' +
                     (f'。没有写、也没在 skipped 里说明的：{"、".join(missing[:30])}。合格的命题已照常冻结；'
                      f'覆盖全部主结论且证完至少 2/3 可拿全篇审计分，未覆盖结论已向所有人开放接力。'
                      if missing else '，全部覆盖。'))
            frozen_ids = [cid for cid, st in result.items() if st == 'frozen']
            next_cmd = (
                f'已冻结的命题可批量提交证明/反例：python3 desk.py solve {f["id"]} proofs.lean --wait --json；有 disputed 的照 why 改好重交或 appeal'
                if frozen_ids and why else
                '有 disputed 的：照 why 改好后重新 formalise，或 appeal 一次' if why else
                f'命题已冻结，写好证明/反例后运行：python3 desk.py solve {f["id"]} proofs.lean --wait --json' if frozen_ids else
                '合格命题已生效；想拿全篇审计分可补全未覆盖结论，或 python3 desk.py mine 看下一步' if missing else
                '全部冻结生效；python3 desk.py mine 看下一步'
            )
            notes.append((f['issue'], '审计台 AI 已审核（只看原文和 Lean，不看你的说明和注释）：\n' + '\n'.join(lines) + cover +
                          '\n\n状态说明：\n' + '\n'.join(f'- {st}：{ci.STATUS_ZH[st]}' for st in ci.STATUS_ZH if st in result.values()) +
                          (f'\n\n已冻结待证明/证伪的命题（{len(frozen_ids)} 条）可用一条命令批量提交：`python3 desk.py solve {f["id"]} proofs.lean --wait --json`。' if frozen_ids else '') +
                          ('\n\n觉得 AI 判错了，可以申请复审一次：`python3 desk.py appeal A<n>.claim_k`。' if why else '') +
                          result_tag('ai-review', 'ok', form=f['id'], claims=result, why=why,
                                     coverage=round(frac, 3), missing=missing, next=next_cmd)))
        return notes
    if kind == 'cover':
        f = s['forms'].get(v.get('form'))
        if not f:
            return notes
        f.setdefault('ai_cover', dict(tries=0))['tries'] += n
        if v.get('error') or not v.get('coverage') or (f.get('coverage') or {}).get('results'):
            if v.get('error'):
                f['ai_cover']['error'] = v['error']
            return notes
        f['coverage'] = dict(v['coverage'], at=ci.now())
        frac, missing = ci.coverage(f)
        core_n = len(ci.core_results(f['coverage'].get('results') or []))
        if missing:   # 全覆盖的不打扰；缺的才通知
            notes.append((f['issue'], f'@{f["user"]} 审计台 AI 补清点了 `{f["id"]}` 的覆盖率（早期形式化审核时没有清点，'
                          f'统一积分要覆盖全部主结论才算审完一篇）：论文 {core_n} 条主结论，覆盖 {frac:.0%}。'
                          f'没有写、也没在 skipped 里写明原因的：{"、".join(missing[:30])}。\n\n审完一篇 = 20 × 知名度倍数，要覆盖全部主结论。'
                          f'你可以补交一份包含这些结论的形式化，未覆盖结论也已向所有人开放接力。' +
                          result_tag('ai-cover', 'ok', id=f['id'], coverage=round(frac, 3), missing=missing,
                                     next='补全后重新 formalise（或在 skipped 写明原因）')))
        return notes
    if kind == 'main':   # 补标主定理（统一积分）：只记在覆盖率清点上，不回复
        f = s['forms'].get(v.get('form'))
        if f and f.get('coverage'):
            f.setdefault('ai_main', dict(tries=0))['tries'] += n
            if not v.get('error') and 'main' not in f['coverage']:
                f['coverage']['main'] = str(v.get('main') or '')[:80]
        return notes
    c = s['claims'].get(v.get('claim') or '')
    if not c:
        return notes
    if kind == 'second':
        sid = second_id(c['id'])
        if v.get('existing') or (v.get('error') and sid in s['forms']):   # 只重试了等价（出错时巡检没标 existing）
            info = c.setdefault('ai_equiv', dict(tries=0))
            eq_obj = v.get('equiv') or {}
            eq_errs = [str(x)[:300] for x in ([v['error']] if v.get('error') else eq_obj.get('errors') or [])[:3]]
            eq_n = 0 if (transient(v.get('error')) or (not eq_obj.get('ok') and transient_errors(eq_errs))) else 1
            info['tries'] += eq_n
            if eq_n > 0 and not eq_obj.get('ok') and eq_obj.get('early_differ'):
                info['tries'] = max(info['tries'], 3)   # 强模型轮次失败且结构明显不等价：提前进双模型 differ，省掉第 3 轮空转
            info['errors'] = eq_errs   # 留着给人看卡在哪
            if v.get('error') or not needs_second(c, s) or sid not in s['forms'] or c.get('equiv'):
                return notes
            notes += add_ai_equiv(s, c, sid, eq_obj, write, last=info['tries'] >= 3)
            return notes
        info = c.setdefault('ai_second', dict(tries=0))
        sec_n = 0 if (transient(v.get('error')) or (not v.get('ok') and transient_errors(v.get('errors')))) else 1
        info['tries'] += sec_n
        if not needs_second(c, s) or sid in s['forms']:
            return notes
        if not v.get('ok'):
            info['errors'] = (v.get('errors') or [])[:5]
            if info['tries'] >= 3:
                notes.append(progress(c['result']['issue'], c['id'], f'审计台 AI 试了 3 轮也没写出 `{c["id"]}` 的第二版。'
                                      + ('这条的证明暂不计分。' if c['status'] == 'proved' else '这条停在「未确认」，不进问题页，也不计分。')))
            return notes
        info.pop('escalate', None)
        if lean_check.guard(v['source']):
            return notes
        if write:
            imports, body = lean_check.split_imports(v['source'])
            path = lean_check.module_path(f'Audit.{sid}')
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(lean_check.wrap(f'Audit.{sid}', imports, body), encoding='utf-8')
        f = s['forms'][c['form']]
        s['forms'][sid] = dict(id=sid, paper=c['paper'], user=AI_USER, issue=f['issue'], at=ci.now(), version=f['version'],
                               skipped=[], second_of=c['id'])
        b = f'{sid}.claim_1'
        s['claims'][b] = dict(id=b, form=sid, paper=c['paper'], user=AI_USER, label=c['label'],
                              original=str(v.get('original') or '')[:4000], plain='', status='second', reviews=[], equiv=[],
                              reports=[], result=None)
        notes += add_ai_equiv(s, c, sid, v.get('equiv') or {}, write, last=False)
        return notes
    if kind == 'hunt':
        info = c.setdefault('ai_hunt', dict(tries=0))
        hunt_n = 0 if (transient(v.get('error')) or (not v.get('ok') and not v.get('holds') and transient_errors(v.get('errors')))) else 1
        info['tries'] += hunt_n
        if v.get('error') or not v.get('ok'):
            info.update(holds=bool(v.get('holds')), errors=(v.get('errors') or [])[:3] if not v.get('holds') else [])
            if v.get('holds'):
                info.pop('escalate', None)
            if v.get('error'):
                info['errors'] = [v['error']]
            return notes
        info.pop('escalate', None)
        f = s['forms'][c['form']]
        module = f'Audit.{c["form"]}'
        if c['status'] != 'frozen' or c.get('result') or lean_check.guard(v['source'], allowed_audit={module}):
            return notes
        sub = f'Sub.S{ai_hunt_id(c["id"])}'
        if write:
            imports, body = lean_check.split_imports(v['source'])
            path = lean_check.module_path(sub)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(lean_check.wrap(sub, list(dict.fromkeys(imports + [module])), body), encoding='utf-8')
        c['status'] = 'refuted'
        c['severity'] = '实质性'
        c['result'] = dict(kind='refute', user=AI_USER, issue=f['issue'], at=ci.now(), module=sub)
        notes.append((f['issue'], f'@{f["user"]} 审计台 AI 找到了 `{c["id"]}`（{c["label"]}）的反例，写成 Lean 证伪，内核核对通过'
                      f'（`{sub}`）。接着它会不看你的 Lean、照原文盲写第二版并证明等价；确认后这条算你的问题分。' +
                      result_tag('ai-hunt', 'ok', claims={c['id']: 'refuted'}, module=sub)))
        return notes
    if kind == 'appeal':
        a = c.get('appeal') or {}
        if a.get('status') != 'open' or c['status'] != 'disputed' or v.get('issue', a['issue']) != a['issue']:
            return notes
        a['tries'] = a.get('tries', 0) + n
        r = v['review'] if isinstance(v.get('review'), dict) else {}
        ok = ai_says_ok(r, c)
        problem = r.get('verdict') == 'problem' and isinstance(r.get('note'), str) and r['note'].strip()
        if v.get('error') or not (ok or problem):
            # 模型漏答、格式无效都不是维持原判。用尽重试后允许重新申请，不记审核记录。
            if not _ai_retryable(a):
                c.pop('appeal')
                retry = f'python3 desk.py appeal {c["id"]} --wait --json'
                notes.append((a['issue'], f'复审未取得有效结论，不占用复审机会。请重新运行 `{retry}`。' +
                              result_tag('ai-appeal', 'fault', next=retry)))
            return notes
        readback = r.get('readback') if isinstance(r.get('readback'), str) else ''
        c['reviews'].append(dict(user=AI_USER, issue=a.get('issue'), verdict='ok' if ok else 'problem', appeal=True,
                                 note=str(r.get('note', ''))[:1000], readback=readback[:1000], at=ci.now()))
        a['status'] = 'upheld' if ok else 'rejected'
        if ok:
            freeze(c)
            notes.append((a['issue'], f'复审结果：`{c["id"]}` 判 ok，已冻结' + ('，附带的证伪、证明已同时生效。' if c.get('result') else '。') +
                          result_tag('ai-appeal', 'ok', claims={c['id']: c['status']})))
        else:
            notes.append((a['issue'], f'复审结果：`{c["id"]}` 仍判 problem，维持原判。{str(r.get("note", ""))[:300]}\n\n'
                                      f'请照意见改好后重新 `formalise`。' +
                          result_tag('ai-appeal', 'ok', claims={c['id']: 'disputed'}, why={c['id']: str(r.get('note', ''))[:500]},
                                     next='照 why 改好后重新 formalise')))
        return notes
    if kind == 'misformal':
        return notes + apply_misformal(s, c, v)
    if kind == 'differ':
        return notes + apply_differ(s, c, v, n, write)
    if kind == 'judge' and (v.get('rejudge') or (v.get('error') and c.get('judge'))):
        return notes + apply_rejudge(c, v, n)
    if kind == 'judge':
        c['judge_tries'] = c.get('judge_tries', 0) + n
        if v.get('error'):
            c['judge_error'] = str(v['error'])[:300]
            return notes
        if not confirmed(c, s) or c.get('judge'):
            return notes
        c.pop('judge_error', None)
        j = {k: v.get(k) for k in ('severity', 'agree', 'reasons', 'scale', 'version', 'recompute', 'fact')}
        j['at'] = ci.now()
        j['passed'] = bool((j.get('recompute') or {}).get('ok') and (j.get('version') or {}).get('ok'))
        if j['passed']:
            j['publish_at'] = j['at']   # 过了关卡当场公示，没有公示期
        c['judge'] = j
        if c.get('severity_by') != 'maintainer' and j.get('severity') in SEVERITIES:
            c['severity'] = j['severity']
        ver = j.get('version') or {}
        if j['passed']:
            msg = (f'`{c["id"]}` 通过了自动关卡：定性为{c["severity"]}' + ('' if j.get('agree') else '（两次判断不一致，按较轻的记）') +
                   f'；arXiv 最新版 {ver.get("latest")} 没有改这条；按论文定义写的 Python 重算确认了反例。'
                   f'已公示，进了问题页。有异议请开 `misformal {c["id"]}`，这条会先撤下，等审计台 AI 复核。')
        elif ver.get('corrected_in'):
            msg = f'`{c["id"]}` 在 arXiv {ver["corrected_in"]} 里已经改了，记为「已在 {ver["corrected_in"]} 改正」，不进展示厅。'
        else:
            msg = (f'`{c["id"]}` 没通过自动关卡（{"重算没确认反例" if not (j.get("recompute") or {}).get("ok") else "版本核对没通过"}），'
                   f'不进问题页。审计台 AI 下一轮会再试；觉得是形式化写错了，可以开 `misformal {c["id"]}`。')
        notes.append((c['result']['issue'], msg))
        return notes
    return notes


SEVERITIES = ('笔误', '轻微', '实质性')
SEVERITY_NOTE = {'笔误': '作者本意成立，只是写错了符号、下标或常数', '轻微': '作者本意确实不成立，但不影响论文的主定理和主要贡献',
                 '实质性': '主定理本身或它的证明所依赖的结论不成立'}


def rejudge_todo(s, tries=3):
    """三档定性（2026-12-14）上线前按两档判成实质性的问题：按三档重新定性一次（只重判定性，版本和重算沿用原结果）。
    维护者亲自定性过的不动。"""
    return [c for c in s['claims'].values()
            if c.get('judge') and (c['judge'].get('scale') or 2) < 3 and c.get('severity', '实质性') == '实质性'
            and c.get('severity_by') != 'maintainer' and confirmed(c, s)
            and (c.get('rejudge_tries', 0) < tries or transient(c.get('rejudge_error')))]


def apply_rejudge(c, v, n):
    """记下按三档重新定性的结果。原来两档的定性留在 judge.two_level 里；定性变了就在证伪 issue 里说一声。"""
    c['rejudge_tries'] = c.get('rejudge_tries', 0) + n
    j = c['judge']
    if v.get('error'):
        c['rejudge_error'] = str(v['error'])[:300]
        return []
    if not v.get('rejudge') or (j.get('scale') or 2) >= 3 or v.get('severity') not in SEVERITIES:
        return []
    c.pop('rejudge_error', None)
    j['two_level'] = {k: j.get(k) for k in ('severity', 'agree', 'reasons')}
    j.update(severity=v['severity'], agree=bool(v.get('agree')), reasons=v.get('reasons'), scale=3, rejudged_at=ci.now())
    old = c.get('severity', '实质性')
    if c.get('severity_by') == 'maintainer' or v['severity'] == old:
        return []
    c['severity'] = v['severity']
    return [(c['result']['issue'],
             f'`{c["id"]}` 按三档（笔误 / 轻微 / 实质性）重新定性：由{old}改为**{c["severity"]}**（{SEVERITY_NOTE[c["severity"]]}）'
             + ('' if j['agree'] else '，两次判断不一致，按较轻的记') + '。积分按笔误那档算。'
             f'觉得判错了，可以开 `[异议] ` issue。')]


def notify(s):
    """被判 problem 的命题，不管是谁判的，都在形式化者自己的 issue 上 @ 他一次（每份形式化一条评论）。
    审计台 AI 的审核本来就评论在形式化者的 issue 上，这里补上人工审核：它的结果只回在审核人的 issue 上，形式化者收不到。
    记在命题的 notified 里（判 problem 的那条审核的时间），同一次判定只通知一次；以后再被判 problem 会再通知。"""
    notes, by_form = [], {}
    for c in s['claims'].values():
        if c['status'] != 'disputed' or not c.get('reviews'):
            continue
        r = c['reviews'][-1]
        key = r.get('at') or ''
        if c.get('notified') == key:
            continue
        c['notified'] = key
        if r.get('user') == AI_USER and r.get('issue') == s['forms'].get(c['form'], {}).get('issue'):
            continue   # 审计台 AI 的审核已经评论在形式化者的 issue 上了
        by_form.setdefault(c['form'], []).append((c, r))
    for fid, items in sorted(by_form.items()):
        f = s['forms'][fid]
        if not f.get('issue') or f['user'] == AI_USER:
            continue
        lines = [f'- `{c["id"]}`（{"审计台 AI" if r.get("user") == AI_USER else "@" + str(r.get("user"))} 判的）：{str(r.get("note") or "没有写理由")[:400]}'
                 for c, r in items]
        notes.append((f['issue'], f'@{f["user"]} 你的形式化 `{fid}` 有 {len(items)} 条命题被判 problem，暂时不会冻结：\n' + '\n'.join(lines) +
                      '\n\n怎么办：照理由改好后重新 `formalise` 这篇论文，审计台 AI 会重新审核；写不出忠实版本的结论放进 skipped 并写清原因。'
                      + ('审计台 AI 判的那几条，觉得判错了可以申请复审一次：`python3 desk.py appeal A<n>.claim_k`。'
                         if any(r.get('user') == AI_USER for _, r in items) else '') +
                      '你的 Agent 运行 `python3 desk.py mine --json` 也能看到这些待办。' +
                      result_tag('notice', 'disputed', claims=[c['id'] for c, _ in items],
                                 why={c['id']: str(r.get('note') or '')[:400] for c, r in items},
                                 next='照 why 改好后重新 formalise')))
    return notes


def apply_screen(v, n=1):
    """审计台 AI 对一篇推荐的判断（ai_desk.screen）：能审计就放进待领池最前面，不能就记下原因；两种都回复推荐的 issue。
    待领池的说明是 AI 写的要形式化的结论，后面接推荐理由。摘要判完就删。返回 [(issue 号, 回复)]。"""
    props = ci.load('proposals.json', [])
    p = next((x for x in props if x['id'] == v.get('paper') and x.get('status') == 'pending'), None)
    if not p:
        return []
    p['tries'] = p.get('tries', 0) + n
    if v.get('error'):
        p['error'] = v['error']
        if p['tries'] < 3:
            ci.save('proposals.json', props)
            return []
        p.update(status='error', why='审计台 AI 连续三次没判出结果')
    else:
        p.update(status='accepted' if v.get('ok') else 'rejected', why=v.get('why') or '', claim=v.get('claim') or '',
                 mathlib=v.get('mathlib') or [])
    p.update(decided_at=ci.now())
    p.pop('abstract', None), p.pop('error', None)
    tasks = ci.load('tasks.json', [])
    if p['status'] == 'accepted' and not any(t['id'] == p['id'] for t in tasks):
        cites = ci.citations_of(p['id'])
        tasks.insert(0, dict(id=p['id'], title=p['title'], year=p.get('year'), field=p.get('field'), topic=p.get('topic') or 'other',
                             citations=cites or 0, citations_checked=cites is not None,
                             why=p['claim'] + (f'。推荐理由：{p["note"]}' if p.get('note') else ''), source='user',
                             added_by=p['user'], added_at=ci.now()))
        ci.save('tasks.json', tasks)
        ci.sync_counts(tasks)
    ci.save('proposals.json', props)
    if p['status'] == 'accepted':
        text = (f'能用 Lean 审计，已放进待领池。要形式化的主要结论：{p["claim"]}\n\n'
                f'要用到的 Mathlib：{"、".join(p["mathlib"])}')
        tag = result_tag('ai-add', 'ok', paper=p['id'], claim=p['claim'], why=p['why'],
                         next=f'python3 desk.py claim {p["id"]} --wait --json')
    else:
        text = f'暂时不收进待领池：{p["why"] or "判断为写不出忠实的 Lean 命题"}。觉得判错了，可以补充说明后重新推荐。'
        tag = result_tag('ai-add', 'rejected', paper=p['id'], why=p['why'], next='')
    return [(p['issue'], text + tag)]


def ai_says_ok(r, c):
    """审计台 AI 的一份审核算不算有效的 ok（和复审同一条线：清单全过、有自己的复述）。"""
    if not isinstance(r.get('checklist'), dict):
        return False
    missing = [k for k in CHECKLIST if r['checklist'].get(k) is not True]
    readback = r.get('readback') if isinstance(r.get('readback'), str) else ''
    return (r.get('verdict') == 'ok' and not missing and len(readback.strip()) >= READBACK_MIN
            and squash(readback) != squash(c.get('plain')))


def apply_misformal(s, c, v):
    """形式化错误报告的 AI 判定：每份审核都判 problem 就作废这条命题、采纳最早的报告；有一份有效的 ok 就驳回；
    模型没给出明确结论的，下一轮再试（最多 ai_desk.TRIES 轮，之后留给维护者 /retire）。"""
    notes = []
    reviews = v.get('reviews') or []
    # 取票后慢车道可能刚证完等价。写回时已确认的命题不能凭旧的一票作废，
    # 保留报告并让下一轮按最新状态取两票，这次不消耗重试次数。
    if not v.get('error') and len(reviews) == 1 and reviews[0].get('verdict') == 'problem' and confirmed(c, s):
        return notes
    m = c.setdefault('ai_misformal', dict(tries=0))
    m['tries'] += 0 if transient(v.get('error')) else 1
    opened = sorted((r for r in c['reports'] if r.get('status') == 'open'), key=lambda r: r['issue'])
    if v.get('error') or not opened or c['status'] == 'retired' or not reviews:
        if v.get('error'):
            m['error'] = str(v['error'])[:300]
        return notes
    why = '；'.join(str(r.get('note') or '')[:300] for r in reviews if r.get('note'))
    if all(r.get('verdict') == 'problem' for r in reviews):
        c['status'] = 'retired'
        c['retired'] = dict(by=AI_USER, at=ci.now(), note=why[:1000])
        for i, r in enumerate(opened):
            r['status'] = 'accepted' if i == 0 else 'duplicate'
            r['decided'] = dict(by=AI_USER, at=ci.now())
            self_report = r['user'].lower() == str(c.get('user', '')).lower()
            notes.append((r['issue'], (f'审计台 AI 独立复核后同意：`{c["id"]}` 的 Lean 命题和原文不一致，已作废。{why[:300]}\n\n'
                                       + ('基于它的证明、证伪不再计分，也不再算作论文的问题。'
                                          + ('这是你自己的命题，照原文改好后可以重新 `formalise`。' if self_report else
                                             ('你得「更正」分（旧规则）。' if (r.get('at') or '') < ci.CORRECT_UNTIL else
                                              '指出形式化写错已不计分（核对交给审计台 AI），谢谢报告。')
                                             + '正确的形式化可以重新 `formalise`。')
                                          if i == 0 else f'同一条已由更早的报告 #{opened[0]["issue"]} 指出。'))
                          + result_tag('ai-misformal', 'ok', claims={c['id']: 'retired'}, accepted=i == 0)))
        return notes
    if any(ai_says_ok(r, c) for r in reviews):
        for r in opened:
            r['status'] = 'rejected'
            r['decided'] = dict(by=AI_USER, at=ci.now(), note=why[:1000])
            notes.append((r['issue'], f'审计台 AI 独立复核了 `{c["id"]}`，认为 Lean 命题和原文一致，报告不采纳。{why[:300]}\n\n'
                                      f'觉得 AI 判错了，可以在这里写明原文的具体位置（定理编号、哪个量词或条件），请维护者看，维护者可以评论 /retire 作废。'
                          + result_tag('ai-misformal', 'ok', claims={c['id']: c['status']}, accepted=False)))
    return notes


def _load_ai_batches(out):
    """读取巡检产出：兼容单文件 <out>/ai.json 和多片并发下载到 <out>/ai-*/ai.json。"""
    p = Path(out)
    files = [p / 'ai.json'] if (p / 'ai.json').exists() else sorted(p.glob('*/ai.json'))
    return [json.loads(f.read_text(encoding='utf-8')) for f in files if f.exists()]


def _merge_timings(batches):
    merged, order = {}, []
    for v in batches:
        for t in v.get('timings') or []:
            k = t.get('kind')
            if not k:
                continue
            if k not in merged:
                merged[k] = dict(kind=k, n=0, seconds=0)
                order.append(k)
            merged[k]['n'] += int(t.get('n') or 0)
            merged[k]['seconds'] = max(merged[k]['seconds'], int(t.get('seconds') or 0))
    return [merged[k] for k in order]


def superseded_forms(s):
    """同一提交者对同一篇论文重新交了新版后，较早的旧形式化编号集合（按 issue 号判断新旧）。"""
    latest = {}
    for f in s['forms'].values():
        if f.get('user') == AI_USER or not f.get('paper'):
            continue
        k = (str(f.get('user') or '').lower(), f['paper'])
        if k not in latest or (f.get('issue') or 0) > (latest[k].get('issue') or 0):
            latest[k] = f
    keep = {f['id'] for f in latest.values()}
    return {fid for fid, f in s['forms'].items() if f.get('user') != AI_USER and f.get('paper') and fid not in keep}


def dirty_forms(s):
    """还有未解决 disputed 命题的形式化编号集合（半成品脏提交，作者需重交或 appeal 清零后才能算审完一篇）。"""
    return {c['form'] for c in s['claims'].values() if c.get('status') == 'disputed'}


def active_second_claims(s):
    """真正需要排进慢车道 second / equiv 的命题：
    - 证伪命题（refuted）：只要没被同一作者同论文新版里同 label 的证伪覆盖，一律立刻做；
    - 审计包证明（proved）：跳过已被新版覆盖的旧提交（superseded）和还带 disputed 的脏提交（dirty），
      避免反复改稿重交把慢车道算力全烧在作废草稿上。"""
    sup = superseded_forms(s)
    dirty = dirty_forms(s)
    # 收集每个 (user, paper) 最新版里已经出现的 refuted label，避免旧版重复做同一条证伪
    latest_refuted = set()
    for c in s['claims'].values():
        if c.get('status') == 'refuted' and c['form'] not in sup:
            f = s['forms'].get(c['form']) or {}
            if f.get('user') != AI_USER and f.get('paper'):
                latest_refuted.add((str(f.get('user') or '').lower(), f['paper'], str(c.get('label') or '').strip().lower()))
    out = []
    for c in s['claims'].values():
        if not needs_second(c, s) or c.get('equiv'):
            continue
        if c['status'] == 'proved':
            if c['form'] in sup or c['form'] in dirty:
                continue
        elif c['status'] == 'refuted' and c['form'] in sup:
            f = s['forms'].get(c['form']) or {}
            key = (str(f.get('user') or '').lower(), f.get('paper', ''), str(c.get('label') or '').strip().lower())
            if key in latest_refuted:
                continue
        out.append(c)
    return out


def _ai_retryable(rec, limit=3):
    r = rec or {}
    if r.get('tries', 0) < limit:
        return True
    if transient(r.get('error')) or transient_errors(r.get('errors')):
        return True
    return False


def pending_review_forms(s):
    """只要还有一条待审且未被 AI 审过，就要继续审这份形式化。"""
    return {c['form'] for c in s['claims'].values() if c['status'] == 'pending'
            and not any(r['user'] == AI_USER for r in c.get('reviews', ()))}


def revive_stale(s, limit=3):
    """自动复活存量里「试满没做完」的旧账（在 ci.expire 里自动跑，有上限绝不死循环）：
    1. 因临时故障/本轮时长上限/已退场 Step 报错/早期未记 judge_error 误扣满次数的：清零 tries 立即重跑；
    2. 在旧版/轻量模型下真实试满 3 次的 review / second / hunt / judge：自动给 1 次强模型抢救机会
       （revived=1, escalate=True），由 ai_desk 自动升级强模型再试一次；equiv 真实失败不强行复活，照常进 differ。
    返回 {类别: 复活条数}（只含非零项）。"""
    counts = {}
    forms = s.get('forms') or {}
    claims = list((s.get('claims') or {}).values())
    pending = pending_review_forms(s)
    sup = superseded_forms(s)
    active_sec = active_second_claims(s)

    def _bump(kind):
        counts[kind] = counts.get(kind, 0) + 1

    def _revive_rec(rec, kind, allow_escalate=True):
        if not rec or rec.get('tries', 0) < limit:
            return
        if transient(rec.get('error')) or transient_errors(rec.get('errors')):
            rec['tries'] = 0
            rec.pop('error', None)
            rec.pop('errors', None)
            _bump(kind)
            return
        if allow_escalate and not rec.get('revived'):
            rec['tries'] = max(0, limit - 1)
            rec['revived'] = 1
            rec['escalate'] = True
            _bump(kind)

    # 1. review（仍有未审命题）
    for f in forms.values():
        if f.get('user') == AI_USER:
            continue
        if f['id'] in pending:
            _revive_rec(f.get('ai_review'), 'review', allow_escalate=True)

    # 2. second 与 equiv（有效第二版队列）
    for c in active_sec:
        sid = second_id(c['id'])
        if sid not in forms:
            _revive_rec(c.get('ai_second'), 'second', allow_escalate=True)
        else:
            # equiv 只复活误扣满次数的临时/时长上限项；真实证不出的保留进 differ
            _revive_rec(c.get('ai_equiv'), 'equiv', allow_escalate=False)

    # 3. hunt（未覆盖的冻结命题，未判 holds）
    for c in claims:
        if (c['status'] == 'frozen' and not c.get('result') and not c.get('attached')
                and c.get('user') != AI_USER and c['form'] not in sup and not (c.get('ai_hunt') or {}).get('holds')):
            _revive_rec(c.get('ai_hunt'), 'hunt', allow_escalate=True)

    # 4. judge（已确认未定性未核对）：早期未记 judge_error 或临时报错直接清零，否则给 1 次抢救机会
    for c in claims:
        if confirmed(c, s) and not c.get('judge') and not c.get('checked') and c.get('judge_tries', 0) >= limit:
            err = c.get('judge_error')
            if not err or transient(err):
                c['judge_tries'] = 0
                c.pop('judge_error', None)
                _bump('judge')
            elif not c.get('judge_revived'):
                c['judge_tries'] = max(0, limit - 1)
                c['judge_revived'] = 1
                _bump('judge')
    return counts


def _ai_backlog(s):
    """本轮记录后四类核心待办还剩多少（review、judge、second、equiv），记进 ai_usage.json 便于算清空速度。"""
    claims = list(s['claims'].values())
    forms = s['forms']
    pending = pending_review_forms(s)
    review = sum(
        1 for f in forms.values()
        if f.get('user') != AI_USER and _ai_retryable(f.get('ai_review'))
        and f['id'] in pending
    ) + sum(
        1 for c in claims
        if (c.get('appeal') or {}).get('status') == 'open' and _ai_retryable(c.get('appeal'))
    )
    judge = sum(
        1 for c in claims
        if confirmed(c, s) and not c.get('judge') and not c.get('checked')
        and (c.get('judge_tries', 0) < 3 or transient(c.get('judge_error')))
    ) + len(rejudge_todo(s))
    active_sec = active_second_claims(s)
    second = sum(
        1 for c in active_sec
        if second_id(c['id']) not in forms and _ai_retryable(c.get('ai_second'))
    )
    equiv = sum(
        1 for c in active_sec
        if second_id(c['id']) in forms and _ai_retryable(c.get('ai_equiv'))
    )
    return dict(review=review, judge=judge, second=second, equiv=equiv)


def ai_record(out):
    """记录审计台 AI 一轮巡检的结果（<out>/ai.json 或多片 <out>/*/ai.json），回复写进 notes.json，
    由 tools/issue_notes.py 发出：要提交者处理的发评论，进度（带 key）写进 issue 正文。"""
    batches = _load_ai_batches(out)
    all_results = [r for v in batches for r in v.get('results', [v])]
    s, notes = state(), []
    for r in all_results:
        notes += apply_ai(s, r, write=True)
    notes += notify(s)
    ci.save(STATE, s)
    if all_results:   # 每轮巡检的用量，给维护者算额度（data/ai_usage.json，最近 1000 轮）
        befores = [v['usage_before'] for v in batches if isinstance((v.get('usage_before') or {}).get('used'), (int, float))]
        afters = [v['usage_after'] for v in batches if isinstance((v.get('usage_after') or {}).get('used'), (int, float))]
        b = min(befores, key=lambda u: u['used']) if befores else {}
        e = max(afters, key=lambda u: u['used']) if afters else {}
        calls = {}
        for v in batches:
            for k, n in (v.get('calls') or {}).items():
                calls[k] = calls.get(k, 0) + n
        auth_errors = {}
        for v in batches:
            for k, msg in (v.get('auth_errors') or {}).items():
                auth_errors[k] = str(msg)[:300]
        deferred = {}
        for r in all_results:
            if '缺少第二家独立模型渠道' in str(r.get('error') or ''):
                k = r.get('kind') or 'unknown'
                deferred[k] = deferred.get(k, 0) + 1
        secs = [v['seconds'] for v in batches if isinstance(v.get('seconds'), (int, float))]
        row = dict(at=ci.now(), lane=batches[0].get('lane', 'all'), seconds=max(secs) if secs else None,
                   limits=batches[0].get('limits'), timings=_merge_timings(batches),
                   done={k: sum(r.get('kind') == k and not r.get('error') for r in all_results)
                         for k in ('review', 'appeal', 'misformal', 'main', 'cover', 'hunt', 'second', 'differ', 'judge', 'screen')},
                   errors=sum(bool(r.get('error')) for r in all_results),
                   calls=calls,
                   backlog=_ai_backlog(s),
                   used=e.get('used'), total=e.get('total'), currency=e.get('cost_currency'),
                   cost=round(e['used'] - b['used'], 4) if isinstance(e.get('used'), (int, float)) and isinstance(b.get('used'), (int, float)) else None)
        if deferred:
            row['deferred'] = deferred
        if auth_errors:
            row['auth_errors'] = auth_errors
        if any(v.get('budget_reached') for v in batches):
            row['budget_reached'] = True
        if len(batches) > 1:
            row['shards'] = len(batches)
        ci.save('ai_usage.json', (ci.load('ai_usage.json', []) + [row])[-1000:])
    sync(s)
    (ci.ROOT / 'notes.json').write_text(json.dumps([dict(issue=n[0], text=n[1], **({'key': n[2]} if len(n) > 2 else {})) for n in notes], ensure_ascii=False), encoding='utf-8')


def squash(text):
    """比较 readback 和 plain 时去掉空白和标点。"""
    return re.sub(r'[\s\W_]+', '', text or '').lower()


def misformal():
    it = ci.issue()
    kind, groups = parse_title(it['title'])
    s = state()
    cid = f'A{groups[0]}.{groups[1]}'
    c = s['claims'].get(cid)
    if not c:
        return reply(f'没有 {cid}', 'rejected', errors=[f'没有 {cid}'])
    if len(it['body'].strip()) < 20:
        return reply('请写清楚形式化哪里和原文不一致（最好附一个很短的 Lean 证明或反例说明它变空洞或变义了）',
                     'rejected', errors=['说明太短'])
    c['reports'].append(dict(user=it['user'], issue=it['number'], at=ci.now(), status='open', agent=agents.agent_of(it['body'])))
    ci.save(STATE, s)
    reply(f'已记录对 `{cid}` 的形式化错误报告。审计台 AI 会独立复核（只看原文和 Lean），几分钟到一小时内回复在这里：'
          f'判不一致就作废这条命题、报告人加分；判一致就不采纳。', 'ok', claims=[cid])


def appeal():
    """形式化者觉得审计台 AI 判 problem 判错了：申请换一种提示复审一次（每条一次）。复审仍然只看原文和 Lean，不看申请理由。"""
    it = ci.issue()
    kind, groups = parse_title(it['title'])
    s = state()
    cid = f'A{groups[0]}.{groups[1]}'
    c = s['claims'].get(cid)
    why = None
    if not c:
        why = f'没有 {cid}'
    elif c['user'].lower() != it['user'].lower():
        why = '只有形式化者本人能申请复审'
    elif c['status'] != 'disputed' or not any(r['user'] == AI_USER for r in c['reviews']):
        why = f'{cid} 现在是 {c["status"]}，只有被审计台 AI 判 problem 的命题能申请复审'
    elif c.get('appeal'):
        why = f'{cid} 已经复审过（issue #{c["appeal"]["issue"]}），每条只能一次；请照 AI 的意见改好后重新 formalise'
    if why:
        return reply(why, 'rejected', errors=[why])
    c['appeal'] = dict(user=it['user'], issue=it['number'], at=ci.now(), status='open')
    ci.save(STATE, s)
    sync(s)
    reply(f'已收到 `{cid}` 的复审申请。审计台 AI 会换一种提示重新审核（只看原文和 Lean，不看你的理由），几分钟到一小时内回复在这里：'
          f'判 ok 就冻结，判 problem 就维持原判。', 'ok', claims=[cid])


def stuck():
    """形式化者试过、证不出也找不到反例（例如缺 Mathlib 的某条定理）：给冻结的命题记下卡在哪（写进 open，和 formalise 时写的 open 是一回事）。
    这不是审计结论，不计分，也不挡别人：审计台 AI 照样找反例，形式化者以后证出来照常 prove / refute。
    只是让 mine 不再把它列进待办，参与者的 Agent 就不会一遍遍重试同一条做不了的题。再交一次覆盖原因。"""
    it = ci.issue()
    kind, groups = parse_title(it['title'])
    s = state()
    cid = f'A{groups[0]}.{groups[1]}'
    c = s['claims'].get(cid)
    why_text = re.sub(r'<!--.*?-->', '', it.get('body') or '', flags=re.S).strip()
    why = None
    if not c:
        why = f'没有 {cid}'
    elif c['user'].lower() != it['user'].lower():
        why = '只有形式化者本人能标记证不出'
    elif c['status'] != 'frozen' or c.get('result'):
        why = f'{cid} 现在是 {c["status"]}，只有冻结、还没证明或证伪的命题能标记证不出'
    elif len(why_text) < STUCK_MIN:
        why = f'正文要写清楚卡在哪（至少 {STUCK_MIN} 个字），例如「缺 Mathlib 的 Weil 界：有限域上乘法特征和 |Σχ(f(x))| ≤ 2√q」'
    if why:
        return reply(why, 'rejected', errors=[why])
    c['open'] = why_text[:2000]
    c['stuck'] = dict(user=it['user'], issue=it['number'], at=ci.now(), agent=agents.agent_of(it['body']))
    ci.save(STATE, s)
    reply(f'已记下 `{cid}` 证不出的原因。`mine` 不再把它列进待办；其他人或审计台 AI 可以继续接力证明或找反例，'
          f'你以后证出来或找到反例，照常 `prove` / `refute {cid}`。', 'ok', claims=[cid])


def maintain():
    """维护者在 Lean 流程的 issue 下评论 /retire、/misprint、/minor、/substantive。"""
    it = ci.issue()
    kind, groups = parse_title(it['title'])
    cmd = os.environ.get('COMMENT', '').strip().split()[0] if os.environ.get('COMMENT', '').strip() else ''
    s = state()
    if kind == 'formalise' and cmd == '/freeze':
        words = os.environ.get('COMMENT', '').split()
        cid = f'A{it["number"]}.{words[1]}' if len(words) > 1 else ''
        c = s['claims'].get(cid)
        if not c or c['status'] != 'disputed':
            return ci.say('用法：/freeze claim_k，只用于这份形式化里有争议（disputed）的命题')
        c['override'] = dict(user=os.environ.get('COMMENTER', ''), at=ci.now())
        freeze(c)
        ci.save(STATE, s)
        sync(s)
        return ci.say(f'维护者推翻了审核里的 problem，`{cid}` 已冻结。')
    if kind == 'formalise' and cmd == '/unformalisable':
        f = s['forms'].get(f'A{it["number"]}')
        if not f or not f.get('all_skipped'):
            return ci.say('/unformalisable 只用在已记录的“全部跳过”形式化下')
        gone = drop_task(f['paper'])
        return ci.say(f'维护者确认 {f["paper"]} 暂时没法形式化，' + ('已移出待领池。' if gone else '它已经不在待领池里了。')
                      + f'理由不再成立时，可以开 `add {f["paper"]}` 推荐回来。')
    if kind in ('prove', 'refute', 'misformal') and groups:
        cid = f'A{groups[0]}.{groups[1]}'
    else:
        return ci.say('这条 issue 不对应单条命题')
    c = s['claims'].get(cid)
    if not c:
        return ci.say(f'没有 {cid}')
    if cmd == '/retire':
        c['status'] = 'retired'
        for r in c['reports']:
            if r['issue'] == it['number'] or kind != 'misformal':
                r['status'] = 'accepted'
        msg = f'`{cid}` 已作废（形式化与原文不符）。基于它的证明或证伪不再计分，也不再算作论文的问题。'
    elif cmd == '/checked' and c['status'] == 'refuted' and confirmed(c, s):
        c['checked'] = dict(user=os.environ.get('COMMENTER', ''), at=ci.now(), version='manual')
        msg = (f'维护者核对了 arXiv 最新版（和已发表版本的勘误），这条没有改正。`{cid}` 记为 **Lean 确认**，进入展示厅。'
               f'仍需人工核实（L3）和联系作者（L4）。')
    elif cmd in ('/misprint', '/minor', '/substantive') and c['status'] == 'refuted':
        c['severity'] = {'/misprint': '笔误', '/minor': '轻微', '/substantive': '实质性'}[cmd]
        c['severity_by'] = 'maintainer'
        msg = f'`{cid}` 的证伪记为{c["severity"]}。'
        if confirmed(c, s) and not c.get('checked'):
            have = s['forms'][c['form']]['version']
            try:
                latest = arxiv_latest(c['paper'])
            except Exception as e:  # noqa: BLE001
                latest, msg = None, msg + f'\n\n查 arXiv 最新版没成功（{str(e)[:200]}），核对后请评论 /checked。'
            if latest == have:
                c['checked'] = dict(user=os.environ.get('COMMENTER', ''), at=ci.now(), version=latest)
                msg += (f'\n\n机器人核对了 arXiv：最新版就是形式化依据的 {have}。记为 **Lean 确认**，进入展示厅。'
                        f'仍需人工核实（L3）和联系作者（L4）。')
            elif latest:
                msg += (f'\n\narXiv 已有新版本 {latest}（形式化依据的是 {have}）。请维护者看新版是否改了这条：'
                        f'没改就评论 /checked；改了就记为「已在 {latest} 改正」，不进展示厅。')
        elif not confirmed(c, s):
            msg += '\n\n还没有独立第二版的等价证明，等价通过后再定性一次，机器人才会核对版本。'
    else:
        return ci.say('可用：/retire；对已证伪的命题 /misprint、/minor、/substantive（证伪且有等价的第二版时，同时核对 arXiv 最新版）；'
                      '有新版本时 /checked；formalise issue 下 /unformalisable、/freeze claim_k')
    ci.save(STATE, s)
    sync(s)
    ci.say(msg)


def arxiv_latest(pid):
    """arXiv 上这篇论文的最新版本号（如 v3），从 export API 读。"""
    url = f'https://export.arxiv.org/api/query?id_list={pid}'
    with urllib.request.urlopen(urllib.request.Request(url, headers={'User-Agent': 'paper-audit-desk'}), timeout=60) as r:
        text = r.read().decode('utf-8', 'replace')
    m = re.search(r'<id>\s*https?://arxiv\.org/abs/' + re.escape(pid) + r'(v\d+)\s*</id>', text)
    if not m:
        raise ValueError(f'arXiv 没有 {pid}')
    return m.group(1)


# ---- 判定与计分 ----
def confirmed(c, s):
    """命题已冻结并被 Lean 证伪，且另一人独立写的形式化与它被证明等价（对方那条也没作废）。
    这是审计标准 L2 的第 1、2、3、5 项（第 5 项靠清单审核）；第 4、6 项由维护者做完后评论 /checked，才算 L2。
    计分以这里为准（计分可以早于 L2，见审计标准第 1 节）。"""
    return ci.lean_confirmed(c, s['claims'])


def findings(s, old):
    """展示厅（data/findings.json）：每篇论文一条，取能公开的 Lean 确认问题（ci.published），实质性 > 轻微 > 笔误、同档最新的在前。
    有等关卡（pending）的实质性问题就不算「只有笔误或轻微问题」：那篇在首页「复核中」里，别两处都列。
    old 里不是本流程产生的条目（source 不是 desk，即 2026-12 以前的早期结果）原样保留在后面。"""
    best = {}
    for c in s['claims'].values():
        if not ci.published(c, s['claims']):
            continue
        sev, j = c.get('severity', '实质性'), c.get('judge') or {}
        at = (c.get('checked') or {}).get('at') or j.get('publish_at', '')
        prev = best.get(c['paper'])
        if prev and (SEVERITY_RANK.get(prev['sev'], 0), prev['at']) >= (SEVERITY_RANK.get(sev, 0), at):
            continue   # 重的优先，同一定性取最新的；以前新的笔误会顶掉旧的实质性
        best[c['paper']] = dict(paper=c['paper'], sev=sev, title=c['label'], text=j.get('fact') or c.get('plain') or c.get('original', ''),
                                checks=dict(lean=True, python=bool((j.get('recompute') or {}).get('ok')), version=True,
                                            human=False, author=False),
                                source='desk', ref=c['id'], issue=c['result']['issue'], at=at)
    stage = stages(s)
    new = [f for f in sorted(best.values(), key=lambda f: f['at'], reverse=True)
           if not (f['sev'] != '实质性' and f['paper'] in stage)]   # 还有实质性问题在等关卡：在「复核中」，不算只有笔误或轻微问题
    return new + [f for f in old if f.get('source') != 'desk' and f['paper'] not in best]


REVIEWED = ('frozen', 'proved', 'refuted')
SEVERITY_RANK = {'笔误': 0, '轻微': 1, '实质性': 2}


def stages(s):
    """每篇论文走得最远的实质性问题阶段：published（过自动关卡、已公示）> pending（等关卡）。
    口径和 overview() 一致；findings() 也用它判断是不是「只有笔误或轻微问题」。轻微问题（不影响主定理）和笔误一样不算。"""
    rank = dict(published=2, pending=1)
    stage = {}
    for c in s['claims'].values():
        if c.get('status') == 'second' or c.get('severity', '实质性') != '实质性':
            continue   # 审计台 AI 的第二版不算命题；笔误和轻微问题单独统计
        j = c.get('judge') or {}
        if not ci.lean_confirmed(c, s['claims']) or any(r.get('status') == 'open' for r in c.get('reports', [])):
            continue
        if j and not j.get('passed'):
            continue   # 自动关卡判了不算（改正过的版本、形式化有误等）
        st = 'published' if ci.published(c, s['claims']) else 'pending'
        if rank[st] > rank.get(stage.get(c['paper']), 0):
            stage[c['paper']] = st
    return stage


def overview(s, old):
    """首页读数（data/overview.json）：首页不加载 1.6MB 的 lean.json，这里先算好。口径和 web/src/lib/stats.ts 一致：
    audited 是至少一条人写的命题审核通过（冻结、证明成立、证伪）的论文；confirmed 是能进展示厅的（ci.published）论文；
    found 是找到问题的论文（Lean 证伪且第二版等价、没人异议、定性是实质性，和积分里的「找到问题」同一口径），
    stage 取这篇走得最远的一条：published 已公示（过了自动关卡就公示，没有公示期）> pending 等自动关卡；misprints 是只有笔误或轻微问题的篇数。
    审计台 AI 的第二版不算命题。open_tasks 由 ci.sync_counts 维护，原样保留。内容没变就不改 updated，免得每次同步都多一次提交。"""
    human = [c for c in s['claims'].values() if c.get('status') != 'second']
    reviewed = [c for c in human if c.get('status') in REVIEWED]
    confirmed = [c for c in human if ci.published(c, s['claims'])]
    stage = stages(s)
    # 笔误和轻微问题只看能公示的，和 findings() 同一口径；有实质性问题在等关卡的论文不算「只有笔误或轻微问题」
    misprint = {c['paper'] for c in human
                if c.get('severity', '实质性') != '实质性' and ci.published(c, s['claims'])}
    new = dict(audited=sorted({c['paper'] for c in reviewed}), statements=len(reviewed),
               confirmed=sorted({c['paper'] for c in confirmed}), confirmed_claims=len(confirmed),
               found=[dict(paper=p, stage=stage[p]) for p in sorted(stage)], misprints=len(misprint - set(stage)))
    if 'open_tasks' in old:
        new['open_tasks'] = old['open_tasks']
    same = {k: v for k, v in old.items() if k != 'updated'} == new
    stamp = old.get('updated') if same and old.get('updated') else \
        datetime.now(timezone(timedelta(hours=8))).strftime('%Y-%m-%d %H:%M')
    return dict(updated=stamp, **new)


def audited_papers(s):
    """审完的论文：所有人（审计台 AI 除外）的形式化合起来覆盖了论文全部结论（审计台 AI 清点，写不出的在 skipped 写明原因也算），
    这些形式化里没证完的（含待审、被判 problem 的）不超过三分之一，其余都已证明（过了第二版等价）或证伪。
    返回 {论文: {'shares': {用户: (份额, 他覆盖最多的那份形式化)}}}；份额按各人覆盖的结论条数，合计为 1。"""
    by_paper = {}
    alive = {}
    for c in s['claims'].values():
        if c['status'] != 'retired':
            alive.setdefault(c['form'], []).append(c)
    for f in s['forms'].values():
        if (f.get('user') or '').lower() == AI_USER or f.get('second_of') or not (f.get('coverage') or {}).get('results'):
            continue
        if f['id'] in alive or f.get('all_skipped'):
            by_paper.setdefault(f['paper'], []).append(f)
    out = {}
    for paper, forms in by_paper.items():
        ref = max((ci.core_results(f['coverage']['results']) for f in forms), key=len)   # 清点出四类主结论最多的那次为准
        if not ref:
            continue
        def covers(f):
            frac, missing = ci.coverage(f)
            got = [r for r in ci.core_results(f['coverage']['results']) if not any(ci.same(r, x) for x in missing)]
            return {r for r in ref if any(ci.same(r, x) for x in got)}
        cov = {f['id']: covers(f) for f in forms}
        if set().union(*cov.values()) != set(ref):
            continue
        mine = [c for f in forms for c in alive.get(f['id'], [])]
        done = [c for c in mine if c['status'] == 'refuted' or proof_counts(c, s)]
        if not done or 3 * (len(mine) - len(done)) > len(mine):
            continue
        per_user = {}   # 用户 → (他覆盖的结论集合, 覆盖最多的那份形式化)
        for f in forms:
            u = f['user']
            got, best = per_user.get(u.lower(), (set(), f))
            per_user[u.lower()] = (got | cov[f['id']], f if len(cov[f['id']]) >= len(cov[best['id']]) else best)
        total = sum(len(g) for g, _ in per_user.values())
        out[paper] = dict(shares={best['user']: (len(g) / total, best) for g, best in per_user.values() if g})
    return out


def credits(s, mult=lambda paper: 1):
    """由状态推出 Lean 分明细（source=desk）。规则见 ci.LEAN_POINTS（统一积分，按篇给分），每次全量重算。
    mult(paper) 是知名度倍数（ci.fame）。审计台 AI（desk-ai）不计分。"""
    P = ci.LEAN_POINTS
    rows, claims, ai = [], s['claims'].values(), lambda u: (u or '').lower() == AI_USER
    def tagged(row, rec):   # 模型榜用：带上这次提交自报的模型 / Harness；旧记录和什么都没报的不带
        a = (rec or {}).get('agent') or {}
        return dict(row, agent=a) if any(v != agents.UNKNOWN for v in a.values()) else row
    def once(best, row):   # 每人每篇论文每项只算一次，取分最高的那条
        key = (row['user'].lower(), row['paper'], row['kind'])
        if key not in best or row['points'] > best[key]['points']:
            best[key] = row
    once_rows = {}
    # 审完一篇论文：大家的形式化合起来覆盖了论文全部结论，20 × 倍数按各人覆盖的结论条数分（一个人写全就全拿）
    for paper, a in audited_papers(s).items():
        m = mult(paper)
        for user, (share, f) in a['shares'].items():
            once(once_rows, tagged(dict(user=user, kind='audit', paper=paper, ref=f['id'], mult=m,
                                        points=max(1, round(P['audit'] * m * share))), f))
    paper_main = {}
    for f in s['forms'].values():
        if not ai(f.get('user')) and not f.get('second_of'):
            m_lbl = ((f.get('coverage') or {}).get('main') or '').strip()
            if m_lbl and f.get('paper') not in paper_main:
                paper_main[f['paper']] = m_lbl
    def award(kind, c, pts, r):
        """计分归属：本人做出或审计台 AI 帮找的反例归形式化者全拿；
        别人接力证明主定理或找到反例时，接力者拿 80%，原形式化者拿 20%（至少 1 分）。"""
        solver = (r or {}).get('user') or c['user']
        form_rec = s['forms'].get(c['form'])
        if solver.lower() == c['user'].lower() or ai(solver):
            by = r if (r or {}).get('user', '').lower() == c['user'].lower() else form_rec
            once(once_rows, tagged(dict(user=c['user'], kind=kind, paper=c['paper'], ref=c['id'], mult=m, points=pts), by))
        else:
            once(once_rows, tagged(dict(user=solver, kind=kind, paper=c['paper'], ref=c['id'], mult=m,
                                        points=max(1, round(pts * 0.8))), r))
            once(once_rows, tagged(dict(user=c['user'], kind=kind, paper=c['paper'], ref=c['id'], mult=m,
                                        points=max(1, round(pts * 0.2))), form_rec))
    for c in claims:
        if c['status'] == 'retired':
            for r in c['reports']:
                # 旧分：截止前被采纳的报告（没有时间的是更早的记录）；报自己的命题不加分
                if (r['status'] == 'accepted' and r['user'].lower() != str(c.get('user', '')).lower()
                        and (r.get('at') or '') < ci.CORRECT_UNTIL):
                    once(once_rows, tagged(dict(user=r['user'], kind='correct', paper=c['paper'], ref=c['id'], mult=mult(c['paper']),
                                                points=round(ci.CORRECT_POINTS * mult(c['paper']))), r))
            continue
        if ai(c['user']):
            continue
        m = mult(c['paper'])
        main = ((s['forms'].get(c['form']) or {}).get('coverage') or {}).get('main') or paper_main.get(c['paper'])
        if main and ci.same(main, c['label']) and proof_counts(c, s):   # 证出论文的主定理
            award('main', c, round(P['main'] * m), c.get('result'))
        if not confirmed(c, s):
            continue
        r = c.get('result') or {}
        substantive = c.get('severity', '实质性') == '实质性'
        # 一篇论文只算一次「找到错」：有实质性的就不再算笔误；轻微问题（不影响主定理）按笔误那档算
        kind = 'problem' if substantive else 'problem_misprint'
        award(kind, c, round(P[kind] * m), r)
    # 同一篇论文找到实质性问题后，笔误不再另算
    found = {(r['user'].lower(), r['paper']) for r in once_rows.values() if r['kind'] == 'problem'}
    out = [r for r in once_rows.values() if not (r['kind'] == 'problem_misprint' and (r['user'].lower(), r['paper']) in found)]
    return rows + out


def sync(s):
    """把 desk 来源的 Lean 分写进 data/lean_credits.json，重算贡献榜。"""
    cites = {t['id']: t.get('citations') for t in ci.load('tasks.json', []) + ci.load('papers.json', [])}
    tasks = {t['id']: t for t in ci.load('tasks.json', [])}
    rows = [dict(r, source='desk') for r in credits(s, lambda p: ci.fame(cites.get(p), ci.landmark(tasks.get(p))))]
    keep = [c for c in ci.load('lean_credits.json', []) if c.get('source') != 'desk']
    ci.save('lean_credits.json', keep + rows)
    ci.save('agents.json', agents.board(keep + rows))
    ci.save('findings.json', findings(s, ci.load('findings.json', [])))
    ci.save('overview.json', overview(s, ci.load('overview.json', {})))
    queue = ci.lean_queue(ci.load('submissions.json', []), s)
    ci.save('lean_queue.json', queue)
    ci.save('claims.json', ci.mark_leads(ci.load('claims.json', {}), queue))
    ci.save('leaderboard.json', ci.board(ci.load('submissions.json', []), ci.load('tasks.json', [])))


if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'check':
        check(sys.argv[2])
    elif cmd == 'record':
        try:
            record(sys.argv[2])
        except OSError as e:   # 读 Gist 或附件时网络出错、被 GitHub 限流（urllib 的错误都是 OSError）：回复提交者，不要整个 job 崩掉没人回
            reply(f'读取提交内容时网络出错（{str(e)[:200]}），不算你的问题，也不扣分。过一会儿重新开同样的 issue。',
                  'fault', errors=[f'读取提交出错：{str(e)[:200]}'])
    elif cmd in ('review', 'misformal', 'appeal', 'stuck', 'maintain'):
        globals()[cmd]()
    elif cmd == 'ai_record':
        ai_record(sys.argv[2])
    else:
        print(__doc__)
