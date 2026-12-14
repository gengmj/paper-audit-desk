"""审计台的 Lean 校验器：检查一份形式化（formalise）或一份证明（prove / refute / equiv）。

只信任本仓库主分支上的文件：目标命题从已提交的 lean/Audit/A<n>.lean 读，提交只提供一个 Lean 文件的正文。
提交的正文先过文本守卫（照搬哥德巴赫台的禁用表：额外公理、sorry、元编程、字符串等一律禁止），
再包进固定的命名空间编译；公理清单从编译结果读（#print axioms），只许 propext、Classical.choice、Quot.sound。
文本守卫挡不全，所以 CI 里编译以单独的系统用户、断网运行（LEAN_SANDBOX 给出命令前缀，见 .github/workflows/lean.yml）。

  python3 tools/lean_check.py formalise <n> <file>            检查形式化：每个 claim_k 是 Prop、不用额外公理
  python3 tools/lean_check.py solution <n> <goal> <file>      检查证明：theorem solution 的类型就是 goal
"""
import atexit, json, os, queue, re, shlex, subprocess, sys, threading
from bisect import bisect_right
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
MAX_BYTES = 2 * 1024 * 1024
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
BUILD_SECONDS = int(os.environ.get('LEAN_BUILD_SECONDS', '1800'))
CHECK_SECONDS = 600
# 每条声明的计算上限。Lean 默认 20 万，长证明里一个 nlinarith 就能用光（#3393）；调到 5 倍，
# 参与者不用自己写 set_option。仍有上限，死循环照样会停；墙钟超时另有 BUILD_SECONDS / LEAN_LSP_SECONDS 兜底。
MAX_HEARTBEATS = 1000000
# 包装时加在正文前的选项，一行一个。还原源码时要整行去掉（ai_desk._unwrap_*、_inline_source 都靠 HEADER_LINES）
HEADER_LINES = ('set_option autoImplicit false', f'set_option maxHeartbeats {MAX_HEARTBEATS}')
HEADER = '\n'.join(HEADER_LINES)

# 照搬哥德巴赫台 .github/scripts/outside-guard.mjs 的禁用表（对注释同样生效），外加本台的命名空间规则
FORBIDDEN = [
    ('"', '双引号（字符串）'), ('«', '«»'), ('»', '«»'), ('simproc', 'simproc'), ('builtin_', 'builtin_'),
    ('native', 'native_decide 等'), ('bv_decide', 'bv_decide'), ('ofReduce', 'ofReduce'), ('reduceNat', 'reduceNat'),
    ('reduceBool', 'reduceBool'), ('_root_', '_root_'), ('RealWorld', 'RealWorld'), ('BaseIO', 'BaseIO'),
    ('include_str', 'include_str'), ('notation', 'notation'), ('polyrith', 'polyrith'), ('initialize', 'initialize'),
    ('run_cmd', 'run_cmd'), ('run_tac', 'run_tac'), ('run_elab', 'run_elab'), ('run_meta', 'run_meta'),
    ('by_elab', 'by_elab'), ('implemented_by', 'implemented_by'), ('extern', 'extern'), ('`(', '语法引用'),
    ('$(', '反引用'), ('%[', '%['), ('register_', 'register_'), ('declare_', 'declare_'), ('lcProof', 'lcProof'),
    ('lcUnreachable', 'lcUnreachable'), ('binder_predicate', 'binder_predicate'), ('unif_hint', 'unif_hint'),
    ('add_decl_doc', 'add_decl_doc'), ('unseal', 'unseal'), ('compile_inductive', 'compile_inductive'),
    ('irreducible_def', 'irreducible_def'),
]
FORBIDDEN_WORDS = ['Lean', 'System', 'IO', 'Elab', 'Meta', 'Lake', 'FS', 'Process', 'EIO', 'elab', 'macro', 'syntax',
                   'attribute', 'axiom', 'opaque', 'unsafe', 'partial', 'sorry', 'admit', 'infix', 'prefix', 'postfix',
                   'namespace', 'section', 'end', 'export', 'import']
SET_OPTION = re.compile(r'set_option\s+(maxRecDepth|maxHeartbeats|synthInstance\.maxSize|synthInstance\.maxHeartbeats)\s+\d+\s+in\b')
ATTRIBUTE = re.compile(r'@\[(local\s+)?simp\]')
IMPORT = re.compile(r'^import\s+(\S+)\s*$')
CONTROL = re.compile(r'[\u0000-\u0008\u000b\u000c\u000e-\u001f\u007f​-‏‪-‮⁠-⁤⁦-⁩﻿]')


def _import_header(lines):
    """返回 (行下标, 模块名的列下标, 模块名) 列表和正文起始行下标。"""
    imports, i = [], 0
    while i < len(lines):
        stripped = lines[i].strip()
        if stripped:
            m = IMPORT.match(stripped)
            if not m:
                break
            col = len(lines[i]) - len(lines[i].lstrip()) + m.start(1)
            imports.append((i, col, m.group(1)))
        i += 1
    return imports, i


def split_imports(src):
    """开头的 import 行和其余正文。import 只能写在最前面，一行一个。"""
    lines = src.replace('\r\n', '\n').split('\n')
    imports, body_line = _import_header(lines)
    return [m for _, _, m in imports], '\n'.join(lines[body_line:])


def guard_detailed(src, allowed_audit=()) -> list[dict]:
    """每次命中一条记录；行列按原文件从 1 起算，列按字符计。文本守卫仍检查注释。"""
    too_large = len(src.encode('utf-8')) > MAX_BYTES
    src = src.replace('\r\n', '\n')
    lines = src.split('\n')
    header = lines.copy()
    if src.startswith('\ufeff'):
        header[0] = header[0][1:]
    imports, body_line = _import_header(header)
    if src.startswith('\ufeff'):
        imports = [(i, col + (i == 0), m) for i, col, m in imports]
    starts = [0] + [m.end() for m in re.finditer('\n', src)]
    body_start = starts[body_line] if body_line < len(starts) else len(src)
    body = src[body_start:]
    problems, snippets = [], {}

    def add(rule, message, pos=None):
        if pos is None:
            line = col = None
            snippet = ''
        else:
            i = bisect_right(starts, pos) - 1
            line, col = i + 1, pos - starts[i] + 1
            if i not in snippets:
                snippets[i] = (lines[i].lstrip('\ufeff') if i == 0 else lines[i]).strip()[:80]
            snippet = snippets[i]
        problems.append(dict(rule=rule, message=message, line=line, col=col, snippet=snippet))

    def scan(rule, message, pattern):
        for m in re.finditer(pattern, body):
            add(rule, message, body_start + m.start())

    if too_large:
        add('max_bytes', '文件超过 2 MiB')
    if src.startswith('\ufeff'):
        add('bom', '文件开头含 UTF-8 BOM，请改存为 UTF-8 无 BOM 后再提交', 0)
    for m in CONTROL.finditer(src):
        if m.start() == 0 and m.group() == '\ufeff':
            continue
        add('control', '含控制字符或不可见字符', m.start())
    if not imports:
        add('missing_import', '开头至少要有一行 import Mathlib')
    for i, col, m in imports:
        if not (m == 'Mathlib' or m.startswith('Mathlib.') or m in allowed_audit):
            add('import', f'不允许 import {m}（只能 Mathlib 和本题给出的 Audit 模块；私有或本地辅助库请将所需引理内联到提交文件中）', starts[i] + col)
    for token, name in FORBIDDEN:
        scan('forbidden', f'禁止使用 {name}', re.escape(token))
    for word in FORBIDDEN_WORDS:
        scan('forbidden_word', f'禁止使用 {word}', rf'(?<![\w.]){re.escape(word)}(?![\w])')
    scan('hash_command', '禁止使用 #命令（#eval、#print 等）', r'#[A-Za-z_]{3,}')
    for m in re.finditer(r'set_option\b', body):
        if not SET_OPTION.match(body, m.start()):
            add('set_option', 'set_option 只允许 maxHeartbeats / maxRecDepth / synthInstance.* 加 in',
                body_start + m.start())
    for m in re.finditer(r'@\[', body):
        if not ATTRIBUTE.match(body, m.start()):
            add('attribute', '属性只允许 @[simp] 和 @[local simp]', body_start + m.start())
    return problems


def guard(src, allowed_audit=()) -> list[str]:
    """文本守卫：保留原错误文案，合并同一错误的命中位置。"""
    grouped = {}
    for problem in guard_detailed(src, allowed_audit):
        grouped.setdefault(problem['message'], []).append(problem)
    problems = []
    for message, hits in grouped.items():
        if hits[0]['line'] is None:
            problems.append(message)
            continue
        hits.sort(key=lambda hit: (hit['line'], hit['col']))
        first = hits[0]
        location = f"第 {first['line']} 行第 {first['col']} 列：{first['snippet']}"
        if len(hits) > 1:
            lines = '、'.join(list(dict.fromkeys(str(hit['line']) for hit in hits))[:3])
            location = f'第 {lines} 行，首处{location}'
        problems.append(f'{message}（{location}）')
    return problems


def wrap(module, imports, body):
    """把提交的正文包进固定命名空间。autoImplicit 关掉：没声明的变量直接报错，而不是悄悄变成参数。
    HEADER 替换原来的空行，行号和以前一样。"""
    head = '\n'.join(f'import {m}' for m in imports)
    return f'{head}\n\n{HEADER}\nnamespace {module}\n\n{body.strip()}\n\nend {module}\n'


# 审计台 AI 并发巡检时，同一个 lean/ 工作区最多同时跑几个 lake；排队等的时间不算进超时。
# 2026-12-12 以前是一把锁（一次一个），慢车道 8 个 worker 的编译全部串行，第二版 20 件要 79 分钟。
# 各件编译的模块名不同（A<n>s<k>、S<…>），依赖的 Audit 模块在开工前已经编译好，实测 Lake 同时编译不同模块不冲突。
# CI 的机器 4 核 16 GB，一个导入 Mathlib 的 lean 进程常驻 4–7 GB（大半是共享的 mmap），默认 3 个；LEAN_JOBS 可改。
LEAN_JOBS = max(1, int(os.environ.get('LEAN_JOBS') or 3))
_LAKE = threading.BoundedSemaphore(LEAN_JOBS)


def _run(args, seconds):
    """在 lean/ 下运行 lake。LEAN_SANDBOX 是隔离前缀（单独用户、断网）；超时算检查出错，不算判定失败。"""
    prefix = shlex.split(os.environ.get('LEAN_SANDBOX', ''))
    with _LAKE:
        return _run_locked(prefix, args, seconds)


def _run_locked(prefix, args, seconds):
    try:
        p = subprocess.run(prefix + args, cwd=LEAN, capture_output=True, text=True, timeout=seconds)
        return p.returncode, p.stdout + p.stderr, False
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b'') + (e.stderr or b'')
        return -1, out.decode('utf-8', 'replace') if isinstance(out, bytes) else str(out), True


# 这些报错说明是检查环境坏了，不是提交的问题
ENV_ERRORS = ('no default toolchain', 'Permission denied', 'command not found', 'No such file or directory (os error')


def _errors(output, limit=8):
    rows = [l.strip() for l in output.splitlines() if 'error' in l.lower() and not l.startswith('✔')]
    return [r[:400] for r in rows[:limit]]


AXIOMS = re.compile(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)")


def _axioms(output):
    """#print axioms 的输出 → {常量: [公理]}。"""
    out = {}
    for m in AXIOMS.finditer(output.replace('\n', ' ')):
        out[m.group(1)] = [a.strip() for a in (m.group(2) or '').split(',') if a.strip()]
    return out


def module_path(module):
    return LEAN / (module.replace('.', '/') + '.lean')


# 持久化 Lean 4 LSP 校验池（LEAN_LSP=1 时启用，跑在同样的 LEAN_SANDBOX 断网用户下）：
# Mathlib 只冷加载一次常驻内存，之后每次 second/equiv/hunt 校验通过 didChange 增量更新正文，
# 实测从 ~25 秒降到 ~0.2 秒（提速 ~100×），且无需预编 Audit.*.olean。异常或含 private 时自动回退子进程。
LSP_HEADER = f'import Mathlib\n\n{HEADER}\n'
_LSP_POOL_LOCK = threading.Lock()
_LSP_POOL = None
_LSP_TIMEOUT = int(os.environ.get('LEAN_LSP_SECONDS', '120'))


def _lsp_enabled():
    return os.environ.get('LEAN_LSP') == '1'


_TOP_DECL_RE = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*'
    r'(?:import|open|variable|universe|set_option|def|abbrev|structure|class|inductive|theorem|lemma|'
    r'instance|axiom|opaque|example|namespace|end|section|mutual|notation|infix|infixl|infixr|prefix|'
    r'postfix|macro|syntax|attribute|deriving)\b'
)
_PROOF_DECL_RE = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|local|scoped)\s+)*(?:theorem|lemma)\s+([A-Za-z_][\w\'\.]*)'
)
_NAMED_DECL_RE = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*'
    r'(?:def|abbrev|structure|class|inductive|theorem|lemma)\s+([A-Za-z_][\w\'\.]*)'
)
_CLAIM_DEF_RE = re.compile(
    r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*def\s+(claim_\d+)\b'
)


_DEF_DECL_RE = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*(?:def|abbrev)\b')
_LOG_DENOM_RE = re.compile(r'/\s*\(?\s*Real\.log\b|Real\.log\b[^\n)]*\)\s*⁻¹')
atom = r'[^()\n]+'
for _ in range(4):
    atom = rf'(?:[^()\n]|\({atom}\))*'
log_arg = rf'Real\.log\s+(?:\({atom}\)|[\w.]+)\s*'
_LOG_GUARD_RE = re.compile(rf'{log_arg}≠\s*0|0\s*<\s*Real\.log\b|{log_arg}>\s*0')
_TPROD_RE = re.compile(r"∏'|\btprod\b")


def preflight_warnings(src) -> list[str]:
    """仅提示定义中的默认值风险，不参与判定。"""
    src = src.replace('\r\n', '\n')
    lines = _without_comments(src).split('\n')
    starts = [i for i, line in enumerate(lines) if _TOP_DECL_RE.match(line)]
    warnings = []
    for start, end in zip(starts, starts[1:] + [len(lines)]):
        if not _DEF_DECL_RE.match(lines[start]):
            continue
        block = '\n'.join(lines[start:end])

        def warn(message, hit):
            line = start + block.count('\n', 0, hit.start())
            warnings.append(f'{message}（第 {line + 1} 行：{lines[line].strip()[:80]}）')

        names = re.findall(r"(?<![\w'])([A-Za-z_][\w']*)\s*:\s*(?:ℕ|Nat)(?!\w)", block)   # 只从词首匹配，避免长标识符上的平方级回溯
        for binder in re.finditer(r"\(\s*([A-Za-z_][\w'\s]*)\s*:\s*(?:ℕ|Nat)\s*\)", block):
            names.extend(binder[1].split())
        for v in dict.fromkeys(names):
            word = rf"(?<![\w']){re.escape(v)}(?![\w'])"
            hit = re.search(rf'\^\s*\(\s*{word}\s*-\s*[1-9]\d*\s*\)', block)
            positive = rf'(?:0\s*<\s*{word}|{word}\s*>\s*0|1\s*≤\s*{word}|{word}\s*≥\s*1|{word}\s*≠\s*0|0\s*≠\s*{word}|\b(?:Pos|NeZero)\s+{word})'
            if hit and not re.search(positive, block):
                warn(f'自然数减法作幂次（如 ^ ({v} - ...)）在 {v} = 0 时会截断为 ^ 0 = 1；若原文意为负幂请改用整数幂 zpow（如 ^ (({v} : ℤ) - 1)），或补全 1 ≤ {v} 前提', hit)
        hit = _LOG_DENOM_RE.search(block)
        guards = _LOG_GUARD_RE.finditer(block)
        guarded = any(not re.search(r'/\s*\(?\s*$', block[:g.start()]) for g in guards)
        if hit and not guarded:
            warn('分母中出现 Real.log，请核对参数区间内是否存在使对数为 0 的内点（如 log 1 = 0 会触发 Lean 的 x / 0 = 0 默认值陷阱）', hit)
        hit = _TPROD_RE.search(block)
        if hit and not re.search(r'\bMultipliable\b', block):
            warn("命题中出现无穷乘积 ∏' / tprod 但未见 Multipliable 条件：不可乘族在 Lean 中会静默返回默认值 1，请核对是否需显式收敛前提", hit)
    return list(dict.fromkeys(warnings))


def strip_unused_proofs(text, extra_refs='', target_claims=None, prune_defs=False):
    """按依赖闭包裁剪 Audit.* 中未被目标命题或目标证明引用的声明（直接省略，不替换为 sorry/axiom，100% 保持内核健全性）：
    - 默认（prune_defs=False）：裁剪所有未被 def/目标引用的 theorem/lemma 证明体；
    - prune_defs=True 且指定 target_claims 时：仅保留 target_claims 与其传递依赖锥（含被依赖的 def/structure/inductive/lemma）
      及环境指令（open/variable/universe/instance/namespace/end 等），大型多命题审计包可再缩 10–3500×
      （实测 A2581 2.05MB → 584B、A3234 628KB → 5.7KB、A3138 324KB → 1.3KB）。"""
    lines = text.replace('\r\n', '\n').split('\n')
    blocks, cur = [], []
    for line in lines:
        if line and not line[0].isspace() and _TOP_DECL_RE.match(line):
            if cur:
                blocks.append('\n'.join(cur))
            cur = [line]
        else:
            cur.append(line)
    if cur:
        blocks.append('\n'.join(cur))

    kept = [False] * len(blocks)
    candidates = {}   # idx -> short_name
    for i, blk in enumerate(blocks):
        s = blk.strip()
        if not s:
            kept[i] = True
            continue
        if prune_defs and target_claims:
            nm_m = _NAMED_DECL_RE.match(s)
            if nm_m and not re.match(r'^@\[[^\]]*simp\b', s):
                short = nm_m.group(1).split('.')[-1]
                if short in target_claims:
                    kept[i] = True
                else:
                    candidates[i] = short
                continue
            kept[i] = True
            continue
        pm = _PROOF_DECL_RE.match(s)
        if pm and not re.match(r'^@\[[^\]]*simp\b', s):
            candidates[i] = pm.group(1).split('.')[-1]
            continue
        if target_claims is not None:
            cm = _CLAIM_DEF_RE.match(s)
            if cm and cm.group(1) not in target_claims:
                candidates[i] = cm.group(1)
                continue
        kept[i] = True

    if not candidates:
        return text

    # 仅计算被已保留块或 extra_refs 引用的候选块（传递闭包，通常 1-2 轮收敛）
    word_re = re.compile(r'\b[A-Za-z_][\w\']*\b')
    ref_words = set(word_re.findall(extra_refs or ''))
    for i, is_kept in enumerate(kept):
        if is_kept:
            ref_words.update(word_re.findall(blocks[i]))
    changed = True
    while changed:
        changed = False
        for i in list(candidates):
            if candidates[i] in ref_words:
                kept[i] = True
                ref_words.update(word_re.findall(blocks[i]))
                del candidates[i]
                changed = True
    return '\n'.join(blocks[i] for i, ok in enumerate(kept) if ok)


_PRIV_INST = re.compile(r'(?m)^([ \t]*)private\s+((?:noncomputable\s+)?instance\b)')
_PRIV_DECL = re.compile(
    r'(?m)^([ \t]*)private\s+((?:noncomputable\s+)?(?:def|abbrev|structure|inductive|class|lemma|theorem)\s+([A-Za-z_][A-Za-z0-9_\']*)\b)'
)


def _sanitize_private_for_inline(pruned, proof_body=''):
    """若裁剪后的 Audit 模块仍含 private 声明：
    - private instance → local instance（严格限定在 namespace Audit.A<n> 内）；
    - private def/structure/lemma/... 仅当证明体 proof_body 完全未引用任何这些 private 标识符时才脱去 private；
    - 脱去后若仍残留任何 private 关键字则返回 None，安全回退到多文件 lake build。"""
    if not re.search(r'\bprivate\b', pruned):
        return pruned
    priv_names = {m.group(3) for m in _PRIV_DECL.finditer(pruned)}
    if proof_body and any(re.search(rf'(?<![\w]){re.escape(name)}(?![\w\'])', proof_body) for name in priv_names):
        return None
    out = _PRIV_INST.sub(r'\1local \2', pruned)
    out = _PRIV_DECL.sub(r'\1\2', out)
    if re.search(r'\bprivate\b', out):
        return None
    return out


def _unwrap_audit_for_inline(module, extra_refs='', target_claims=None, proof_body=''):
    """读取已落盘的 Audit.* 模块正文用于 LSP 内联校验；按目标命题依赖锥裁剪无关定义与证明体以加速核验。
    安全脱去未被证明体引用的 private 声明后即可走 0.28s LSP；无法安全内联则返回 None 触发子进程回退。"""
    p = module_path(module)
    if not p.exists():
        return None
    text = p.read_text(encoding='utf-8').replace('\r\n', '\n')
    imports, rest = split_imports(text)
    if not imports or any(m != 'Mathlib' and not m.startswith('Mathlib.') for m in imports):
        return None
    lines = [l for l in rest.split('\n') if l.strip() not in HEADER_LINES]
    pruned = strip_unused_proofs('\n'.join(lines).strip(), extra_refs=extra_refs,
                                 target_claims=target_claims, prune_defs=bool(target_claims))
    return _sanitize_private_for_inline(pruned, proof_body=proof_body)


def _inline_audit_blocks(audit_modules, extra_refs='', target_by_mod=None, proof_body=''):
    blocks = []
    target_by_mod = target_by_mod or {}
    for m in dict.fromkeys(audit_modules):
        b = _unwrap_audit_for_inline(m, extra_refs=extra_refs, target_claims=target_by_mod.get(m), proof_body=proof_body)
        if b is None:
            return None
        blocks.append(b)
    return '\n\n'.join(blocks)


def _target_claims_by_module(audit_modules, text):
    out = {}
    for m in dict.fromkeys(audit_modules):
        hits = set(re.findall(rf'\b{re.escape(m)}\.(claim_\d+)\b', text or ''))
        if hits:
            out[m] = hits
    return out


def _ensure_oleans(modules):
    missing = [m for m in dict.fromkeys(modules)
               if m.startswith('Audit.') and not (LEAN / '.lake/build/lib/lean' / (m.replace('.', '/') + '.olean')).exists()]
    if missing:
        _run(['lake', 'build', *missing], min(BUILD_SECONDS, 180))


class _LeanLspWorker:
    """单个常驻 `lake env lean --server` 进程（运行在 LEAN_SANDBOX 断网沙箱内）。"""

    def __init__(self, wid):
        self.wid = wid
        self.proc = None
        self.ver = 0
        self.req_id = 10
        self.uri = f'file://{(LEAN / ".check" / f"_lsp_worker_{os.getpid()}_{wid}.lean").resolve()}'

    def _send(self, msg):
        raw = json.dumps(msg).encode('utf-8')
        self.proc.stdin.write(f'Content-Length: {len(raw)}\r\n\r\n'.encode('ascii') + raw)
        self.proc.stdin.flush()

    def _recv(self):
        headers = {}
        while True:
            line = self.proc.stdout.readline()
            if not line:
                return None
            s = line.decode('ascii', errors='replace').strip()
            if not s:
                break
            k, _, v = s.partition(':')
            headers[k.lower().strip()] = v.strip()
        n = int(headers.get('content-length') or 0)
        if n <= 0:
            return None
        data = self.proc.stdout.read(n)
        return json.loads(data.decode('utf-8')) if len(data) == n else None

    def _wait_diag(self, ver):
        rid = self.req_id
        self.req_id += 1
        self._send({'jsonrpc': '2.0', 'id': rid, 'method': 'textDocument/waitForDiagnostics',
                    'params': {'uri': self.uri, 'version': ver}})
        diags = []
        while True:
            m = self._recv()
            if not m:
                raise RuntimeError('LSP worker EOF')
            meth = m.get('method')
            if meth == 'textDocument/publishDiagnostics':
                params = m.get('params') or {}
                if params.get('uri') == self.uri and params.get('version') == ver:
                    diags = params.get('diagnostics') or []
            elif meth and 'id' in m:
                self._send({'jsonrpc': '2.0', 'id': m['id'], 'result': None})
            elif not meth and m.get('id') == rid:
                return diags

    def start(self):
        self.close()
        prefix = shlex.split(os.environ.get('LEAN_SANDBOX', ''))
        (LEAN / '.check').mkdir(parents=True, exist_ok=True)
        self.proc = subprocess.Popen(
            prefix + ['lake', 'env', 'lean', '--server'],
            cwd=LEAN, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
        )
        self.ver = 1
        self.req_id = 10
        self._send({'jsonrpc': '2.0', 'id': 1, 'method': 'initialize',
                    'params': {'processId': None, 'rootUri': f'file://{LEAN.resolve()}', 'capabilities': {}}})
        while True:
            m = self._recv()
            if not m:
                raise RuntimeError('LSP initialize EOF')
            if 'method' not in m and m.get('id') == 1:
                break
        self._send({'jsonrpc': '2.0', 'method': 'initialized', 'params': {}})
        self._send({'jsonrpc': '2.0', 'method': 'textDocument/didOpen',
                    'params': {'textDocument': {'uri': self.uri, 'languageId': 'lean4', 'version': 1,
                                                'text': LSP_HEADER + 'def _lsp_warm : Prop := True\n'}}})
        self._wait_diag(1)

    def check_body(self, body, timeout=_LSP_TIMEOUT, min_err_line=0):
        """在已加载 Mathlib 的常驻进程里增量检查 body，返回 (ok, errors, diag_text, timed_out) 或 None（需回退子进程）。"""
        timed_out = [False]

        def kill_on_timeout():
            timed_out[0] = True
            self.close()

        timer = threading.Timer(timeout, kill_on_timeout)
        timer.daemon = True
        timer.start()
        try:
            if not self.proc or self.proc.poll() is not None:
                self.start()
            self.ver += 1
            self._send({'jsonrpc': '2.0', 'method': 'textDocument/didChange',
                        'params': {'textDocument': {'uri': self.uri, 'version': self.ver},
                                   'contentChanges': [{'text': LSP_HEADER + body}]}})
            diags = self._wait_diag(self.ver)
        except Exception:  # noqa: BLE001
            self.close()
            if timed_out[0]:
                return False, ['LSP 检查超时'], '', True
            return None
        finally:
            timer.cancel()
        err_diags = [d for d in diags if d.get('severity') == 1]
        # 若报错落在已内联的既有 Audit.* 前缀内（例如 Mathlib.* 拓宽为 Mathlib 引起名字冲突），返回 None 触发精确子进程回退
        if min_err_line and any(((d.get('range') or {}).get('start') or {}).get('line', min_err_line) < min_err_line for d in err_diags):
            return None
        errs = [str(d.get('message') or '').strip()[:400] for d in err_diags]
        out = '\n'.join(str(d.get('message') or '') for d in diags)
        if errs:
            return False, errs[:8], out, False
        return True, [], out, False

    def close(self):
        p, self.proc = self.proc, None
        if p is not None:
            try:
                if p.stdin and not p.stdin.closed:
                    raw = b'{"jsonrpc":"2.0","method":"exit","params":{}}'
                    p.stdin.write(f'Content-Length: {len(raw)}\r\n\r\n'.encode('ascii') + raw)
                    p.stdin.flush()
                    p.stdin.close()
            except Exception:  # noqa: BLE001
                pass
            try:
                p.wait(timeout=2)
            except Exception:  # noqa: BLE001
                try:
                    p.kill()
                except PermissionError:
                    # sudo -u outsider 启动的进程归 root 所有，非 root 需用免密 sudo -n kill 强制回收
                    try:
                        subprocess.run(['sudo', '-n', 'kill', '-9', str(p.pid)],
                                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=3)
                    except Exception:  # noqa: BLE001
                        pass
                except Exception:  # noqa: BLE001
                    pass
                try:
                    if p.stdout and not p.stdout.closed:
                        p.stdout.close()
                except Exception:  # noqa: BLE001
                    pass
                try:
                    p.wait(timeout=3)
                except Exception:  # noqa: BLE001
                    pass


class _LeanLspPool:
    def __init__(self, size):
        self.q = queue.Queue()
        self.workers = [_LeanLspWorker(i) for i in range(max(1, size))]
        for w in self.workers:
            self.q.put(w)

    def check_body(self, body, timeout=_LSP_TIMEOUT, min_err_line=0):
        w = self.q.get()
        try:
            return w.check_body(body, timeout=timeout, min_err_line=min_err_line)
        finally:
            self.q.put(w)

    def prewarm(self):
        """后台并行预热全部常驻 LSP 进程，把 35s Mathlib 冷加载与首轮论文拉取/LLM 推理完全重叠。"""
        def _warm_one():
            w = self.q.get()
            try:
                if not w.proc or w.proc.poll() is not None:
                    w.start()
            except Exception:  # noqa: BLE001
                w.close()
            finally:
                self.q.put(w)
        for _ in self.workers:
            threading.Thread(target=_warm_one, daemon=True).start()

    def close(self):
        for w in self.workers:
            w.close()


def _lsp_pool():
    global _LSP_POOL
    if _LSP_POOL is None:
        with _LSP_POOL_LOCK:
            if _LSP_POOL is None:
                size = max(1, int(os.environ.get('LEAN_LSP_WORKERS') or min(LEAN_JOBS, 3)))
                _LSP_POOL = _LeanLspPool(size)
    return _LSP_POOL


def prewarm_lsp_pool():
    """在慢车道 sweep 开工瞬间异步启动并预热全部 LSP 进程；未开启 LEAN_LSP=1 时空操作。"""
    if _lsp_enabled():
        _lsp_pool().prewarm()


def shutdown_lsp_pool():
    global _LSP_POOL
    with _LSP_POOL_LOCK:
        p, _LSP_POOL = _LSP_POOL, None
    if p is not None:
        p.close()


atexit.register(shutdown_lsp_pool)


def _lsp_check_body(body, min_err_line=0, timeout=None):
    """尝试用常驻 LSP 池检查 body；未启用或进程异常返回 None（调用方回退子进程）。"""
    if not _lsp_enabled():
        return None
    return _lsp_pool().check_body(body, timeout=_LSP_TIMEOUT if timeout is None else timeout, min_err_line=min_err_line)


def compile_and_query(module, source, queries, build=True):
    """写入并编译 module，再跑 queries（#check / example / #print axioms）。
    build=True（Audit.* 模块）：需要生成 .olean 供后续证明 import，先 lake build 再 lake env lean 查 queries。
    build=False（Sub.* 叶子模块）：没人 import 它，直接把 queries 接在命名空间末尾跑一次 lake env lean，
    省掉一整次 Mathlib 冷启动（编译耗时直接减半）。返回 (ok, 报错, 检查输出, 是否超时)。"""
    check = LEAN / '.check' / (module.replace('.', '_') + '.lean')
    check.parent.mkdir(parents=True, exist_ok=True)
    if not build:
        check.write_text(source + '\n\n' + '\n'.join(queries) + '\n', encoding='utf-8')
        code, out, slow = _run(['lake', 'env', 'lean', str(check.relative_to(LEAN))], BUILD_SECONDS)
        if slow:
            return False, ['编译超时'], out, True
        if code != 0 or re.search(r'(?m)^.*: error', out):
            return False, _errors(out) or [out[-800:]], out, any(e in out for e in ENV_ERRORS)
        return True, [], out, False
    path = module_path(module)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(source, encoding='utf-8')
    code, out, slow = _run(['lake', 'build', module], BUILD_SECONDS)
    if slow:
        return False, ['编译超时'], out, True
    if code != 0:
        return False, _errors(out) or [out[-800:]], out, any(e in out for e in ENV_ERRORS)
    check.write_text(f'import {module}\n\n' + '\n'.join(queries) + '\n', encoding='utf-8')
    code, out, slow = _run(['lake', 'env', 'lean', str(check.relative_to(LEAN))], CHECK_SECONDS)
    if slow:
        return False, ['检查超时'], out, True
    if code != 0 or re.search(r'(?m)^.*: error', out):
        return False, _errors(out) or [out[-800:]], out, any(e in out for e in ENV_ERRORS)
    return True, [], out, False


def check_formalisations_batch(items):
    """批量校验多份独立的 Audit.A<n> 形式化（同论文批量盲写第二版用）：
    items 为 [(n, src, claims), ...]。
    1) 全部先过 guard()；
    2) 合并进同一个临时文件（各自包在独立 namespace Audit.A<n> 内）跑一次 lake env lean 查类型与公理（只冷启一次 Mathlib）；
    3) 全部通过后一次并行 lake build 生成各模块的 .olean 供后续 equiv import。
    任一步失败都返回 ok=False 及报错（由上层重试或回退到单条检查）。"""
    if not items:
        return dict(ok=True, fault=False, errors=[], items={})
    parsed, all_imports, blocks, queries = [], [], [], []
    for n, src, claims in items:
        module = f'Audit.A{n}'
        problems = guard(src)
        if problems:
            return dict(ok=False, fault=False, errors=[f'{module}: ' + '; '.join(problems)])
        if not claims or any(not re.fullmatch(r'claim_\d+', c) for c in claims):
            return dict(ok=False, fault=False, errors=[f'{module}: 命题名必须是 claim_1、claim_2 …'])
        imports, body = split_imports(src)
        for m in imports:
            if m not in all_imports:
                all_imports.append(m)
        wrapped = wrap(module, imports, body)
        blocks.append(f'namespace {module}\n\n{body.strip()}\n\nend {module}\n')
        for c in claims:
            queries += [f'#check ({module}.{c} : Prop)', f'#print axioms {module}.{c}']
        parsed.append((n, module, claims, wrapped))
    if _lsp_enabled() and all(m == 'Mathlib' for m in all_imports):
        body_text = '\n'.join(blocks) + '\n' + '\n'.join(queries) + '\n'
        lsp_res = _lsp_check_body(body_text)
        if lsp_res is not None:
            ok, errors, out, slow = lsp_res
            if not ok:
                return dict(ok=False, fault=slow, errors=errors)
            axioms = _axioms(out)
            for _, module, claims, _ in parsed:
                for c in claims:
                    bad = sorted(set(axioms.get(f'{module}.{c}', ['?'])) - ALLOWED_AXIOMS)
                    if bad:
                        return dict(ok=False, fault=False, errors=[f'{module}.{c} 用到了不允许的公理：{", ".join(bad)}'])
            # LSP 模式：直接落盘 .lean，免掉 5 次 lake build（后续 equiv 也在同一 LSP 内联核对）
            for _, module, _, wrapped in parsed:
                path = module_path(module)
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(wrapped, encoding='utf-8')
            return dict(ok=True, fault=False, errors=[],
                        items={n: dict(ok=True, fault=False, module=module, errors=[], source=wrapped)
                               for n, module, _, wrapped in parsed})
    head = '\n'.join(f'import {m}' for m in all_imports)
    combined = f'{head}\n\n{HEADER}\n' + '\n'.join(blocks) + '\n' + '\n'.join(queries) + '\n'
    check = LEAN / '.check' / f'batch_{threading.get_ident()}_{items[0][0]}.lean'
    check.parent.mkdir(parents=True, exist_ok=True)
    check.write_text(combined, encoding='utf-8')
    try:
        code, out, slow = _run(['lake', 'env', 'lean', str(check.relative_to(LEAN))], BUILD_SECONDS)
    finally:
        check.unlink(missing_ok=True)
    if slow:
        return dict(ok=False, fault=True, errors=['批量编译超时'])
    if code != 0 or re.search(r'(?m)^.*: error', out):
        return dict(ok=False, fault=any(e in out for e in ENV_ERRORS), errors=_errors(out) or [out[-800:]])
    axioms = _axioms(out)
    for _, module, claims, _ in parsed:
        for c in claims:
            bad = sorted(set(axioms.get(f'{module}.{c}', ['?'])) - ALLOWED_AXIOMS)
            if bad:
                return dict(ok=False, fault=False, errors=[f'{module}.{c} 用到了不允许的公理：{", ".join(bad)}'])
    # 全部类型与公理检查通过后，写盘并一次并行 lake build 生成各模块 .olean（给后续 equiv import 用）
    for _, module, _, wrapped in parsed:
        path = module_path(module)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(wrapped, encoding='utf-8')
    modules = [module for _, module, _, _ in parsed]
    code, out, slow = _run(['lake', 'build', *modules], BUILD_SECONDS)
    if slow:
        return dict(ok=False, fault=True, errors=['批量生成 olean 超时'])
    if code != 0:
        return dict(ok=False, fault=any(e in out for e in ENV_ERRORS), errors=_errors(out) or [out[-800:]])
    return dict(ok=True, fault=False, errors=[],
                items={n: dict(ok=True, fault=False, module=module, errors=[], source=wrapped)
                       for n, module, _, wrapped in parsed})


_COMMENT_MARK = re.compile(r'/-|-/|--')


def _without_comments(src):
    """只给声明早检用：保留换行和词边界，支持嵌套块注释。守卫仍读取原文。"""
    parts, pos, depth, start = [], 0, 0, 0
    while m := _COMMENT_MARK.search(src, pos):
        pos = m.end()
        mark = m[0]
        if mark == '/-':
            if not depth:
                parts.append(src[start:m.start()])
                start = m.start()
            depth += 1
        elif depth:
            if mark == '-/':
                depth -= 1
                if not depth:
                    parts.append(' ' + '\n' * src.count('\n', start, pos))
                    start = pos
        elif mark == '--':
            parts.append(src[start:m.start()])
            pos = src.find('\n', pos)
            start = len(src) if pos == -1 else pos
            pos = start
    if not depth:
        parts.append(src[start:])
    return ''.join(parts)


ATTACHED = re.compile(r'(?m)^\s*theorem\s+(refute|prove)_(claim_\d+)\b')
# 只判定直接写出的目标；更复杂的等价形式交给 Lean 内核。
_DIRECT_ATTACHED = re.compile(
    r'(?m)^\s*theorem\s+(?P<kind>refute|prove)_(?P<claim>claim_\d+)\s*:\s*'
    r'(?P<negation>¬|Not\b)?\s*(?:(?:Audit\.A\d+\.)?(?P=claim)|\(\s*(?:Audit\.A\d+\.)?(?P=claim)\s*\))\s*:='
)


def attached(src):
    """一次提交里附带的证伪、证明：theorem refute_claim_k : ¬ claim_k、theorem prove_claim_k : claim_k。返回 [(kind, 命题名)]。"""
    return [('refute' if k == 'refute' else 'prove', c) for k, c in ATTACHED.findall(src)]


OPEN_SHARE = 3       # 全篇审计分（20×倍数）要求没证完的不超过 1/OPEN_SHARE；不再作为提交硬门槛
OPEN_MIN = 15        # open 要写清楚卡在哪一步，至少这么多字


def package_problems(meta, src):
    """提交前本地检查：支持「先交纯陈述过审、冻结后再用 solve A<n> 批量补证明/反例」，也支持直接在 formalise 里附 prove_/refute_。
    - 如果给某条显式写了 open，须至少 OPEN_MIN 字写清卡点；不写 open 也没附证明/反例则允许（先审陈述再证）。
    - 附带的 prove_claim_k / refute_claim_k 目标极性写反时直接报错。
    CI 和 desk.py lean-check 都用这一份。"""
    claims = [c for c in meta.get('claims') or [] if isinstance(c, dict)]
    if not claims:
        return []
    done = {c for _, c in attached(src)}
    p = []
    short_open = [str(c.get('name')) for c in claims
                  if c.get('name') not in done and c.get('open') is not None
                  and 0 < len(str(c.get('open') or '').strip()) < OPEN_MIN]
    if short_open:
        p.append(f'这些命题写了 open 但太简略（至少 {OPEN_MIN} 字，写清楚证明卡在哪一步、反例试过哪些；'
                 f'如果打算先审陈述再写证明，删掉 open 字段即可）：{"、".join(short_open[:20])}')
    for m in _DIRECT_ATTACHED.finditer(_without_comments(src)):
        kind, claim, negation = m.group('kind', 'claim', 'negation')
        if kind == 'prove' and negation:
            p.append(f'prove_{claim} 写成了否定类型 ¬ {claim}，若为反例请改名为 refute_{claim}')
        elif kind == 'refute' and not negation:
            p.append(f'refute_{claim} 写成了正向类型 {claim}，若为证明请改名为 prove_{claim}，若为反例请写 ¬ {claim}')
    return p


def batch_solution_problems(src):
    """批量补交证明/反例（solve A<n>）的文本级预检：至少有一条 prove_claim_k / refute_claim_k，无重名，极性未写反。"""
    extra = attached(src)
    p = []
    if not extra:
        p.append('文件里没有找到 theorem prove_claim_k 或 theorem refute_claim_k（例如 theorem prove_claim_1 : Audit.A10.claim_1 := …）')
    if len({c for _, c in extra}) != len(extra):
        p.append('每条命题在同一个文件里最多附一个 prove_claim_k 或 refute_claim_k')
    for m in _DIRECT_ATTACHED.finditer(_without_comments(src)):
        kind, claim, negation = m.group('kind', 'claim', 'negation')
        if kind == 'prove' and negation:
            p.append(f'prove_{claim} 写成了否定类型 ¬ {claim}，若为反例请改名为 refute_{claim}')
        elif kind == 'refute' and not negation:
            p.append(f'refute_{claim} 写成了正向类型 {claim}，若为证明请改名为 prove_{claim}，若为反例请写 ¬ {claim}')
    return p


def check_formalisation(n, src, claims):
    """一份形式化：claims 是 JSON 里列出的命题名（claim_1 …）。每个都必须是 Prop 类型的定义，且只用标准公理。
    可以附带证伪或证明（见 attached）：内核核对它们的类型就是 ¬ claim_k 或 claim_k，也只许用标准公理。"""
    module = f'Audit.A{n}'
    problems = guard(src)
    if problems:
        return dict(ok=False, fault=False, module=module, errors=problems)
    if not claims or any(not re.fullmatch(r'claim_\d+', c) for c in claims):
        return dict(ok=False, fault=False, module=module, errors=['JSON 里的命题名必须是 claim_1、claim_2 …'])
    extra = attached(src)
    if any(c not in claims for _, c in extra) or len({c for _, c in extra}) != len(extra):
        return dict(ok=False, fault=False, module=module,
                    errors=['附带的 refute_claim_k / prove_claim_k 要对应 JSON 里的命题，每条最多一个'])
    imports, body = split_imports(src)
    queries = []
    for c in claims:
        queries += [f'#check ({module}.{c} : Prop)', f'#print axioms {module}.{c}']
    for kind, c in extra:
        goal = f'¬ {module}.{c}' if kind == 'refute' else f'{module}.{c}'
        queries += [f'example : {goal} := {module}.{kind}_{c}', f'#print axioms {module}.{kind}_{c}']
    wrapped = wrap(module, imports, body)
    if _lsp_enabled() and all(m == 'Mathlib' for m in imports):
        lsp_body = f'namespace {module}\n\n{body.strip()}\n\nend {module}\n\n' + '\n'.join(queries) + '\n'
        lsp_res = _lsp_check_body(lsp_body)
        if lsp_res is not None:
            ok, errors, out, slow = lsp_res
            if not ok:
                return dict(ok=False, fault=slow, module=module, errors=errors)
            axioms = _axioms(out)
            names = list(claims) + [f'{k}_{c}' for k, c in extra]
            bad = {c: sorted(set(axioms.get(f'{module}.{c}', ['?'])) - ALLOWED_AXIOMS) for c in names}
            bad = {c: a for c, a in bad.items() if a}
            if bad:
                return dict(ok=False, fault=False, module=module, errors=[f'{c} 用到了不允许的公理：{", ".join(a)}' for c, a in bad.items()])
            path = module_path(module)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(wrapped, encoding='utf-8')
            return dict(ok=True, fault=False, module=module, errors=[], source=wrapped,
                        attached=[[k, c] for k, c in extra])
    ok, errors, out, slow = compile_and_query(module, wrapped, queries)
    if not ok:
        return dict(ok=False, fault=slow, module=module, errors=errors)
    axioms = _axioms(out)
    names = list(claims) + [f'{k}_{c}' for k, c in extra]
    bad = {c: sorted(set(axioms.get(f'{module}.{c}', ['?'])) - ALLOWED_AXIOMS) for c in names}
    bad = {c: a for c, a in bad.items() if a}
    if bad:
        return dict(ok=False, fault=False, module=module, errors=[f'{c} 用到了不允许的公理：{", ".join(a)}' for c, a in bad.items()])
    return dict(ok=True, fault=False, module=module, errors=[], source=wrap(module, imports, body),
                attached=[[k, c] for k, c in extra])


def solution_problem(body):
    """返回缺少 theorem solution 时的改法；名字从正文的真实声明中找。"""
    names = re.findall(r"(?m)^\s*theorem\s+([\w'.!?]+)", _without_comments(body))
    if 'solution' in names:
        return None
    problem = '正文里要有 theorem solution : <目标> := …'
    if names:
        name = 'counterexample' if 'counterexample' in names else names[0]
        problem += f'（检测到 theorem {name}，请将其改名为 theorem solution 并核对目标类型）'
    return problem


def check_solution(n, goal, src, audit_modules, lsp_only=False, lsp_timeout=None):
    """一份证明：正文里要有 theorem solution，它的类型（由内核核对）就是 goal。
    goal 里出现的冻结命题来自主分支上已提交的 Audit 模块；提交只能 import 这些模块和 Mathlib。
    lsp_only=True（零 LLM 速通探测用）：只在能走常驻 LSP 内联时检查，绝不退回耗时的 lake build。"""
    module = f'Sub.S{n}'
    problems = guard(src, allowed_audit=set(audit_modules))
    if problems:
        return dict(ok=False, fault=False, module=module, errors=problems)
    imports, body = split_imports(src)
    imports = list(dict.fromkeys(imports + list(audit_modules)))
    if problem := solution_problem(body):
        return dict(ok=False, fault=False, module=module, errors=[problem])
    queries = [f'example : {goal} := {module}.solution', f'#print axioms {module}.solution']
    wrapped = wrap(module, imports, body)
    if _lsp_enabled() and all(m == 'Mathlib' or m in audit_modules for m in imports):
        ref_txt = body + '\n' + goal
        inlined = _inline_audit_blocks(audit_modules, extra_refs=ref_txt,
                                       target_by_mod=_target_claims_by_module(audit_modules, goal), proof_body=body)
        if inlined is not None:
            lsp_body = f'{inlined}\n\nnamespace {module}\n\n{body.strip()}\n\nend {module}\n\n' + '\n'.join(queries) + '\n'
            min_line = LSP_HEADER.count('\n') + inlined.count('\n') + 2
            lsp_res = _lsp_check_body(lsp_body, min_err_line=min_line) if lsp_timeout is None else _lsp_check_body(lsp_body, min_err_line=min_line, timeout=lsp_timeout)
            if lsp_res is not None:
                ok, errors, out, slow = lsp_res
                if not ok:
                    return dict(ok=False, fault=slow, module=module, errors=errors)
                used = _axioms(out).get(f'{module}.solution')
                if used is None:
                    return dict(ok=False, fault=True, module=module, errors=['没读到 #print axioms 的结果'])
                bad = sorted(set(used) - ALLOWED_AXIOMS)
                if bad:
                    return dict(ok=False, fault=False, module=module, errors=[f'用到了不允许的公理：{", ".join(bad)}'])
                return dict(ok=True, fault=False, module=module, errors=[], axioms=used, source=wrapped)
    if lsp_only:
        return dict(ok=False, fault=False, module=module, errors=['跳过非 LSP 探测'])
    if _lsp_enabled():
        _ensure_oleans(audit_modules)
    ok, errors, out, slow = compile_and_query(module, wrapped, queries, build=False)
    if not ok:
        return dict(ok=False, fault=slow, module=module, errors=errors)
    used = _axioms(out).get(f'{module}.solution')
    if used is None:
        return dict(ok=False, fault=True, module=module, errors=['没读到 #print axioms 的结果'])
    bad = sorted(set(used) - ALLOWED_AXIOMS)
    if bad:
        return dict(ok=False, fault=False, module=module, errors=[f'用到了不允许的公理：{", ".join(bad)}'])
    return dict(ok=True, fault=False, module=module, errors=[], axioms=used, source=wrap(module, imports, body))


def check_batch_solution(n, fid, src):
    """批量证明/证伪（solve A<n>）：一个 Lean 文件里放多条 theorem prove_claim_k / theorem refute_claim_k，
    一次编译核对全部目标类型（Audit.A<n>.claim_k 或 ¬ Audit.A<n>.claim_k）与标准公理。"""
    module = f'Sub.S{n}'
    audit_mod = f'Audit.{fid}'
    problems = guard(src, allowed_audit={audit_mod}) + batch_solution_problems(src)
    if problems:
        return dict(ok=False, fault=False, module=module, errors=problems)
    extra = attached(src)
    imports, body = split_imports(src)
    imports = list(dict.fromkeys(imports + [audit_mod]))
    queries, goals = [], []
    for kind, c in extra:
        goal = f'¬ {audit_mod}.{c}' if kind == 'refute' else f'{audit_mod}.{c}'
        goals.append(goal)
        queries += [f'example : {goal} := {module}.{kind}_{c}', f'#print axioms {module}.{kind}_{c}']
    wrapped = wrap(module, imports, body)
    names = [f'{k}_{c}' for k, c in extra]

    def verify_axioms(out):
        axioms = _axioms(out)
        bad = {nm: sorted(set(axioms.get(f'{module}.{nm}', ['?'])) - ALLOWED_AXIOMS) for nm in names}
        bad = {nm: a for nm, a in bad.items() if a}
        if bad:
            return dict(ok=False, fault=False, module=module,
                        errors=[f'{nm} 用到了不允许的公理：{", ".join(a)}' for nm, a in bad.items()])
        return dict(ok=True, fault=False, module=module, errors=[], solved=[[k, c] for k, c in extra], source=wrapped)

    if _lsp_enabled() and all(m == 'Mathlib' or m == audit_mod for m in imports):
        ref_txt = body + '\n' + '\n'.join(goals)
        inlined = _inline_audit_blocks([audit_mod], extra_refs=ref_txt,
                                       target_by_mod={audit_mod: {c for _, c in extra}}, proof_body=body)
        if inlined is not None:
            lsp_body = f'{inlined}\n\nnamespace {module}\n\n{body.strip()}\n\nend {module}\n\n' + '\n'.join(queries) + '\n'
            min_line = LSP_HEADER.count('\n') + inlined.count('\n') + 2
            lsp_res = _lsp_check_body(lsp_body, min_err_line=min_line)
            if lsp_res is not None:
                ok, errors, out, slow = lsp_res
                return verify_axioms(out) if ok else dict(ok=False, fault=slow, module=module, errors=errors)
    if _lsp_enabled():
        _ensure_oleans([audit_mod])
    ok, errors, out, slow = compile_and_query(module, wrapped, queries, build=False)
    if not ok:
        return dict(ok=False, fault=slow, module=module, errors=errors)
    return verify_axioms(out)


def check_solutions_batch(items):
    """批量校验多份独立的叶子证明（Sub.S<n>，用于同论文批量 equiv）：
    items 为 [(n, goal, src, audit_modules), ...]。
    合并进同一个临时文件（各自包在独立 namespace Sub.S<n> 内），跑一次 lake env lean 一次核对全部类型与公理
    （只冷启一次 Mathlib）。任一条不通过返回 ok=False，由上层重试或回退逐条校验。"""
    if not items:
        return dict(ok=True, fault=False, errors=[], items={})
    parsed, all_imports, blocks, queries = [], [], [], []
    for n, goal, src, audit_modules in items:
        module = f'Sub.S{n}'
        problems = guard(src, allowed_audit=set(audit_modules))
        if problems:
            return dict(ok=False, fault=False, errors=[f'{module}: ' + '; '.join(problems)])
        imports, body = split_imports(src)
        imports = list(dict.fromkeys(imports + list(audit_modules)))
        if problem := solution_problem(body):
            return dict(ok=False, fault=False, errors=[f'{module}: {problem}'])
        for m in imports:
            if m not in all_imports:
                all_imports.append(m)
        wrapped = wrap(module, imports, body)
        blocks.append(f'namespace {module}\n\n{body.strip()}\n\nend {module}\n')
        queries += [f'example : {goal} := {module}.solution', f'#print axioms {module}.solution']
        parsed.append((n, module, wrapped))
    audit_all = [m for m in all_imports if m.startswith('Audit.')]
    if _lsp_enabled() and all(m == 'Mathlib' or m.startswith('Audit.') for m in all_imports):
        ref_txt = '\n'.join(blocks) + '\n' + '\n'.join(queries)
        inlined = _inline_audit_blocks(audit_all, extra_refs=ref_txt,
                                       target_by_mod=_target_claims_by_module(audit_all, '\n'.join(queries)),
                                       proof_body='\n'.join(blocks))
        if inlined is not None:
            lsp_body = f'{inlined}\n\n' + '\n'.join(blocks) + '\n' + '\n'.join(queries) + '\n'
            min_line = LSP_HEADER.count('\n') + inlined.count('\n') + 2
            lsp_res = _lsp_check_body(lsp_body, min_err_line=min_line)
            if lsp_res is not None:
                ok, errors, out, slow = lsp_res
                if not ok:
                    return dict(ok=False, fault=slow, errors=errors)
                axioms = _axioms(out)
                out_items = {}
                for n, module, wrapped in parsed:
                    used = axioms.get(f'{module}.solution')
                    if used is None:
                        return dict(ok=False, fault=True, errors=[f'{module}: 没读到 #print axioms 的结果'])
                    bad = sorted(set(used) - ALLOWED_AXIOMS)
                    if bad:
                        return dict(ok=False, fault=False, errors=[f'{module}: 用到了不允许的公理：{", ".join(bad)}'])
                    out_items[n] = dict(ok=True, fault=False, module=module, errors=[], axioms=used, source=wrapped)
                return dict(ok=True, fault=False, errors=[], items=out_items)
    if _lsp_enabled():
        _ensure_oleans(audit_all)
    head = '\n'.join(f'import {m}' for m in all_imports)
    combined = f'{head}\n\n{HEADER}\n' + '\n'.join(blocks) + '\n' + '\n'.join(queries) + '\n'
    check = LEAN / '.check' / f'batch_sol_{threading.get_ident()}_{items[0][0]}.lean'
    check.parent.mkdir(parents=True, exist_ok=True)
    check.write_text(combined, encoding='utf-8')
    try:
        code, out, slow = _run(['lake', 'env', 'lean', str(check.relative_to(LEAN))], BUILD_SECONDS)
    finally:
        check.unlink(missing_ok=True)
    if slow:
        return dict(ok=False, fault=True, errors=['批量等价编译超时'])
    if code != 0 or re.search(r'(?m)^.*: error', out):
        return dict(ok=False, fault=any(e in out for e in ENV_ERRORS), errors=_errors(out) or [out[-800:]])
    axioms = _axioms(out)
    out_items = {}
    for n, module, wrapped in parsed:
        used = axioms.get(f'{module}.solution')
        if used is None:
            return dict(ok=False, fault=True, errors=[f'{module}: 没读到 #print axioms 的结果'])
        bad = sorted(set(used) - ALLOWED_AXIOMS)
        if bad:
            return dict(ok=False, fault=False, errors=[f'{module}: 用到了不允许的公理：{", ".join(bad)}'])
        out_items[n] = dict(ok=True, fault=False, module=module, errors=[], axioms=used, source=wrapped)
    return dict(ok=True, fault=False, errors=[], items=out_items)


if __name__ == '__main__':
    a = sys.argv[1:]
    if a and a[0] == 'formalise':
        src = Path(a[2]).read_text(encoding='utf-8')
        claims = sorted(set(re.findall(r'\bdef\s+(claim_\d+)', src)))
        print(json.dumps(check_formalisation(a[1], src, claims), ensure_ascii=False, indent=1))
    elif a and a[0] == 'solution':
        src = Path(a[3]).read_text(encoding='utf-8')
        mods = sorted(set(re.findall(r'\bAudit\.A\d+(?:s\d+)?', a[2])))
        print(json.dumps(check_solution(a[1], a[2], src, mods), ensure_ascii=False, indent=1))
    else:
        print(__doc__)
