"""审计台的 Lean 校验器：检查一份形式化（formalise）或一份证明（prove / refute / equiv）。

只信任本仓库主分支上的文件：目标命题从已提交的 lean/Audit/A<n>.lean 读，提交只提供一个 Lean 文件的正文。
提交的正文先过文本守卫（照搬哥德巴赫台的禁用表：额外公理、sorry、元编程、字符串等一律禁止），
再包进固定的命名空间编译；公理清单从编译结果读（#print axioms），只许 propext、Classical.choice、Quot.sound。
文本守卫挡不全，所以 CI 里编译以单独的系统用户、断网运行（LEAN_SANDBOX 给出命令前缀，见 .github/workflows/lean.yml）。

  python3 tools/lean_check.py formalise <n> <file>            检查形式化：每个 claim_k 是 Prop、不用额外公理
  python3 tools/lean_check.py solution <n> <goal> <file>      检查证明：theorem solution 的类型就是 goal
"""
import atexit, json, os, queue, re, shlex, subprocess, sys, threading
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
MAX_BYTES = 2 * 1024 * 1024
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
BUILD_SECONDS = int(os.environ.get('LEAN_BUILD_SECONDS', '1800'))
CHECK_SECONDS = 600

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


def split_imports(src):
    """开头的 import 行和其余正文。import 只能写在最前面，一行一个。"""
    lines = src.replace('\r\n', '\n').split('\n')
    imports, i = [], 0
    while i < len(lines) and (not lines[i].strip() or IMPORT.match(lines[i].strip())):
        m = IMPORT.match(lines[i].strip())
        if m:
            imports.append(m.group(1))
        i += 1
    return imports, '\n'.join(lines[i:])


def guard(src, allowed_audit=()):
    """文本守卫：返回问题列表（空 = 通过）。allowed_audit：允许 import 的已冻结形式化模块。"""
    problems = []
    if len(src.encode('utf-8')) > MAX_BYTES:
        problems.append('文件超过 2 MiB')
    if CONTROL.search(src):
        problems.append('含控制字符或不可见字符')
    imports, body = split_imports(src)
    if not imports:
        problems.append('开头至少要有一行 import Mathlib')
    for m in imports:
        if not (m == 'Mathlib' or m.startswith('Mathlib.') or m in allowed_audit):
            problems.append(f'不允许 import {m}（只能 Mathlib 和本题给出的 Audit 模块）')
    for token, name in FORBIDDEN:
        if token in body:
            problems.append(f'禁止使用 {name}')
    for word in FORBIDDEN_WORDS:
        if re.search(rf'(?<![\w.]){re.escape(word)}(?![\w])', body):
            problems.append(f'禁止使用 {word}')
    if re.search(r'#[A-Za-z_]{3,}', body):
        problems.append('禁止使用 #命令（#eval、#print 等）')
    for m in re.finditer(r'set_option\b', body):
        if not SET_OPTION.match(body, m.start()):
            problems.append('set_option 只允许 maxHeartbeats / maxRecDepth / synthInstance.* 加 in')
            break
    for m in re.finditer(r'@\[', body):
        if not ATTRIBUTE.match(body, m.start()):
            problems.append('属性只允许 @[simp] 和 @[local simp]')
            break
    return sorted(set(problems), key=problems.index)


def wrap(module, imports, body):
    """把提交的正文包进固定命名空间。autoImplicit 关掉：没声明的变量直接报错，而不是悄悄变成参数。"""
    head = '\n'.join(f'import {m}' for m in imports)
    return f'{head}\n\nset_option autoImplicit false\n\nnamespace {module}\n\n{body.strip()}\n\nend {module}\n'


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
LSP_HEADER = 'import Mathlib\n\nset_option autoImplicit false\n'
_LSP_POOL_LOCK = threading.Lock()
_LSP_POOL = None
_LSP_TIMEOUT = int(os.environ.get('LEAN_LSP_SECONDS', '120'))


def _lsp_enabled():
    return os.environ.get('LEAN_LSP') == '1'


def _unwrap_audit_for_inline(module):
    """读取已落盘的 Audit.* 模块正文用于 LSP 内联校验；若含 private 或非 Mathlib import 则返回 None 触发子进程回退。"""
    p = module_path(module)
    if not p.exists():
        return None
    text = p.read_text(encoding='utf-8').replace('\r\n', '\n')
    imports, rest = split_imports(text)
    if not imports or any(m != 'Mathlib' and not m.startswith('Mathlib.') for m in imports):
        return None
    if re.search(r'\bprivate\b', rest):
        return None
    lines = [l for l in rest.split('\n') if l.strip() != 'set_option autoImplicit false']
    return '\n'.join(lines).strip()


def _inline_audit_blocks(audit_modules):
    blocks = []
    for m in dict.fromkeys(audit_modules):
        b = _unwrap_audit_for_inline(m)
        if b is None:
            return None
        blocks.append(b)
    return '\n\n'.join(blocks)


def _ensure_oleans(modules):
    missing = [m for m in dict.fromkeys(modules)
               if m.startswith('Audit.') and not (LEAN / '.lake/build/lib/lean' / (m.replace('.', '/') + '.olean')).exists()]
    if missing:
        _run(['lake', 'build', *missing], BUILD_SECONDS)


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

    def close(self):
        for w in self.workers:
            w.close()


def _lsp_pool():
    global _LSP_POOL
    if _LSP_POOL is None:
        with _LSP_POOL_LOCK:
            if _LSP_POOL is None:
                size = max(1, int(os.environ.get('LEAN_LSP_WORKERS') or min(LEAN_JOBS, 2)))
                _LSP_POOL = _LeanLspPool(size)
    return _LSP_POOL


def shutdown_lsp_pool():
    global _LSP_POOL
    with _LSP_POOL_LOCK:
        p, _LSP_POOL = _LSP_POOL, None
    if p is not None:
        p.close()


atexit.register(shutdown_lsp_pool)


def _lsp_check_body(body, min_err_line=0):
    """尝试用常驻 LSP 池检查 body；未启用或进程异常返回 None（调用方回退子进程）。"""
    if not _lsp_enabled():
        return None
    return _lsp_pool().check_body(body, min_err_line=min_err_line)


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
    combined = f'{head}\n\nset_option autoImplicit false\n\n' + '\n'.join(blocks) + '\n' + '\n'.join(queries) + '\n'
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


ATTACHED = re.compile(r'(?m)^\s*theorem\s+(refute|prove)_(claim_\d+)\b')


def attached(src):
    """一次提交里附带的证伪、证明：theorem refute_claim_k : ¬ claim_k、theorem prove_claim_k : claim_k。返回 [(kind, 命题名)]。"""
    return [('refute' if k == 'refute' else 'prove', c) for k, c in ATTACHED.findall(src)]


OPEN_SHARE = 3       # open 的命题最多占全部的 1/OPEN_SHARE
OPEN_MIN = 15        # open 要写清楚卡在哪一步，至少这么多字


def package_problems(meta, src):
    """审计包：每条命题要么在 Lean 里附 prove_claim_k / refute_claim_k，要么在 JSON 里写 open（证不出也找不到反例时卡在哪一步）；
    open 的不超过全部命题的 1/OPEN_SHARE。全部跳过（claims 为空）的不查。CI 和 desk.py lean-check 都用这一份。"""
    claims = [c for c in meta.get('claims') or [] if isinstance(c, dict)]
    if not claims:
        return []
    done = {c for _, c in attached(src)}
    left = [c for c in claims if c.get('name') not in done]
    p = []
    bare = [str(c.get('name')) for c in left if len(str(c.get('open') or '').strip()) < OPEN_MIN]
    if bare:
        p.append(f'这些命题既没附 prove_/refute_，也没在 JSON 里写 open（至少 {OPEN_MIN} 字，写清楚证明卡在哪一步、'
                 f'反例试过哪些）：{"、".join(bare[:20])}。每条都要给出证明、反例，或者写明 open')
    if OPEN_SHARE * len(left) > len(claims):
        p.append(f'没附证明或反例的命题有 {len(left)} 条，超过全部 {len(claims)} 条的 1/{OPEN_SHARE}：'
                 f'多证几条成立、或多找几条反例再交（最多 {len(claims) // OPEN_SHARE} 条可以 open）')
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


def check_solution(n, goal, src, audit_modules):
    """一份证明：正文里要有 theorem solution，它的类型（由内核核对）就是 goal。
    goal 里出现的冻结命题来自主分支上已提交的 Audit 模块；提交只能 import 这些模块和 Mathlib。"""
    module = f'Sub.S{n}'
    problems = guard(src, allowed_audit=set(audit_modules))
    if problems:
        return dict(ok=False, fault=False, module=module, errors=problems)
    imports, body = split_imports(src)
    imports = list(dict.fromkeys(imports + list(audit_modules)))
    if not re.search(r'(?m)^\s*theorem\s+solution\b', body):
        return dict(ok=False, fault=False, module=module, errors=['正文里要有 theorem solution : <目标> := …'])
    queries = [f'example : {goal} := {module}.solution', f'#print axioms {module}.solution']
    wrapped = wrap(module, imports, body)
    if _lsp_enabled() and all(m == 'Mathlib' or m in audit_modules for m in imports):
        inlined = _inline_audit_blocks(audit_modules)
        if inlined is not None:
            lsp_body = f'{inlined}\n\nnamespace {module}\n\n{body.strip()}\n\nend {module}\n\n' + '\n'.join(queries) + '\n'
            min_line = LSP_HEADER.count('\n') + inlined.count('\n') + 2
            lsp_res = _lsp_check_body(lsp_body, min_err_line=min_line)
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
        if not re.search(r'(?m)^\s*theorem\s+solution\b', body):
            return dict(ok=False, fault=False, errors=[f'{module}: 正文里要有 theorem solution : <目标> := …'])
        for m in imports:
            if m not in all_imports:
                all_imports.append(m)
        wrapped = wrap(module, imports, body)
        blocks.append(f'namespace {module}\n\n{body.strip()}\n\nend {module}\n')
        queries += [f'example : {goal} := {module}.solution', f'#print axioms {module}.solution']
        parsed.append((n, module, wrapped))
    audit_all = [m for m in all_imports if m.startswith('Audit.')]
    if _lsp_enabled() and all(m == 'Mathlib' or m.startswith('Audit.') for m in all_imports):
        inlined = _inline_audit_blocks(audit_all)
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
    combined = f'{head}\n\nset_option autoImplicit false\n\n' + '\n'.join(blocks) + '\n' + '\n'.join(queries) + '\n'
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
