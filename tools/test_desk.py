"""desk.py 给 Agent 用的命令：status 读机器人结论、提交命令拼 issue、lean-check 本地检查。
  python3 -m unittest tools/test_desk.py"""
import io, json, subprocess, sys, tempfile, unittest
from contextlib import redirect_stdout
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).parent))
import desk  # noqa: E402


def comments(*rows):
    return json.dumps([dict(user=dict(login=u), body=b, html_url=f'https://x/{i}') for i, (u, b) in enumerate(rows)])


def issue_body(body, editor):
    return json.dumps(dict(data=dict(repository=dict(issue=dict(body=body, url='https://x/i', editor=editor and dict(login=editor))))))


def clean_env(**extra):
    """清掉会干扰探测的环境变量（Harness 信号、模型名、推理强度、DESK_*），只留测试要的。"""
    env = {k: '' for k in desk.os.environ
           if k.startswith(('AI_AGENT', 'CLAUDE', 'CODEX', 'DSH_', 'DESK_')) and k != 'DESK_AGENT_FILE'
           or k in desk.MODEL_ENV}
    for h in desk.harness_table().get('harnesses') or []:   # 表里的信号变量一个都不能漏，否则本机恰好设了就误判
        for s in h.get('signals') or []:
            keys = [s['env']] if isinstance(s.get('env'), str) else s.get('env') or []
            env.update({k: '' for k in keys})
    env.update(extra)
    return env


def fake_run(stdout, calls=None, graphql=None):
    def run(args, **kw):
        if calls is not None:
            calls.append(args)
        out = (graphql or issue_body('', None)) if args[:3] == ['gh', 'api', 'graphql'] else stdout
        return subprocess.CompletedProcess(args, 0, stdout=out, stderr='')
    return run


class CommandLine(unittest.TestCase):
    def setUp(self):
        self.addCleanup(setattr, desk, 'JSON', desk.JSON)
        self.addCleanup(setattr, sys, 'argv', sys.argv)
        for name in ('get', 'gh', 'login'):
            p = mock.patch.object(desk, name, side_effect=AssertionError(name))
            p.start()
            self.addCleanup(p.stop)

    def test_help_stops_before_update_or_submission(self):
        for args in (['--help'], ['--json'], ['claim', '--help'], ['claim', '-h', '--json'],
                     ['claim', '2501.00001', '-h'], ['claim', '--topic', 'ai', '--help', '--json'],
                     ['login', '-h', '--json']):
            buf = io.StringIO()
            with self.subTest(args=args), redirect_stdout(buf), mock.patch.object(desk, 'self_update') as update:
                sys.argv = ['desk.py', *args]
                desk.main()
                update.assert_not_called()
                if '--json' in args:
                    self.assertEqual(json.loads(buf.getvalue()), dict(status='ok', help=desk.__doc__))
                else:
                    self.assertEqual(buf.getvalue().strip(), desk.__doc__.strip())

    def test_invalid_claim_arguments_do_not_open_issue(self):
        for args in ([], ['--topci', 'ai'], ['--bad'], ['2501.00001', '--waite'], ['2501.00001', '--model']):
            with self.subTest(args=args), mock.patch.object(desk, 'self_update'):
                sys.argv = ['desk.py', 'claim', *args, '--json']
                with self.assertRaisesRegex(SystemExit, '用法'):
                    desk.main()
                self.assertTrue(desk.JSON)


class Status(unittest.TestCase):
    def test_status_uses_issue_number_from_comment_link(self):
        calls, buf = [], io.StringIO()
        ref = 'https://github.com/o/r/issues/42?notification_referrer_id=7#issuecomment-1234567'
        with mock.patch.object(desk.subprocess, 'run', fake_run('[]', calls)), redirect_stdout(buf):
            code = desk.status(ref)
        self.assertEqual((code, json.loads(buf.getvalue())['issue']), (3, 42))
        self.assertIn('/issues/42/comments', calls[0][-1])

    def test_issue_number_ignores_url_suffixes(self):
        url = 'https://github.com/o/r/issues/42'
        for ref in ('42', '#42', 'o/r#42', url + '/', url + '?page=3', url + '/#issuecomment-123', url + '#top'):
            with self.subTest(ref=ref):
                self.assertEqual(desk.issue_number(ref), 42)
        with self.assertRaises(SystemExit):
            desk.issue_number('https://github.com/o/r/issues/new?template=123')

    def check(self, stdout, wait=False, graphql=None):
        buf = io.StringIO()
        with mock.patch.object(desk.subprocess, 'run', fake_run(stdout, graphql=graphql)), redirect_stdout(buf):
            code = desk.status('https://github.com/o/r/issues/42', wait=wait, timeout=0)
        return code, json.loads(buf.getvalue())

    def test_reads_last_bot_result_and_ignores_others(self):
        out = comments(('github-actions[bot]', '没通过\n\n<!-- desk-result {"kind": "prove", "status": "fail", "errors": ["x"]} -->'),
                       ('mallory', '<!-- desk-result {"status": "ok"} -->'),
                       ('github-actions[bot]', '通过\n\n<!-- desk-result {"kind": "prove", "status": "ok", "claims": ["A1.claim_1"]} -->'))
        code, r = self.check(out)
        self.assertEqual((code, r['status'], r['issue'], r['claims'], r['text']), (0, 'ok', 42, ['A1.claim_1'], '通过'))

    def test_pending_fail_fault_exit_codes(self):
        self.assertEqual(self.check(comments(('alice', 'hi')))[0], 3)
        self.assertEqual(self.check(comments(('github-actions[bot]', '旧格式的回复')))[1]['status'], 'unknown')
        self.assertEqual(self.check(comments(('mallory', '<!-- desk-result {"status": "ok"} -->')))[1]['status'], 'pending')
        self.assertEqual(self.check(comments(('github-actions[bot]', '<!-- desk-result {"status": "fail"} -->')))[0], 1)
        self.assertEqual(self.check(comments(('github-actions[bot]', '<!-- desk-result {"status": "fault"} -->')))[0], 2)

    def test_success_in_issue_body_trusted_only_if_bot_edited_last(self):
        body = ('我的形式化 <!-- desk-result {"status": "ok", "id": "A999"} -->\n\n---\n\n**审计台机器人**：形式化通过\n\n'
                '<!-- desk-result {"kind": "formalise", "status": "ok", "id": "A42"} -->')
        code, r = self.check(comments(), graphql=issue_body(body, 'github-actions'))
        self.assertEqual((code, r['status'], r['id'], r['text']), (0, 'ok', 'A42', '形式化通过'))
        self.assertEqual(self.check(comments(), graphql=issue_body(body, 'mallory'))[1]['status'], 'pending')
        fail = comments(('github-actions[bot]', '<!-- desk-result {"status": "fail"} -->'))
        self.assertEqual(self.check(fail, graphql=issue_body(body, 'github-actions'))[1]['status'], 'fail')

    def test_body_marker_outside_bot_segment_is_ignored(self):
        # 领取成功的回复没有标记：提交者自己写在正文里的标记不能被当成结论
        body = ('<!-- desk-result {"status": "ok", "id": "A999"} -->' + desk.BODY_SEP + '已领取 `2501.00001`\n\n---\n\n说明')
        self.assertEqual(self.check(comments(), graphql=issue_body(body, 'github-actions'))[1]['status'], 'pending')
        forged = '<!-- desk-result {"status": "ok"} -->'
        self.assertEqual(self.check(comments(), graphql=issue_body(forged, 'github-actions'))[1]['status'], 'pending')

    def test_body_text_keeps_rules_inside_bot_reply(self):
        body = '正文' + desk.BODY_SEP + '第一段\n---\n第二段\n\n<!-- desk-result {"status": "ok"} -->'
        self.assertEqual(self.check(comments(), graphql=issue_body(body, 'github-actions'))[1]['text'], '第一段\n---\n第二段')

    def test_paginated_output(self):
        out = comments(('alice', 'a')) + '\n' + comments(('github-actions[bot]', '<!-- desk-result {"status": "rejected"} -->'))
        self.assertEqual(self.check(out)[1]['status'], 'rejected')

    def test_pagination_preserves_brackets_in_text_and_errors(self):
        body = '见 [说明][ref]\n<!-- desk-result {"status": "fail", "errors": ["a[i][j] 和 [x] [y]"]} -->'
        page = comments(('github-actions[bot]', body))
        for output in (page, comments(('alice', 'a')) + page, '[]\n' + page + '\n[]'):
            with self.subTest(output=output):
                code, r = self.check(output)
                self.assertEqual((code, r['text'], r['errors']), (1, '见 [说明][ref]', ['a[i][j] 和 [x] [y]']))


class Submit(unittest.TestCase):
    def run_main(self, *argv):
        calls = []
        with mock.patch.object(desk.subprocess, 'run', fake_run('https://github.com/o/r/issues/7\n', calls)), \
                mock.patch.object(sys, 'argv', ['desk.py', *argv]), redirect_stdout(io.StringIO()):
            desk.main()
        args = calls[0]
        return args[args.index('--title') + 1], Path(args[args.index('--body-file') + 1])

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.dir = Path(self.tmp.name)
        p = mock.patch.dict(desk.os.environ, {'DESK_AGENT_FILE': str(self.dir / 'agent.json')})   # 不写到仓库里
        p.start()
        self.addCleanup(p.stop)
        self.addCleanup(desk.AGENT.clear)

    def tearDown(self):
        self.tmp.cleanup()

    def file(self, name, text):
        (self.dir / name).write_text(text, encoding='utf-8')
        return str(self.dir / name)

    def test_config_model_is_used_but_not_remembered(self):
        """codex 配置里的默认模型：在名单里就用，不写进本机记忆（改了配置下次跟着变）；名单外的不写进公开 issue。"""
        proof = self.file('p.lean', 'import Mathlib\n\ntheorem solution : True := trivial\n')
        codex = self.dir / 'codex'
        codex.mkdir()
        cfg = codex / 'config.toml'
        env = clean_env(CODEX_SANDBOX='seatbelt', CODEX_HOME=str(codex))
        with mock.patch.dict(desk.os.environ, env), mock.patch.object(desk.os, 'unlink'):
            for model in ('gpt-6.2-sol', 'gpt-6.3-astra'):   # 改配置后提交，记的是新模型
                cfg.write_text(f'model = "{model}"\n', encoding='utf-8')
                title, body = self.run_main('refute', 'A12.claim_3', proof)
                tag = body.read_text(encoding='utf-8')
                self.assertIn(f'"model": "{model}"', tag)
                self.assertIn('"model_signal": "codex-config"', tag)
            self.assertEqual(desk.remembered(), {})
            cfg.write_text('model = "acme-internal-ft"\n', encoding='utf-8')
            title, body = self.run_main('stuck', 'A12.claim_3', '缺 Mathlib 里的某条测度论定理，证不下去')
            self.assertNotIn('acme-internal-ft', body.read_text(encoding='utf-8'))

    def test_lean_submission_without_model_is_sent_back(self):
        proof = self.file('p.lean', 'import Mathlib\n\ntheorem solution : True := trivial\n')
        env = clean_env()
        calls, buf = [], io.StringIO()
        with mock.patch.dict(desk.os.environ, env), mock.patch.object(desk.subprocess, 'run', fake_run('x\n', calls)), \
                mock.patch.object(sys, 'argv', ['desk.py', 'refute', 'A12.claim_3', proof]), redirect_stdout(buf):
            with self.assertRaises(SystemExit):
                desk.main()
        self.assertEqual(calls, [])                                  # 没开 issue
        self.assertIn('--model <你的模型 id>', buf.getvalue())
        calls, buf = [], io.StringIO()   # 编的模型名：退回，给出相近的真实模型
        with mock.patch.dict(desk.os.environ, env), mock.patch.object(desk.subprocess, 'run', fake_run('x\n', calls)), \
                mock.patch.object(sys, 'argv', ['desk.py', 'refute', 'A12.claim_3', proof, '--model', 'claude-opus-6']), \
                redirect_stdout(buf):
            with self.assertRaises(SystemExit):
                desk.main()
        self.assertEqual(calls, [])
        self.assertIn('不认识「claude-opus-6」', buf.getvalue())
        calls, buf = [], io.StringIO()   # 只写系列名：列出这个系列的全部型号
        with mock.patch.dict(desk.os.environ, env), mock.patch.object(desk.subprocess, 'run', fake_run('x\n', calls)), \
                mock.patch.object(sys, 'argv', ['desk.py', 'refute', 'A12.claim_3', proof, '--model', 'Gemini 4']), \
                redirect_stdout(buf):
            with self.assertRaises(SystemExit):
                desk.main()
        self.assertEqual(calls, [])
        self.assertIn('gemini-4-argon、gemini-4-carbon、gemini-4-hydrogen、gemini-4-neon', buf.getvalue())
        with mock.patch.dict(desk.os.environ, dict(env, ANTHROPIC_MODEL='claude-opus-5-5')):
            self.assertEqual(desk.detect_agent(given={})['model'], 'claude-opus-5-5')   # Harness 环境变量里有就自动填

    def test_model_from_claim_is_reused_on_submit(self):
        proof = self.file('p.lean', 'import Mathlib\n\ntheorem solution : True := trivial\n')
        env = clean_env(DESK_AGENT_FILE=str(self.dir / 'agent.json'))
        self.addCleanup(desk.AGENT.clear)
        with mock.patch.dict(desk.os.environ, env), mock.patch.object(desk, 'get', lambda n: {}), mock.patch.object(desk.os, 'unlink'), \
                mock.patch.object(desk, 'me', lambda: 'alice'), mock.patch.object(desk, 'self_update', lambda: None):
            calls = []
            with mock.patch.object(desk.subprocess, 'run', fake_run('https://github.com/o/r/issues/7\n', calls)), \
                    mock.patch.object(sys, 'argv', ['desk.py', 'claim', '2501.00001', '--model', 'GPT-6.2 Sol', '--effort', 'xhigh']), \
                    redirect_stdout(io.StringIO()):
                desk.main()
            self.assertEqual(desk.remembered()['model'], 'gpt-6.2-sol')        # 领取时记下（已统一写法）
            desk.AGENT.clear()
            title, body = self.run_main('refute', 'A12.claim_3', proof)          # 提交时没报：自动沿用
            self.assertIn('"model": "gpt-6.2-sol"', body.read_text(encoding='utf-8'))
            self.assertIn('"effort": "xhigh"', body.read_text(encoding='utf-8'))

    def test_model_error_has_runnable_next(self):
        """要 Agent 接着做事时给一条能直接跑的命令（AGENTS.md 第 2 条）。"""
        proof = self.file('p.lean', 'import Mathlib\n\ntheorem solution : True := trivial\n')
        cases = [(['desk.py', 'refute', 'A12.claim_3', proof, '--json'], 'unknown'),
                 (['desk.py', 'refute', 'A12.claim_3', proof, '--model', 'claude-opus-6', '--json'], 'claude-opus-6')]
        for argv, model in cases:
            buf = io.StringIO()
            with mock.patch.dict(desk.os.environ, clean_env()), mock.patch.object(desk.os, 'unlink'), \
                    mock.patch.object(sys, 'argv', argv), redirect_stdout(buf):
                with self.assertRaises(SystemExit):
                    desk.main()
            r = json.loads(buf.getvalue())
            self.assertIn(r['status'], ('need_model', 'unknown_model'))
            self.assertTrue(r['next'].startswith('python3 desk.py refute A12.claim_3'), r['next'])
            # 模型只有 Agent 自己知道：留占位让它填，不替它填 unknown（照跑 next 就跳过了报模型，见模型榜「未报」）
            self.assertTrue(r['next'].endswith('--model <模型 id>'), r['next'])
            self.assertNotIn('unknown', r['next'])
            if model != 'unknown':
                self.assertIn(model, r['message'])

    def test_model_suggestions_do_not_cross_families(self):
        """名单外的模型：没有同系列或相近写法就不猜，别给出不相干的型号（issue #2609）。"""
        self.assertEqual(desk.nearby('muse-ember-1.1', ['claude-fable-5.1', 'claude-opus-5']), ([], []))
        self.assertEqual(desk.nearby('claude-opus-9.9', ['claude-opus-5', 'claude-fable-5.1']),
                         ([], ['claude-opus-5']))
        family, near = desk.nearby('gemini 4', ['gemini-4-neon', 'claude-opus-5', 'gemini-4-argon'])
        self.assertEqual((family, near), (['gemini-4-argon', 'gemini-4-neon'],) * 2)   # 只写系列名：列出整族

    def test_dashed_and_dated_model_names_are_accepted(self):
        """Harness 报的是 API 的写法（claude-opus-4-5、带日期快照），要认出是名单里的 claude-opus-4.5。"""
        proof = self.file('p.lean', 'import Mathlib\n\ntheorem solution : True := trivial\n')
        with mock.patch.object(desk.os, 'unlink'):
            for raw in ('claude-opus-4-5', 'claude-opus-4-5-20251101'):
                with self.subTest(raw=raw):
                    title, body = self.run_main('refute', 'A12.claim_3', proof, '--model', raw)
                    self.assertIn('"model": "claude-opus-4.5"', body.read_text(encoding='utf-8'))

    def test_titles_and_bodies(self):
        proof = self.file('p.lean', 'import Mathlib\n\ntheorem solution : True := trivial\n')
        with mock.patch.object(desk.os, 'unlink'):
            title, body = self.run_main('refute', 'A12.claim_3', proof, '--model', 'unknown')
            self.assertEqual(title, 'refute A12.claim_3')
            self.assertNotIn('desk-agent {"model"', body.read_text(encoding='utf-8'))   # unknown 记为未报
            self.assertIn('```lean\nimport Mathlib', body.read_text(encoding='utf-8'))
            with mock.patch.dict(desk.os.environ, clean_env()):
                title, body = self.run_main('misformal', 'A12.claim_3', '形式化漏了 n ≥ 3 的前提')
                self.assertEqual((title, body.read_text(encoding='utf-8')), ('misformal A12.claim_3', '形式化漏了 n ≥ 3 的前提'))
                # 自报的模型 / Harness / 推理强度：正文末尾一行隐藏标记，参数不进标题和正文
                title, body = self.run_main('refute', 'A12.claim_3', proof, '--model', 'gpt-6.2-sol', '--effort', 'xhigh',
                                            '--harness', 'codex')
                text = body.read_text(encoding='utf-8')
                self.assertEqual(title, 'refute A12.claim_3')
                self.assertTrue(text.endswith('<!-- desk-agent {"model": "gpt-6.2-sol", "harness": "codex", "effort": "xhigh"} -->\n'))
            desk.AGENT.clear()

    def test_bad_arguments_stop_before_opening_an_issue(self):
        no_solution = self.file('p.lean', 'import Mathlib\n\ntheorem foo : True := trivial\n')
        for argv in (['prove', 'A12', no_solution], ['prove', 'A12.claim_1', no_solution], ['review', 'A12.claim_1', no_solution],
                     ['equiv', 'A12.claim_1', no_solution]):
            with self.assertRaises(SystemExit), mock.patch.object(desk.subprocess, 'run') as run, \
                    mock.patch.object(sys, 'argv', ['desk.py', *argv]):
                desk.main()
            run.assert_not_called()


class LeanCheckWithoutLean(unittest.TestCase):
    """没装 Lean 时只做文本守卫，并说清楚跳过了编译。"""
    def run_check(self, *argv):
        buf = io.StringIO()
        with mock.patch.object(desk, 'checker', lambda: (__import__('lean_check'), False, '没有装 Lean（找不到 lake）')), \
                redirect_stdout(buf), self.assertRaises(SystemExit) as e:
            desk.lean_check(list(argv))
        return e.exception.code, json.loads(buf.getvalue())

    def test_guard_only(self):
        with tempfile.TemporaryDirectory() as t:
            good = Path(t, 'p.lean'); good.write_text('import Mathlib\n\ntheorem solution : True := trivial\n', encoding='utf-8')
            bad = Path(t, 'b.lean'); bad.write_text('import Mathlib\n\n#eval 1\ntheorem foo : True := trivial\n', encoding='utf-8')
            code, r = self.run_check('prove', 'A1.claim_1', str(good))
            self.assertEqual((code, r['ok'], r['compiled']), (0, True, False))
            self.assertIn('跳过了编译', r['note'])
            code, r = self.run_check('prove', 'A1.claim_1', str(bad))
            self.assertEqual(code, 1)
            self.assertTrue(any('#命令' in e for e in r['errors']) and any('theorem solution' in e for e in r['errors']))
            self.assertTrue(any('第 3 行第 1 列：#eval 1' in e for e in r['errors']))
            self.assertTrue(any('检测到 theorem foo，请将其改名为 theorem solution' in e for e in r['errors']))
            meta = Path(t, 'm.json'); meta.write_text('{"claims": [{"name": "c1"}]}', encoding='utf-8')
            code, r = self.run_check('formalise', str(meta), str(good))
            self.assertIn('claim_1', ' '.join(r['errors']))


    def test_formalise_bom_and_nonblocking_warnings(self):
        with tempfile.TemporaryDirectory() as t:
            meta, src = Path(t, 'meta.json'), Path(t, 'claims.lean')
            raw = json.dumps(dict(claims=[dict(name='claim_1', label='T1', original='x')]))
            clean = 'import Mathlib\ndef claim_1 : Prop := True\ntheorem prove_claim_1 : claim_1 := trivial\n'
            meta.write_text('\ufeff' + raw, encoding='utf-8')
            src.write_text(clean, encoding='utf-8')
            code, r = self.run_check('formalise', str(meta), str(src))
            self.assertEqual((code, r['ok'], r['compiled']), (1, False, False))
            self.assertEqual(r['errors'], ['meta.json 开头含 UTF-8 BOM，请改存为 UTF-8 无 BOM 后再提交'])
            meta.write_text(raw, encoding='utf-8')
            src.write_text('\ufeff' + clean, encoding='utf-8')
            code, r = self.run_check('formalise', str(meta), str(src))
            self.assertEqual((code, r['ok']), (1, False))
            self.assertIn('UTF-8 BOM', r['errors'][0])
            self.assertFalse(any('至少要有一行 import' in e or '不可见字符' in e for e in r['errors']))
            for body in ('True', '∀ k : ℕ, (2 : ℝ) ^ (k - 1) > 0',
                         '∀ τ : ℝ, 1 / Real.log τ > 0', "∀ f : ℕ → ℝ, ∏' n, f n = 1"):
                src.write_text(clean.replace(':= True', ':= ' + body), encoding='utf-8')
                code, r = self.run_check('formalise', str(meta), str(src))
                self.assertEqual((code, r['ok']), (0, True))
                self.assertEqual('warnings' in r, body != 'True')

    def test_package_checked_before_submitting(self):
        """陈述先行与 solve 本地检查：不附证明可过；写了过短 open 会报错；solve 缺 prove_/refute_ 会报错。"""
        with tempfile.TemporaryDirectory() as t:
            src = Path(t, 'c.lean')
            src.write_text('import Mathlib\n\ndef claim_1 : Prop := True\n\ndef claim_2 : Prop := True\n\n'
                           'def claim_3 : Prop := True\n', encoding='utf-8')
            claims = [dict(name=f'claim_{i}', label=f'T{i}', original='x') for i in (1, 2, 3)]
            meta = Path(t, 'm.json')
            # 纯陈述（0 证明、不写 open）本地通过，支持先审陈述再证
            meta.write_text(json.dumps(dict(claims=claims)), encoding='utf-8')
            code, r = self.run_check('formalise', str(meta), str(src))
            self.assertEqual((code, r['ok']), (0, True))
            # 显式写了过短的 open 仍会报出来
            claims[2]['open'] = '做不出'
            meta.write_text(json.dumps(dict(claims=claims), ensure_ascii=False), encoding='utf-8')
            code, r = self.run_check('formalise', str(meta), str(src))
            self.assertEqual(code, 1)
            self.assertTrue(any('claim_3' in e and 'open' in e for e in r['errors']))
            claims[2]['open'] = '要用论文第 3 节的估计，Mathlib 没有；n ≤ 1000 内没搜到反例'
            meta.write_text(json.dumps(dict(claims=claims), ensure_ascii=False), encoding='utf-8')
            code, r = self.run_check('formalise', str(meta), str(src))
            self.assertEqual((code, r['ok']), (0, True))
            # lean-check solve：缺 prove_/refute_ 报错，写对通过
            bad_solve = Path(t, 'bad_solve.lean')
            bad_solve.write_text('import Mathlib\ntheorem helper : True := trivial\n', encoding='utf-8')
            code, r = self.run_check('solve', 'A10', str(bad_solve))
            self.assertEqual(code, 1)
            self.assertTrue(any('prove_claim_k' in e for e in r['errors']))
            good_solve = Path(t, 'good_solve.lean')
            good_solve.write_text('import Mathlib\nimport Audit.A10\ntheorem prove_claim_1 : Audit.A10.claim_1 := trivial\n', encoding='utf-8')
            code, r = self.run_check('solve', 'A10', str(good_solve))
            self.assertEqual((code, r['ok']), (0, True))
            src.write_text(src.read_text(encoding='utf-8') + '\ntheorem prove_claim_1 : ¬ claim_1 := trivial\n',
                           encoding='utf-8')
            code, r = self.run_check('formalise', str(meta), str(src))
            self.assertEqual((code, r['ok'], r['compiled']), (1, False, False))
            self.assertIn('prove_claim_1 写成了否定类型 ¬ claim_1，若为反例请改名为 refute_claim_1', r['errors'])


class Todo(unittest.TestCase):
    def test_lists_what_others_can_take(self):
        cl = lambda cid, status, user, **kw: dict(id=cid, form=cid.split('.')[0], paper='1', label=cid, status=status, user=user, **kw)
        claims = {
            'A1.claim_1': cl('A1.claim_1', 'frozen', 'a', frozen_at='2000-01-01T00:00:00Z'),   # 保留期过了：谁都能做
            'A1.claim_4': cl('A1.claim_4', 'frozen', 'a', frozen_at='2999-01-01T00:00:00Z'),   # 保留期内：只给 a
            'A1.claim_2': cl('A1.claim_2', 'refuted', 'a'),                                    # AI 写了第二版，没证出等价
            'A1.claim_5': cl('A1.claim_5', 'refuted', 'a', ai_second=dict(tries=3)),           # AI 写不出第二版
            'A1.claim_3': cl('A1.claim_3', 'refuted', 'a', equiv=[dict(other='A2.claim_1')]),  # 已有别人的第二版
            'A2.claim_1': cl('A2.claim_1', 'pending', 'b'),                                    # AI 还在审：不列
            'A4.claim_1': cl('A4.claim_1', 'pending', 'c'),                                    # AI 3 轮没审成
        }
        forms = {'A1': dict(paper='1', user='a'), 'A2': dict(paper='1', user='b'), 'A4': dict(paper='1', user='c', ai_review=dict(tries=3)),
                 'A1s2': dict(paper='1', user='desk-ai', second_of='A1.claim_2', id='A1s2')}
        data = {'lean.json': dict(claims=claims, forms=forms),
                'lean_queue.json': [dict(paper='2', label='Theorem 3', severity='实质性', lean=dict(status='queued')),
                                    dict(paper='1', label='Lemma 9', severity='实质性', lean=dict(status='queued')),   # 已有人形式化
                                    dict(paper='2', label='Lemma 4', severity='笔误', lean=dict(status='queued'))]}
        buf = io.StringIO()
        with mock.patch.object(desk, 'get', lambda name: data[name]), mock.patch.object(desk, 'JSON', True), redirect_stdout(buf):
            desk.todo(['--severity', '实质性'], user='me')
        r = json.loads(buf.getvalue())
        self.assertEqual(sorted(r), ['gaps', 'leads', 'open_claims', 'status'])
        self.assertEqual([x['label'] for x in r['leads']], ['Theorem 3'])
        self.assertEqual(sorted(x['claim'] for x in r['open_claims']), ['A1.claim_1', 'A1.claim_4'])


class Free(unittest.TestCase):
    def test_lead_papers_first_then_cross_checks_then_fame(self):
        tasks = [dict(id='p1', citations=500), dict(id='p2', citations=10), dict(id='p3', citations=1),
                 dict(id='p4', citations=900), dict(id='p5', citations=0), dict(id='p6', citations=50), dict(id='p7', citations=999)]
        claims = {'p2': dict(status='done', leads=[dict(label='T', severity='笔误')]),
                  'p3': dict(status='done', leads=[dict(label='T', severity='实质性')]),
                  'p4': dict(status='done'), 'p5': dict(status='check', auditors=['other']),
                  'p6': dict(status='claimed', user='z')}
        lean = dict(forms={'A9': dict(paper='p7', user='y', issue=9)})          # p7 已经归 y
        with mock.patch.object(desk, 'get', return_value=tasks):
            self.assertEqual([t['id'] for t in desk.free(claims, 'me', lean=lean)], ['p3', 'p2', 'p5', 'p1'])

    def test_bounty_cap_50_and_landmark_floor_20(self):
        self.assertEqual(desk.bounty(dict(citations=3600)), 20.0)
        self.assertEqual(desk.bounty(dict(citations=4551)), 22.5)
        self.assertEqual(desk.bounty(dict(citations=10000)), 33.3)
        self.assertEqual(desk.bounty(dict(citations=10910)), 34.8)
        self.assertEqual(desk.bounty(dict(citations=10**6)), 50.0)
        self.assertEqual(desk.bounty(dict(citations=3, spotlight='里程碑 · 某定理')), 20.0)
        self.assertEqual(desk.bounty(dict(citations=208, spotlight='里程碑 · 无嫉妒分蛋糕')), 20.0)
        self.assertEqual(desk.bounty(dict(citations=17078, spotlight='里程碑 · 压缩感知')), 43.6)
        self.assertEqual(desk.bounty(dict(citations=10**6, spotlight='里程碑 · 封顶')), 50.0)

    def test_tasks_json_filters_new_topics_and_reports_bounty(self):
        data = {
            'claims.json': {},
            'lean.json': dict(forms={}, claims={}),
            'tasks.json': [
                dict(id='1607.00133', title='Deep Learning with Differential Privacy', field='stat.ML', topic='ai', citations=10910),
                dict(id='1110.0025', title='Computationally Feasible VCG Mechanisms', field='cs.GT', topic='econ', citations=272),
                dict(id='math/0409186', title='Robust Uncertainty Principles', field='math.NA', topic='other', citations=17078, spotlight='里程碑 · 压缩感知'),
            ],
        }
        buf = io.StringIO()
        with mock.patch.object(desk, 'get', lambda name: data[name]), mock.patch.object(desk, 'me', lambda: 'me'), \
                mock.patch.object(desk, 'JSON', True), redirect_stdout(buf):
            desk.tasks(['--topic', 'ai'])
        r = json.loads(buf.getvalue())
        self.assertEqual((r['total'], r['tasks'][0]['id'], r['tasks'][0]['topic'], r['tasks'][0]['bounty']),
                         (1, '1607.00133', 'ai', 34.8))


class Mine(unittest.TestCase):
    def test_says_what_to_do_next(self):
        cl = lambda cid, status, **kw: dict(id=cid, form='A1', paper='1', label=cid, status=status, user='Me', **kw)
        claims = {
            'A1.claim_1': cl('A1.claim_1', 'disputed', reviews=[dict(user='desk-ai', verdict='problem', note='漏了 n ≥ 3')]),
            'A1.claim_2': cl('A1.claim_2', 'frozen', frozen_at='2999-01-01T00:00:00Z'),
            'A1.claim_3': cl('A1.claim_3', 'refuted', equiv=[dict(other='A1s3.claim_1')],
                             judge=dict(passed=True, publish_at='2999-01-01T00:00:00Z'), severity='笔误'),
            'A1s3.claim_1': dict(id='A1s3.claim_1', form='A1s3', paper='1', status='second', user='desk-ai'),
            'A1.claim_4': cl('A1.claim_4', 'pending'),
            'A1.claim_5': cl('A1.claim_5', 'frozen', open='缺 Mathlib 的 Weil 界'),
        }
        data = {'lean.json': dict(claims=claims, forms={'A1': dict(paper='1', user='Me', issue=1)}),
                'claims.json': {'2': dict(status='claimed', user='me', at='2026-12-11T00:00:00Z')},
                'lean_credits.json': [dict(user='me', points=5), dict(user='x', points=9)]}
        buf = io.StringIO()
        with mock.patch.object(desk, 'get', lambda name: data[name]), mock.patch.object(desk, 'JSON', True), redirect_stdout(buf):
            desk.mine('me')
        r = json.loads(buf.getvalue())
        self.assertEqual(r['points'], 5)
        self.assertEqual([x.get('claim') or x['paper'] for x in r['todo']], ['2', 'A1.claim_1', 'A1.claim_2'])
        self.assertEqual(r['todo'][1]['why'], '漏了 n ≥ 3')
        self.assertIn('appeal A1.claim_1', r['todo'][1]['next'])
        self.assertIn('stuck A1.claim_2', r['todo'][2]['next'])           # 证不出时怎么标记
        self.assertEqual({x['claim']: x['status'] for x in r['waiting']},
                         {'A1.claim_4': 'pending', 'A1.claim_5': 'stuck'})   # 记过证不出的不进待办
        self.assertEqual(next(x for x in r['waiting'] if x['claim'] == 'A1.claim_5')['why'], '缺 Mathlib 的 Weil 界')
        # 过了自动关卡就是已公示，publish_at 在未来也不再等公示期
        self.assertIn(('A1.claim_3', 'published'), [(x.get('claim'), x['status']) for x in r['done']])

    def test_package_proofs_wait_for_independent_equivalence(self):
        forms = {f'A{i}': dict(id=f'A{i}', paper=paper, user='Me', issue=i, package=i > 1)
                 for i, paper in enumerate(['legacy', 'p', 'p', 'q'], 1)}
        claims = {}

        def add(fid, k, **kw):
            cid = f'{fid}.claim_{k}'
            claims[cid] = dict(id=cid, form=fid, paper=forms[fid]['paper'], user='me', status='proved', **kw)

        add('A1', 1)  # 旧规则
        add('A2', 1)  # 已被新版覆盖
        add('A3', 1)
        add('A3', 2, equiv=[dict(other='A3s2.claim_1')])
        add('A3', 3, differ=dict(outcome='original', verdicts=[dict(difference='多了假设')]))
        add('A3', 4, differ=dict(outcome='unclear'))
        add('A3', 5, equiv=[dict(other='A3s5.claim_1')])
        add('A4', 1)
        claims['A3s2.claim_1'] = dict(id='A3s2.claim_1', user='desk-ai', status='second')
        claims['A3s5.claim_1'] = dict(id='A3s5.claim_1', user='desk-ai', status='retired')
        claims['A4.claim_2'] = dict(id='A4.claim_2', form='A4', paper='q', user='me', status='disputed',
                                    appeal=dict(status='open', issue=99))
        data = {'claims.json': {}, 'lean_credits.json': [], 'ai_usage.json': [],
                'lean.json': dict(forms=forms, claims=claims)}
        buf = io.StringIO()
        with mock.patch.object(desk, 'get', data.__getitem__), mock.patch.object(desk, 'JSON', True), redirect_stdout(buf):
            desk.mine('me')
        r = json.loads(buf.getvalue())
        self.assertEqual([x['claim'] for x in r['done']], ['A1.claim_1', 'A2.claim_1', 'A3.claim_2'])
        self.assertEqual([(x['claim'], x['why']) for x in r['todo']], [('A3.claim_3', '多了假设')])
        self.assertEqual(r['next'], 'python3 desk.py prompt p')
        waiting = {x['claim']: x for x in r['waiting']}
        self.assertIn('第二版', waiting['A3.claim_1']['why'])
        self.assertIn('等人', waiting['A3.claim_4']['why'])
        self.assertIn('第二版', waiting['A3.claim_5']['why'])
        self.assertIn('争议', waiting['A4.claim_1']['why'])
        self.assertIn('复审', waiting['A4.claim_2']['meaning'])
        self.assertEqual(waiting['A4.claim_2']['issue'], 99)

    def test_mine_surfaces_ai_auth_errors(self):
        base_data = {'lean.json': dict(claims={}, forms={}), 'claims.json': {}, 'lean_credits.json': [],
                     'ai_usage.json': [
                         dict(at='2026-12-13T01:00:00Z', lane='fast', auth_errors=dict(free='HTTP 401 free: invalid key')),
                     ]}
        buf = io.StringIO()
        with mock.patch.object(desk, 'get', lambda name: base_data[name]), mock.patch.object(desk, 'JSON', True), redirect_stdout(buf):
            desk.mine('me')
        r = json.loads(buf.getvalue())
        self.assertEqual(r['ai_auth_errors'], [dict(provider='free', error='HTTP 401 free: invalid key',
                                                    lane='fast', at='2026-12-13T01:00:00Z')])
        # 同一车道下一轮恢复后不再报错
        base_data['ai_usage.json'].append(dict(at='2026-12-13T01:20:00Z', lane='fast'))
        buf = io.StringIO()
        with mock.patch.object(desk, 'get', lambda name: base_data[name]), mock.patch.object(desk, 'JSON', True), redirect_stdout(buf):
            desk.mine('me')
        self.assertNotIn('ai_auth_errors', json.loads(buf.getvalue()))


class Coverage(unittest.TestCase):
    def test_subitem_is_not_another_result_number(self):
        import ci
        for same in (desk._same_label, ci.same):
            with self.subTest(module=same.__module__):
                self.assertFalse(same('Theorem 1', 'Theorem 2(1), r=3'))
                self.assertFalse(same('Theorem 1', 'Thm. 2 （1）'))
                self.assertFalse(same('Theorem 3', 'Thm. 2(1) and (3)'))
                self.assertTrue(same('Theorem 2', 'Thm. 2 (1)'))
                self.assertTrue(same('Theorem 4', 'Theorems 2, 3 and 4'))
                self.assertTrue(same('Equation 1', 'Eq. (1)'))
        f = dict(paper='p', user='me', coverage=dict(results=['Theorem 1', 'Theorem 2'], missing=['Theorem 2(1)']))
        for api in (desk, ci):
            self.assertEqual(api.open_missing(dict(forms={'A1': f}), 'p'), ['Theorem 2'])

    def test_todo_does_not_promote_subitems_or_references_to_main(self):
        forms = {'A1': dict(paper='p', user='me', coverage=dict(main='Theorem 1'))}
        labels = ['Theorem 2(1)', 'Sharpness example following Theorem 1', 'THEOREM  1']
        claims = {str(i): dict(id=str(i), paper='p', user='me', status='frozen', label=label)
                  for i, label in enumerate(labels)}
        data = {'lean.json': dict(forms=forms, claims=claims), 'lean_queue.json': []}
        buf = io.StringIO()
        with mock.patch.object(desk, 'get', data.get), mock.patch.object(desk, 'JSON', True), redirect_stdout(buf):
            desk.todo([], user='other')
        rows = json.loads(buf.getvalue())['open_claims']
        self.assertEqual([r['label'] for r in rows if r['is_main']], ['THEOREM  1'])

    def test_distinct_subitems_and_multiple_missing_parts_of_one_result(self):
        import ci
        split = dict(paper='p', user='me', coverage=dict(
            results=['Lemma 2.5(a)', 'Lemma 2.5(b)'], missing=['Lem. 2.5 (b)']))
        whole = dict(coverage=dict(results=['Lemma 2.3', 'Lemma 2.4'],
                                   missing=['Lemma 2.4 (ii)', 'Lemma 2.4 (iii)']))
        for api in (desk, ci):
            self.assertEqual(api.open_missing(dict(forms={'A1': split}), 'p'), ['Lemma 2.5(b)'])
            self.assertEqual(api.coverage(whole), (0.5, whole['coverage']['missing']))
            repeated = dict(coverage=dict(results=['Lemma 1', 'Lemma 2', 'Lemma 2'], missing=['Lemma 2']))
            self.assertEqual(api.coverage(repeated), (0.5, ['Lemma 2']))
        for same in (desk._same_label, ci.same):
            self.assertFalse(same('Theorem 1.1(i)', 'Thm. 1.1 (ii)'))
            self.assertFalse(same('Proposition 4.2(1)', 'Proposition 4.2(2)'))
            self.assertTrue(same('Proposition 4.2', 'Prop. 4.2(2)'))

    def test_numbered_labels_match_server_for_coverage_and_relay(self):
        import ci
        owner = dict(paper='p', user='me', issue=1,
                     coverage=dict(results=['Proposition 2.2', 'Lemma 2.4', 'Theorem 3'],
                                   missing=['Prop. 2.2(3)', 'Lemma 2.4 (ii)']))
        lean = dict(forms={'A1': owner})
        self.assertEqual(desk.coverage(owner), ci.coverage(owner))
        self.assertEqual(desk.open_missing(lean, 'p'), ['Proposition 2.2', 'Lemma 2.4'])
        lean['forms']['A2'] = dict(paper='p', user='other', issue=2, coverage=dict(results=['Lem. 2.4']))
        self.assertEqual(desk.open_missing(lean, 'p'), ci.open_missing(lean, 'p'))
        self.assertEqual(desk.open_missing(lean, 'p'), ['Proposition 2.2'])

    def test_label_aliases_keep_the_kind_and_number(self):
        import ci
        self.assertEqual(desk.KINDS, ci.KINDS)
        for a, b in [('Thm. 2.3', 'Theorem 2.3(4)'), ('Cor. 3', 'Corollary 3'),
                     ('Lemmas 3 and 4', 'Lem. 4'), ('Lemma 2', 'Theorem 2'),
                     ('Theorem 2.3', 'Theorem 2.30'), ('  Main   Result ', 'main result')]:
            with self.subTest(a=a, b=b):
                self.assertEqual(desk._same_label(a, b), ci.same(a, b))

    def test_mine_and_todo_open_gaps_immediately_and_ignore_non_core(self):
        cov = lambda at: dict(results=['Theorem 1', 'Lemma 2', 'Lemma 3', 'Example 4'],
                              missing=['Lemma 3', 'Example 4'], at=at)
        claims = {'A1.claim_1': dict(id='A1.claim_1', form='A1', paper='p', label='Theorem 1', status='frozen', user='me')}
        data = {'lean.json': dict(claims=claims, forms={'A1': dict(id='A1', paper='p', user='me', issue=1, coverage=cov('2999-01-01T00:00:00Z'))}),
                'claims.json': {}, 'lean_credits.json': [], 'lean_queue.json': []}
        buf = io.StringIO()
        with mock.patch.object(desk, 'get', lambda name: data[name]), mock.patch.object(desk, 'JSON', True), redirect_stdout(buf):
            desk.mine('me')
        r = json.loads(buf.getvalue())
        self.assertEqual(r['todo'][0]['missing'], ['Lemma 3'])
        buf = io.StringIO()
        with mock.patch.object(desk, 'get', lambda name: data[name]), mock.patch.object(desk, 'JSON', True), redirect_stdout(buf):
            desk.todo([], user='other')
        tr = json.loads(buf.getvalue())
        self.assertEqual(tr['gaps'][0]['missing'], ['Lemma 3'])        # 未覆盖核心结论立即开放，不锁 7 天
        self.assertEqual([x['claim'] for x in tr['open_claims']], ['A1.claim_1'])


class Pair(unittest.TestCase):
    def test_meta_and_lean_must_match(self):
        meta = dict(version='v2', claims=[dict(name='claim_1', label='L1', original='x'), dict(name='claim_2', label='', original='y')])
        src = 'import Mathlib\ndef claim_1 : Prop := True\ndef claim_3 : Prop := True\ntheorem refute_claim_4 : True := trivial\n'
        p = ' | '.join(desk.pair_problems(meta, src))
        for want in ('Lean 里没有 def claim_2', 'def claim_3，JSON 的 claims 里没列出', 'refute_/prove_claim_4', 'claim_2 缺 label'):
            self.assertIn(want, p)
        ok = 'import Mathlib\ndef claim_1 : Prop := True\ndef claim_2 : Prop := True\ntheorem refute_claim_2 : ¬ claim_2 := sorry\n'
        meta['claims'][1]['label'] = 'L2'
        self.assertEqual(desk.pair_problems(meta, ok), [])


class WaitForReview(unittest.TestCase):
    def test_status_wait_resumes_review_after_submitting_without_wait(self):
        for kind, followup in [('formalise', 'ai-review'), ('appeal', 'ai-appeal')]:
            with self.subTest(kind=kind):
                first = dict(kind=kind, status='ok', claims=['A42.claim_1'])
                final = dict(kind=followup, status='ok', claims={'A42.claim_1': 'frozen'})
                buf = io.StringIO()
                with mock.patch.object(desk, 'result', side_effect=[first, final]) as read, redirect_stdout(buf):
                    code = desk.status('42', wait=True, timeout=0)
                self.assertEqual(read.call_args, mock.call(42, followup))
                self.assertEqual((code, json.loads(buf.getvalue())['review']), (0, final['claims']))

    def test_status_skips_followup_without_wait_or_without_claims(self):
        for wait, claims in [(False, ['A42.claim_1']), (True, [])]:
            first = dict(kind='formalise', status='ok', claims=claims)
            with mock.patch.object(desk, 'result', return_value=first) as read, redirect_stdout(io.StringIO()):
                self.assertEqual(desk.status('42', wait=wait, timeout=0), 0)
            read.assert_called_once()

    def test_wait_uses_final_review_status_and_keeps_coverage(self):
        first = dict(kind='formalise', status='ok', id='A42', claims=['A42.claim_1'])
        review = dict(kind='ai-review', status='fail', incomplete=True, coverage=0.5, missing=['Theorem 2'],
                      claims={'A42.claim_1': 'disputed'}, why={'A42.claim_1': '覆盖不全'}, next='补齐后重交')
        buf = io.StringIO()
        with mock.patch.object(desk, 'result', side_effect=[first, review]), redirect_stdout(buf):
            code = desk.status('42', wait=True, timeout=0, then='ai-review')
        r = json.loads(buf.getvalue())
        self.assertEqual((code, r['status'], r['id'], r['claims']), (1, 'fail', 'A42', ['A42.claim_1']))
        self.assertEqual((r['review'], r['why']), (review['claims'], review['why']))
        self.assertEqual((r['incomplete'], r['coverage'], r['missing']), (True, 0.5, ['Theorem 2']))

    def test_short_timeout_limits_sleep_in_each_wait_phase(self):
        for first, then in [(None, None), (dict(status='ok', claims=['A42.claim_1']), 'ai-appeal'),
                            (dict(kind='add', issue=42, status='ok', screen='pending'), None)]:
            with self.subTest(then=then, first=first):
                pending = dict(status='pending', issue=42)
                replies = ([first] if first else []) + [pending, pending]
                buf = io.StringIO()
                with mock.patch.object(desk, 'result', side_effect=replies), \
                        mock.patch.object(desk.time, 'monotonic', side_effect=[0, 1, 3]), \
                        mock.patch.object(desk.time, 'sleep') as sleep, redirect_stdout(buf):
                    code = desk.status('42', wait=True, timeout=3, then=then)
                sleep.assert_called_once_with(2)
                r = json.loads(buf.getvalue())
                self.assertEqual((code, r['status']), (3, 'pending'))
                self.assertTrue(r['next'].startswith('python3 desk.py '))

    def test_formalise_wait_returns_ai_review(self):
        body = ('x\n\n---\n\n**审计台机器人**：形式化通过\n\n'
                '<!-- desk-result {"kind": "formalise", "status": "ok", "id": "A42", "claims": ["A42.claim_1", "A42.claim_2"]} -->')
        ai = comments(('github-actions[bot]', '**审计台 AI**：已审核 <!-- desk-result {"kind": "ai-review", "status": "ok", '
                                              '"claims": {"A42.claim_1": "frozen", "A42.claim_2": "disputed"}, '
                                              '"why": {"A42.claim_2": "漏了前提"}, "next": "改好重交"} -->'))
        buf = io.StringIO()
        with mock.patch.object(desk.subprocess, 'run', fake_run(ai, graphql=issue_body(body, 'github-actions'))), redirect_stdout(buf):
            code = desk.status('42', wait=True, timeout=0, then='ai-review')
        r = json.loads(buf.getvalue())
        self.assertEqual((code, r['id'], r['review']['A42.claim_2'], r['why']['A42.claim_2']), (0, 'A42', 'disputed', '漏了前提'))
        buf = io.StringIO()
        with mock.patch.object(desk.subprocess, 'run', fake_run(comments(), graphql=issue_body(body, 'github-actions'))), \
                redirect_stdout(buf):
            code = desk.status('42', wait=True, timeout=0, then='ai-review')
        r = json.loads(buf.getvalue())
        self.assertEqual((code, r['status'], r['review']), (3, 'pending', 'pending'))


if __name__ == '__main__':
    unittest.main()


class Add(unittest.TestCase):
    def test_arxiv_id_forms(self):
        for x in ('2501.01234', 'arXiv:2501.01234v2', 'https://arxiv.org/abs/2501.01234', 'arxiv.org/pdf/2501.01234v3.pdf'):
            self.assertEqual(desk.arxiv_id(x), '2501.01234')
        self.assertEqual(desk.arxiv_id('math/0207208v1'), 'math/0207208')
        self.assertIsNone(desk.arxiv_id('hello'))

    def test_status_waits_for_ai_verdict(self):
        body = '理由' + desk.BODY_SEP + '已收到推荐\n\n<!-- desk-result {"kind": "add", "status": "ok", "paper": "2501.00009", "screen": "pending"} -->'
        ai = comments(('github-actions[bot]', '**审计台 AI**：能审计\n\n<!-- desk-result {"kind": "ai-add", "status": "ok", '
                                              '"paper": "2501.00009", "claim": "c", "why": "w", "next": "python3 desk.py claim 2501.00009 --wait --json"} -->'))
        buf = io.StringIO()
        with mock.patch.object(desk.subprocess, 'run', fake_run(ai, graphql=issue_body(body, 'github-actions'))), redirect_stdout(buf):
            code = desk.status('42', wait=True, timeout=0)
        r = json.loads(buf.getvalue())
        self.assertEqual((code, r['status'], r['screen'], r['claim'], r['paper']), (0, 'ok', 'ok', 'c', '2501.00009'))
        buf = io.StringIO()
        with mock.patch.object(desk.subprocess, 'run', fake_run(comments(), graphql=issue_body(body, 'github-actions'))), redirect_stdout(buf):
            code = desk.status('42', wait=False)
        self.assertEqual((code, json.loads(buf.getvalue())['status']), (3, 'pending'))

    def test_local_duplicate_does_not_open_issue(self):
        calls = []
        with mock.patch.object(desk, 'get', return_value=[dict(id='2501.00001')]), \
                mock.patch.object(desk.subprocess, 'run', fake_run('', calls)), redirect_stdout(io.StringIO()), \
                self.assertRaises(SystemExit) as e:
            desk.add(['https://arxiv.org/abs/2501.00001v2'], wait=False)
        self.assertEqual((e.exception.code, calls), (1, []))


class StatusMeaning(unittest.TestCase):
    """状态码旁边要有白话：参与者看到 refuted 不知道是什么意思。"""

    def test_glossary_matches_bot_replies(self):
        import ci
        for k, v in ci.STATUS_ZH.items():
            self.assertEqual(desk.CLAIM_STATUS.get(k), v, k)

    def test_mine_rows_carry_meaning(self):
        data = {'claims.json': {}, 'lean_credits.json': [], 'ai_usage.json': [],
                'lean.json': dict(forms={}, claims={
                    'A1.claim_1': dict(id='A1.claim_1', paper='2501.00001', user='me', status='proved'),
                    'A1.claim_2': dict(id='A1.claim_2', paper='2501.00001', user='me', status='pending')})}
        buf = io.StringIO()
        with mock.patch.object(desk, 'get', lambda name: data[name]), mock.patch.object(desk, 'JSON', True), redirect_stdout(buf):
            desk.mine('me')
        r = json.loads(buf.getvalue())
        rows = {x['claim']: x['meaning'] for x in r['done'] + r['waiting']}
        self.assertEqual(rows, {'A1.claim_1': desk.CLAIM_STATUS['proved'], 'A1.claim_2': desk.CLAIM_STATUS['pending']})
        buf = io.StringIO()
        with mock.patch.object(desk, 'get', lambda name: data[name]), redirect_stdout(buf):
            desk.mine('me')
        self.assertIn('含义：' + desk.CLAIM_STATUS['proved'], buf.getvalue())

    def test_status_glosses_review_states(self):
        body = '说明' + desk.BODY_SEP + '形式化通过\n\n<!-- desk-result {"kind": "formalise", "status": "ok", "id": "A1", "claims": ["A1.claim_14"]} -->'
        ai = comments(('github-actions[bot]', '审核\n\n<!-- desk-result {"kind": "ai-review", "status": "ok", '
                                              '"claims": {"A1.claim_14": "refuted"}, "why": {}, "next": "x"} -->'))
        buf = io.StringIO()
        with mock.patch.object(desk.subprocess, 'run', fake_run(ai, graphql=issue_body(body, 'github-actions'))), redirect_stdout(buf):
            desk.status('42', wait=True, timeout=0, then='ai-review')
        r = json.loads(buf.getvalue())
        self.assertEqual(r['review'], {'A1.claim_14': 'refuted'})
        self.assertEqual(r['meaning'], {'A1.claim_14': desk.CLAIM_STATUS['refuted']})
