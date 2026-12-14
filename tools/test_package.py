"""审计包：每条命题附证明、反例或写明 open（至少附带 1 条证明或反例）；逐条审核冻结，不因漏条整份退回。"""
import sys, unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parent))
import lean_check  # noqa: E402
import lean_desk  # noqa: E402
import test_ai_desk as ai  # noqa: E402
import test_lean_desk as base  # noqa: E402

LEAN = '''import Mathlib

def claim_1 : Prop := ∀ n : ℕ, 1 < n → ∃ p, Nat.Prime p ∧ p ∣ n

def claim_2 : Prop := ∀ n : ℕ, n ^ 2 < 10

def claim_3 : Prop := ∀ n : ℕ, n + 0 = n
'''
PROVE_1 = '\ntheorem prove_claim_1 : claim_1 := by\n  intro n h\n  exact ⟨n.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd n⟩\n'
REFUTE_2 = '\ntheorem refute_claim_2 : ¬ claim_2 := fun h => by have := h 4; omega\n'
OPEN_3 = '证明要用论文第 3 节的估计，Mathlib 没有；反例在 n ≤ 1000 内搜过，没有'


def meta(open3=OPEN_3, n=3):
    claims = [dict(name=f'claim_{i}', label=['Theorem 1', 'Lemma 2', 'Lemma 3'][i - 1], original='…') for i in range(1, n + 1)]
    if open3 is not None and n >= 3:
        claims[2]['open'] = open3
    return dict(version='v2', claims=claims)


def body(m, src):
    import json
    return '```json\n' + json.dumps(m, ensure_ascii=False) + '\n```\n```lean\n' + src + '```'


class Preflight(unittest.TestCase):
    def test_bom_and_import_hint(self):
        src = '\ufeffimport Mathlib\n'
        hits = lean_check.guard_detailed(src)
        self.assertEqual([h['rule'] for h in hits], ['bom'])
        self.assertEqual((hits[0]['line'], hits[0]['col'], hits[0]['snippet']), (1, 1, 'import Mathlib'))
        self.assertIn('UTF-8 BOM', lean_check.guard(src)[0])
        self.assertTrue(any(h['rule'] == 'control' for h in lean_check.guard_detailed('import Mathlib\n-- \ufeff')))
        self.assertTrue(any(h['rule'] == 'missing_import' for h in lean_check.guard_detailed('\ufeffdef x := 1')))
        for module in ('MethodLoop', 'Mathlib2'):
            hit = next(h for h in lean_check.guard_detailed('\ufeffimport ' + module) if h['rule'] == 'import')
            self.assertEqual(hit['col'], 9)
            self.assertIn('私有或本地辅助库请将所需引理内联', hit['message'])

    def test_semantic_warnings(self):
        nat = 'def claim_1 : Prop := ∀ k : ℕ, (2 : ℝ) ^ (k - 1) > 0'
        log = 'def claim_2 : Prop := ∀ τ : ℝ, 0 < τ → τ < 1 → 1 / Real.log ((1 - τ) / τ) > 0'
        prod = "def claim_3 : Prop := ∀ f : ℕ → ℝ, ∏' n, f n = 1"
        for src, message in ((nat, '自然数减法'), (log, '分母中出现'), (prod, 'Multipliable')):
            with self.subTest(src=src):
                warnings = lean_check.preflight_warnings('import Mathlib\n' + src)
                self.assertEqual(len(warnings), 1)
                self.assertIn(message, warnings[0])
                self.assertIn('第 2 行', warnings[0])
                self.assertEqual(lean_check.preflight_warnings('-- ' + src), [])
                self.assertEqual(lean_check.preflight_warnings('/- ' + src + ' -/'), [])
                self.assertEqual(lean_check.preflight_warnings(src.replace('def claim_', 'theorem prove_claim_')), [])
        for guard in ('0 < k', 'k > 0', '1 ≤ k', 'k ≥ 1', 'k ≠ 0', '0 ≠ k', 'Pos k', 'NeZero k'):
            self.assertEqual(lean_check.preflight_warnings(nat.replace('(2 : ℝ)', guard + ' → (2 : ℝ)')), [])
        self.assertEqual(lean_check.preflight_warnings(nat.replace('(k - 1)', '((k : ℤ) - 1)')), [])
        self.assertEqual(lean_check.preflight_warnings(log.replace('1 /', 'Real.log ((1 - τ) / τ) ≠ 0 → 1 /')), [])
        self.assertEqual(lean_check.preflight_warnings(prod.replace("∏'", "Multipliable f → ∏'")), [])
        self.assertEqual(len(lean_check.preflight_warnings(nat + '\n' + log + '\n' + prod)), 3)

    def test_warnings_fast_on_long_identifiers(self):
        # 2 MiB 级的形式化里有很长的标识符串；变量名匹配曾在这里平方级回溯，单个文件跑 18 秒
        import time
        src = 'import Mathlib\ndef claim_1 : Prop := ' + 'a' * 200000 + ' = 0\n'
        t = time.time()
        lean_check.preflight_warnings(src)
        self.assertLess(time.time() - t, 2)


class Rule(unittest.TestCase):
    """lean_check.package_problems：CI 和 desk.py lean-check 共用。"""

    def test_statement_first_without_proofs_or_open_is_allowed(self):
        self.assertEqual(lean_check.package_problems(meta(), LEAN + PROVE_1 + REFUTE_2), [])
        # 先交纯陈述过审（不附证明也不写 open）直接放行
        self.assertEqual(lean_check.package_problems(meta(open3=None), LEAN), [])
        self.assertEqual(lean_check.package_problems(meta(open3=None), LEAN + PROVE_1 + REFUTE_2), [])

    def test_open_must_say_where_it_got_stuck(self):
        p = lean_check.package_problems(meta(open3='做不出'), LEAN + PROVE_1 + REFUTE_2)
        self.assertTrue(any('claim_3' in x for x in p))

    def test_batch_solution_problems_checks_presence_dups_and_polarity(self):
        self.assertTrue(any('没有找到' in x for x in lean_check.batch_solution_problems('import Mathlib\n')))
        dup = 'import Mathlib\ntheorem prove_claim_1 : True := trivial\ntheorem refute_claim_1 : ¬ False := by simp\n'
        self.assertTrue(any('最多附一个' in x for x in lean_check.batch_solution_problems(dup)))
        rev = 'import Mathlib\ntheorem prove_claim_1 : ¬ Audit.A10.claim_1 := by trivial\n'
        self.assertTrue(any('否定类型' in x for x in lean_check.batch_solution_problems(rev)))
        good = 'import Mathlib\ntheorem prove_claim_1 : Audit.A10.claim_1 := by trivial\ntheorem refute_claim_2 : ¬ Audit.A10.claim_2 := by trivial\n'
        self.assertEqual(lean_check.batch_solution_problems(good), [])

    def test_all_skipped_is_not_checked(self):
        self.assertEqual(lean_check.package_problems(dict(claims=[], skipped=[dict(label='T1', why='x')]), ''), [])

    def test_reversed_attachment_polarity(self):
        for negation in ('¬ claim_1', 'Not claim_1', 'Not (claim_1)'):
            with self.subTest(negation=negation):
                src = LEAN + f'\ntheorem prove_claim_1 :\n  /- 目标 -/ {negation} := by trivial\n'
                src += 'theorem refute_claim_2 : claim_2 := by trivial\n'
                self.assertEqual(lean_check.package_problems(meta(), src), [
                    'prove_claim_1 写成了否定类型 ¬ claim_1，若为反例请改名为 refute_claim_1',
                    'refute_claim_2 写成了正向类型 claim_2，若为证明请改名为 prove_claim_2，若为反例请写 ¬ claim_2',
                ])

    def test_attachment_polarity_ignores_comments_and_accepts_refutation_forms(self):
        src = LEAN + '''
/- /- 嵌套注释 -/
theorem prove_claim_1 : ¬ claim_1 := by trivial
theorem refute_claim_2 : claim_2 := by trivial
-/
-- theorem refute_claim_2 : claim_2 := by trivial
'''
        for target in ('¬ claim_2', 'Not claim_2', 'claim_2 /- 前提 -/ → False'):
            with self.subTest(target=target):
                refute = f'\ntheorem refute_claim_2 : {target} := by trivial\n'
                self.assertEqual(lean_check.package_problems(meta(), src + PROVE_1 + refute), [])

    def test_attachment_polarity_does_not_infer_complex_types(self):
        src = LEAN + '\ntheorem prove_claim_1 : ¬ claim_1 → False := by trivial\n'
        self.assertEqual(lean_check.package_problems(meta(), src + REFUTE_2), [])


class Diagnostics(unittest.TestCase):
    def test_guard_detailed_uses_original_line_and_column_with_crlf(self):
        src = ('\r\nimport Mathlib\r\n  import Mathlib.Data.Nat.Basic\r\n'
               '  import Bad.Module\r\n\r\n  -- α sorry "x"\r\n  #eval 1\r\n')
        hits = lean_check.guard_detailed(src)
        self.assertEqual([(p['line'], p['col'], p['snippet']) for p in hits], [
            (4, 10, 'import Bad.Module'),
            (6, 14, '-- α sorry "x"'),
            (6, 16, '-- α sorry "x"'),
            (6, 8, '-- α sorry "x"'),
            (7, 3, '#eval 1'),
        ])
        self.assertEqual(hits[3], dict(rule='forbidden_word', message='禁止使用 sorry',
                                      line=6, col=8, snippet='-- α sorry "x"'))
        self.assertEqual(lean_check.split_imports(src),
                         (['Mathlib', 'Mathlib.Data.Nat.Basic', 'Bad.Module'], '  -- α sorry "x"\n  #eval 1\n'))

    def test_guard_preserves_messages_and_merges_first_three_hit_lines(self):
        src = 'import Mathlib\n\n  -- sorry sorry\n  -- sorry\n  -- sorry\n  -- sorry\n  #print x\n'
        self.assertEqual(lean_check.guard(src), [
            '禁止使用 sorry（第 3、4、5 行，首处第 3 行第 6 列：-- sorry sorry）',
            '禁止使用 #命令（#eval、#print 等）（第 7 行第 3 列：#print x）',
        ])

    def test_guard_detailed_truncates_snippets_and_preserves_unlocated_messages(self):
        src = '\n  -- \u200b' + 'x' * 80
        with mock.patch.object(lean_check, 'MAX_BYTES', 10):
            hits = lean_check.guard_detailed(src)
            self.assertEqual(lean_check.guard(src)[::2], ['文件超过 2 MiB', '开头至少要有一行 import Mathlib'])
        self.assertEqual([(p['line'], p['col'], len(p['snippet'])) for p in hits],
                         [(None, None, 0), (2, 6, 80), (None, None, 0)])

    def test_guard_detailed_reports_each_bad_option_and_attribute(self):
        src = ('import Mathlib\n\n  set_option pp.all true\n  @[instance] def x := 1\n'
               'set_option\n  maxRecDepth 200\n  in\n@[local simp] theorem t : True := trivial\n'
               '  set_option maxHeartbeats 42\n  @[inline] def y := 2\n')
        self.assertEqual([(p['rule'], p['line'], p['col']) for p in lean_check.guard_detailed(src)],
                         [('set_option', 3, 3), ('set_option', 9, 3), ('attribute', 4, 3), ('attribute', 10, 3)])

    def test_solution_error_suggests_renaming_a_real_theorem(self):
        src = ('import Mathlib\n\n/-\ntheorem solution : True := trivial\n-/\n'
               'theorem helper : True := trivial\ntheorem counterexample : True := trivial\n')
        with mock.patch.object(lean_check, 'compile_and_query') as compile_lean:
            result = lean_check.check_solution(10, 'True', src, [])
        compile_lean.assert_not_called()
        self.assertFalse(result['ok'])
        self.assertFalse(result['fault'])
        self.assertEqual(result['errors'], ['正文里要有 theorem solution : <目标> := …'
                                            '（检测到 theorem counterexample，请将其改名为 theorem solution 并核对目标类型）'])


class Flow(base.FlowBase):
    """提交、审核、退回的整条路，审计包规则打开；巡检借用 test_ai_desk 的 sweep。"""
    PACKAGE = True
    sweep = ai.OneShot.sweep

    def test_statement_first_then_batch_solve_straight_line(self):
        # 第一步：先只交纯陈述（0 证明、不写 open）→ 审核冻结后 next 直接指向 solve A10
        out = self.act('formalise 2501.00001', body(meta(open3=None), LEAN), 'alice', 10)
        self.assertIn('"status": "ok"', out)
        cov = dict(results=['Theorem 1', 'Lemma 2', 'Lemma 3'], missing=[])
        model = ai.Model(review={f'claim_{i}': ai.REVIEW_OK for i in (1, 2, 3)}, coverage=cov)
        _, notes = self.sweep(model, limits=dict(second=0, judge=0, hunt=0))
        self.assertEqual([self.claim(f'A10.claim_{i}')['status'] for i in (1, 2, 3)], ['frozen'] * 3)
        msg = next(n['text'] for n in notes if n['issue'] == 10)
        self.assertIn('solve A10 proofs.lean', msg)
        # 第二步：用 solve A10 一次批量交完 prove_claim_1 + refute_claim_2（无需一条一个 issue）
        proofs = ('```lean\nimport Mathlib\nimport Audit.A10\n'
                  'theorem prove_claim_1 : Audit.A10.claim_1 := by trivial\n'
                  'theorem refute_claim_2 : ¬ Audit.A10.claim_2 := by trivial\n```')
        out2 = self.act('solve A10', proofs, 'alice', 20)
        self.assertIn('"status": "ok"', out2)
        self.assertIn('批量证明/证伪通过', out2)
        self.assertEqual(self.claim('A10.claim_1')['status'], 'proved')
        self.assertEqual(self.claim('A10.claim_2')['status'], 'refuted')
        self.assertEqual(self.claim('A10.claim_3')['status'], 'frozen')
        self.assertEqual(self.claim('A10.claim_1')['result']['module'], 'Sub.S20')
        # 重复提交已解决的命题会被 precheck 拒收
        out3 = self.act('solve A10', proofs, 'bob', 21)
        self.assertIn('"status": "rejected"', out3)
        self.assertIn('已经被证明', out3)
        # 别人也可以用 solve A10 接力剩余的 frozen 命题
        relay = '```lean\nimport Mathlib\nimport Audit.A10\ntheorem prove_claim_3 : Audit.A10.claim_3 := by trivial\n```'
        out4 = self.act('solve A10', relay, 'bob', 22)
        self.assertIn('"status": "ok"', out4)
        self.assertEqual((self.claim('A10.claim_3')['status'], self.claim('A10.claim_3')['result']['user']), ('proved', 'bob'))

    def test_short_open_is_rejected_before_any_ai(self):
        out = self.act('formalise 2501.00001', body(meta(open3='太难'), LEAN + PROVE_1 + REFUTE_2), 'alice', 10)
        self.assertIn('claim_3', out)
        self.assertIn('"status": "rejected"', out)
        self.assertEqual(lean_desk.state()['forms'], {})

    def test_full_package_resolves_on_freeze_and_only_open_is_hunted(self):
        out = self.act('formalise 2501.00001', body(meta(), LEAN + PROVE_1 + REFUTE_2), 'alice', 10)
        self.assertIn('"status": "ok"', out)
        s = lean_desk.state()
        self.assertTrue(s['forms']['A10']['package'])
        self.assertEqual(s['claims']['A10.claim_3']['open'], OPEN_3)
        cov = dict(results=['Theorem 1', 'Lemma 2', 'Lemma 3'], missing=[])
        model = ai.Model(review={f'claim_{i}': ai.REVIEW_OK for i in (1, 2, 3)}, coverage=cov)
        res, _ = self.sweep(model, limits=dict(second=0, judge=0))
        self.assertEqual({c: self.claim(c)['status'] for c in ('A10.claim_1', 'A10.claim_2', 'A10.claim_3')},
                         {'A10.claim_1': 'proved', 'A10.claim_2': 'refuted', 'A10.claim_3': 'frozen'})
        self.assertEqual([r['claim'] for r in res['results'] if r['kind'] == 'hunt'], ['A10.claim_3'])

    def test_proof_scores_only_after_blind_second_is_equivalent(self):
        self.act('formalise 2501.00001', body(meta(), LEAN + PROVE_1 + REFUTE_2), 'alice', 10)
        cov = dict(results=['Theorem 1', 'Lemma 2', 'Lemma 3'], missing=[])
        model = ai.Model(review={f'claim_{i}': ai.REVIEW_OK for i in (1, 2, 3)}, coverage=cov)
        self.sweep(model, limits=dict(second=0, judge=0, hunt=0))
        s = lean_desk.state()
        self.assertEqual(self.claim('A10.claim_1')['status'], 'proved')
        self.assertNotIn('audit', [r['kind'] for r in lean_desk.credits(s)])   # 证明还没过等价：只算证完 1/3，不算审完
        # 证伪的先写第二版，证明成立的也排进去
        self.assertEqual([c['id'] for c in ai.ai_desk.todo(s)[1]], ['A10.claim_2', 'A10.claim_1'])
        res, notes = self.sweep(model, limits=dict(judge=0, hunt=0))
        self.assertEqual(sorted(r['claim'] for r in res['results'] if r['kind'] == 'second'), ['A10.claim_1', 'A10.claim_2'])
        self.assertTrue(self.claim('A10.claim_1')['equiv'])
        rows = [(r['kind'], r['points']) for r in lean_desk.credits(lean_desk.state())]
        self.assertIn(('audit', 20), rows)                                    # 等价通过：证完 2/3，审完一篇
        self.assertTrue(any('证明现在生效' in n['text'] for n in notes))

    def test_missing_result_still_freezes_valid_claims_and_allows_appeal(self):
        self.act('formalise 2501.00001', body(meta(), LEAN + PROVE_1 + REFUTE_2), 'alice', 10)
        cov = dict(results=['Theorem 1', 'Lemma 2', 'Lemma 3', 'Theorem 4', 'Example 5'],
                   missing=['Theorem 4', 'Example 5'])
        bad = dict(ai.REVIEW_OK, verdict='problem', note='范围写窄了')
        model = ai.Model(review={'claim_1': ai.REVIEW_OK, 'claim_2': ai.REVIEW_OK, 'claim_3': bad}, coverage=cov)
        res, notes = self.sweep(model, limits=dict(second=0, judge=0, hunt=0))
        # 漏了 Theorem 4 不再整份退回：合格的 claim_1/claim_2 立刻冻结生效，只有真有问题的 claim_3 是 disputed
        self.assertEqual([self.claim(f'A10.claim_{i}')['status'] for i in (1, 2, 3)],
                         ['proved', 'refuted', 'disputed'])
        msg = next(n['text'] for n in notes if n['issue'] == 10)
        self.assertIn('Theorem 4', msg)
        self.assertNotIn('Example 5', msg)       # 非四类主结论不计入 missing
        self.assertNotIn('一条都没有冻结', msg)
        # 真正被判 disputed 的单条照常可以申请复审
        out = self.act('appeal A10.claim_3', '', 'alice', 11)
        self.assertIn('"status": "ok"', out)


if __name__ == '__main__':
    unittest.main()
