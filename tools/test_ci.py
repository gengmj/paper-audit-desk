"""审核规则的单元测试：python3 -m unittest tools/test_ci.py"""
import json, os, sys, tempfile, unittest
from unittest import mock
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import ci  # noqa: E402
import desk  # noqa: E402
os.environ['DESK_NO_ARXIV'] = '1'   # 测试不连 arXiv


def sub(user, issue, *claims):
    return dict(paper='2501.00001', user=user, issue=issue, at='2026-12-01T00:00:00Z', status='needs_check', rerun_ok=True,
                claims=[dict(label=l, status=st, severity=sev) for l, st, sev in claims])


class Rules(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        ci.DATA = Path(self.tmp.name)

    def tearDown(self):
        self.tmp.cleanup()

    def run_refresh(self, *subs):
        ci.save('submissions.json', list(subs))
        ci.save('claims.json', {})
        return ci.refresh()

    def test_labels_match_across_spellings(self):
        self.assertTrue(ci.same('Theorem 5.2', 'Thm 5.2 (proof)'))
        self.assertTrue(ci.same('Theorems 3.1 and 3.2', 'Theorem 3.2'))
        self.assertFalse(ci.same('Theorem 5.2 Case 1', 'Theorem 1'))
        self.assertFalse(ci.same('Lemma 2', 'Theorem 2'))

    def test_label_subitem_lists_and_ranges(self):
        # 列举、区间写法的每个子项都要认，不能只认第一个。
        for a, b in [('Theorem 1 (i)-(iii)', 'Theorem 1(ii)'), ('Theorem 1(i),(ii)', 'Theorem 1(ii)'),
                     ('Theorem 1 (i-iii)', 'Theorem 1(ii)'), ('Theorem 1(a) and 3', 'Theorem 3'),
                     ('Theorem 1.2 (1)', 'Theorem 1.2 (a)')]:   # 数字对字母：风格不同只按编号比
            self.assertTrue(ci.same(a, b), (a, b))
            self.assertEqual(ci.same(a, b), desk._same_label(a, b), (a, b))
        for a, b in [('Theorem 1(i),(ii)', 'Theorem 1(iii)'), ('Lemma 2.4 (ii)', 'Lemma 2.4 (iii)'),
                     ('Theorem 2(1), r=3', 'Theorem 1'), ('Theorem 4 (2)', 'Theorem 2'), ('Theorem 2.1', 'Theorem 2.10')]:
            self.assertFalse(ci.same(a, b), (a, b))   # 后两条：子项编号不能当成主编号，主定理分不再误发
            self.assertEqual(ci.same(a, b), desk._same_label(a, b), (a, b))

    def test_milder_severity_wins(self):
        self.assertEqual(ci.milder('实质性', '轻微'), '轻微')
        self.assertEqual(ci.milder('实质性', ''), '笔误')

    def test_no_fail_is_accepted(self):
        subs, claims = self.run_refresh(sub('a', 1, ('Theorem 1', 'pass', '无')))
        self.assertEqual((subs[0]['status'], subs[0]['points']), ('accepted', 1))
        self.assertEqual(claims['2501.00001']['status'], 'done')

    def test_single_fail_waits_for_second_person(self):
        with mock.patch.object(ci, 'CROSS_CHECK_OPEN', True):   # 停收前的规则
            subs, claims = self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性')))
        self.assertEqual((subs[0]['status'], subs[0]['points']), ('needs_check', 1))
        self.assertEqual(claims['2501.00001']['check'], ['Theorem 1'])

    def test_stopped_cross_check_closes_paper(self):
        # Python 停收后没人能交叉复核：直接结案，单人 fail 不确认，分数不变
        subs, claims = self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性')))
        self.assertEqual((subs[0]['status'], subs[0]['points'], subs[0]['unconfirmed']), ('accepted', 1, ['Theorem 1']))
        self.assertEqual(claims['2501.00001']['status'], 'done')

    def test_two_people_confirm(self):
        subs, claims = self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性')), sub('b', 2, ('Thm 1', 'fail', '轻微')))
        self.assertEqual([(s['status'], s['points']) for s in subs], [('accepted', 3), ('accepted', 3)])
        self.assertEqual(claims['2501.00001']['status'], 'done')

    def test_full_paper_leaves_lone_fail_unconfirmed(self):
        subs, claims = self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性')), sub('b', 2, ('Theorem 1', 'pass', '无')),
                                        sub('c', 3, ('Theorem 1', 'pass', '无')))
        self.assertEqual((subs[0]['status'], subs[0]['points'], subs[0]['unconfirmed']), ('accepted', 1, ['Theorem 1']))
        self.assertEqual(claims['2501.00001']['status'], 'done')

    def test_override(self):
        a = sub('a', 1, ('Theorem 1', 'fail', '实质性'))
        a['override'] = ['Theorem 1']
        subs, _ = self.run_refresh(a)
        self.assertEqual((subs[0]['status'], subs[0]['points']), ('accepted', 10))
        a['override'] = 'reject'
        subs, claims = self.run_refresh(a)
        self.assertEqual((subs[0]['status'], subs[0]['points']), ('rejected', 0))
        self.assertNotIn('2501.00001', claims)


    def test_bounty_multiplies_confirmed_points_only(self):
        ci.save('tasks.json', [dict(id='2501.00001', citations=120)])
        subs, _ = self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性')), sub('b', 2, ('Theorem 1', 'fail', '轻微')))
        self.assertEqual([s['points'] for s in subs], [9, 9])  # 轻微 3 分 × 3 倍
        ci.save('tasks.json', [dict(id='2501.00001', citations=60)])
        subs, _ = self.run_refresh(sub('a', 1, ('Theorem 1', 'pass', '无')))
        self.assertEqual(subs[0]['points'], 1)  # 没有确认问题：不乘
        self.assertEqual((ci.bounty(None), ci.bounty(49), ci.bounty(50), ci.bounty(100)), (1, 1, 2, 3))

    def test_recommender_scores_only_on_confirmed_substantive(self):
        ci.save('tasks.json', [dict(id='2501.00001', added_by='r')])
        self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '轻微')), sub('b', 2, ('Theorem 1', 'fail', '轻微')))
        self.assertNotIn('r', [b['user'] for b in ci.load('leaderboard.json', [])])
        self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性')), sub('b', 2, ('Theorem 1', 'fail', '实质性')))
        r = next(b for b in ci.load('leaderboard.json', []) if b['user'] == 'r')
        self.assertEqual((r['points'], r['clue_points'], r['recommended']), (0, ci.RECOMMEND_POINTS, 1))  # Python 时期的分权重 0


    def test_lean_queue_merges_both_auditors_and_reads_lean_state(self):
        claim = lambda cid, label, status, user, **kw: dict(id=cid, paper='2501.00001', label=label, status=status, user=user, **kw)
        ci.save('lean.json', dict(forms={}, claims={
            'A1.claim_1': claim('A1.claim_1', 'Theorem 1 (main)', 'refuted', 'x', checked=dict(at='t'), plain='p',
                                equiv=[dict(other='A2.claim_1')]),
            'A2.claim_1': claim('A2.claim_1', 'Thm 1', 'frozen', 'y'),
            'A1.claim_3': claim('A1.claim_3', 'Lemma 3', 'proved', 'x'),
            'A1.claim_4': claim('A1.claim_4', 'Lemma 4', 'retired', 'x')}))
        self.run_refresh(sub('a', 1, ('Theorem 1', 'fail', '实质性'), ('Lemma 2', 'fail', '笔误'), ('Lemma 3', 'fail', '笔误'), ('Lemma 4', 'fail', '笔误')),
                         sub('b', 2, ('Thm 1', 'fail', '轻微'), ('Lemma 2', 'fail', '笔误'), ('Lemma 3', 'fail', '笔误'), ('Lemma 4', 'fail', '笔误')),
                         sub('c', 3, ('Theorem 1', 'pass', '无')))
        q = ci.load('lean_queue.json', [])
        self.assertEqual([(x['label'], x['severity'], x['users'], x['issues'], x['lean']['status']) for x in q],
                         [('Theorem 1', '轻微', ['a', 'b'], [1, 2], 'lean_confirmed'), ('Lemma 2', '笔误', ['a', 'b'], [1, 2], 'queued'),
                          ('Lemma 3', '笔误', ['a', 'b'], [1, 2], 'claim_holds'), ('Lemma 4', '笔误', ['a', 'b'], [1, 2], 'queued')])
        self.assertEqual(q[0]['lean']['names'], ['A1.claim_1', 'A2.claim_1'])


class LeadsReopen(unittest.TestCase):
    """Python 时期审完、但历史线索还没人形式化的论文重新开放领取；线索被形式化后自动关上。"""
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        ci.DATA = Path(self.tmp.name)
        ci.ROOT = Path(self.tmp.name)
        ci.save('tasks.json', [dict(id='2501.00001'), dict(id='2501.00002')])
        lead = lambda u, i, sev: sub(u, i, ('Theorem 1', 'fail', sev), ('Lemma 2', 'pass', '无'))
        ci.save('submissions.json', [lead('a', 1, '实质性'), lead('b', 2, '实质性'),
                                     dict(sub('c', 3, ('Theorem 9', 'pass', '无')), paper='2501.00002'),
                                     dict(sub('d', 4, ('Theorem 9', 'pass', '无')), paper='2501.00002')])
        ci.save('claims.json', {})

    def tearDown(self):
        self.tmp.cleanup()

    def claim(self, title, user='x'):
        with mock.patch.dict(os.environ, ISSUE_TITLE=title, ISSUE_USER=user, ISSUE_BODY='', ISSUE_NUMBER='9'):
            ci.claim()
        return (ci.ROOT / 'comment.md').read_text(encoding='utf-8')

    def test_done_paper_with_queued_leads_is_claimable_and_reply_is_lean(self):
        _, claims = ci.refresh()
        self.assertEqual(claims['2501.00001']['status'], 'done')
        self.assertEqual(claims['2501.00001']['leads'], [dict(label='Theorem 1', severity='实质性')])
        self.assertNotIn('leads', claims['2501.00002'])
        self.assertIn('已经审完', self.claim('claim 2501.00002'))
        msg = self.claim('claim 2501.00001')
        self.assertIn('Theorem 1（参与者标注：实质性）', msg)
        self.assertIn('desk.py formalise 2501.00001', msg)
        self.assertNotIn('submit', msg)
        c = ci.load('claims.json', {})['2501.00001']
        self.assertEqual((c['status'], c['user'], c['lead_for']), ('claimed', 'x', [dict(label='Theorem 1', severity='实质性')]))

    def test_leads_close_once_formalised(self):
        ci.save('lean.json', dict(forms={}, claims={'A1.claim_1': dict(id='A1.claim_1', paper='2501.00001', label='Thm 1',
                                                                          status='pending', user='y')}))
        _, claims = ci.refresh()
        self.assertNotIn('leads', claims['2501.00001'])
        self.assertIn('已经审完', self.claim('claim 2501.00001'))

    def test_lead_rank(self):
        self.assertEqual([ci.lead_rank(c) for c in (dict(leads=[dict(severity='笔误'), dict(severity='实质性')]),
                                                    dict(leads=[dict(severity='笔误')]), dict(leads=[]), None)], [0, 1, 2, 2])

    def test_topic_of_fallback_supports_8_directions(self):
        self.assertEqual(ci.topic_of('Deep Learning with Differential Privacy'), 'ai')
        self.assertEqual(ci.topic_of('Optimal Auction Design'), 'econ')
        self.assertEqual(ci.topic_of('Elementary gates for quantum computation'), 'code')
        self.assertEqual(ci.topic_of('Boolean functions with low differential uniformity'), 'seq')
        self.assertEqual(ci.topic_of('Ramsey numbers of cycles'), 'graph')
        self.assertEqual(ci.topic_of('Small gaps between primes'), 'nt')
        self.assertEqual(ci.topic_of('Fast algorithms for communication complexity'), 'alg')


class Add(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        ci.DATA = Path(self.tmp.name)
        ci.ROOT = Path(self.tmp.name)
        ci.save('tasks.json', [dict(id='2501.00001', topic='nt')])
        ci.save('papers.json', [dict(id='2501.00002')])
        ci.save('submissions.json', [])
        ci.save('directions.json', [dict(id='nt', open=1), dict(id='code', open=0)])
        ci.save('overview.json', dict(open_tasks=1))
        self.meta = mock.patch.object(ci, 'arxiv_meta', return_value=dict(title='Cyclic codes over F_q', field='cs.IT', year=2025))
        self.dm = mock.patch.object(ci, 'in_deepmind', return_value=False)
        self.cit = mock.patch.object(ci, 'citations_of', return_value=150)
        for m in (self.meta, self.dm, self.cit):
            m.start(); self.addCleanup(m.stop)

    def tearDown(self):
        self.tmp.cleanup()

    def add(self, title, user='u', body='表 2 可疑'):
        with mock.patch.dict(os.environ, ISSUE_TITLE=title, ISSUE_USER=user, ISSUE_BODY=body, ISSUE_NUMBER='9'):
            ci.add()
        return (ci.ROOT / 'comment.md').read_text(encoding='utf-8')

    def test_new_paper_waits_in_proposals_not_in_pool(self):
        msg = self.add('add 2501.00009', body='高照省老师的论文，表 2 可疑')
        self.assertEqual(len(ci.load('tasks.json', [])), 1)          # 没进待领池
        p = ci.load('proposals.json', [])[0]
        self.assertEqual((p['id'], p['status'], p['topic'], p['user'], p['issue']), ('2501.00009', 'pending', 'code', 'u', 9))
        self.assertIn('"screen": "pending"', msg)
        self.assertTrue((ci.ROOT / 'comment.quiet').exists())

    def test_rejections_carry_reason(self):
        self.assertIn('"reason": "duplicate"', self.add('add 2501.00001'))
        self.assertIn('"reason": "audited"', self.add('add 2501.00002'))
        with mock.patch.object(ci, 'in_deepmind', return_value=True):
            self.assertIn('"reason": "deepmind"', self.add('add 2501.00003'))
        self.assertIn('"reason": "bad_id"', self.add('add something'))
        with mock.patch.object(ci, 'arxiv_meta', return_value=dict(title='Image classifier', field='cs.CV', year=2025)):
            self.assertIn('"reason": "category"', self.add('add 2501.00004'))
        with mock.patch.object(ci, 'arxiv_meta', return_value=None):
            self.assertIn('"reason": "not_found"', self.add('add 2501.00005'))
        with mock.patch.object(ci, 'arxiv_meta', side_effect=RuntimeError('arXiv 暂时连不上（503）')):
            self.assertIn('"status": "fault"', self.add('add 2501.00006'))
        self.assertEqual(ci.load('proposals.json', []), [])

    def test_pending_proposal_is_a_duplicate_and_daily_limit(self):
        self.add('add 2501.00009')
        self.assertIn('正在等审计台 AI', self.add('add 2501.00009', user='v'))
        with mock.patch.object(ci, 'MAX_ADDS_PER_DAY', 2):
            self.add('add 2501.00010')
            self.assertIn('"reason": "limit"', self.add('add 2501.00011'))
            self.assertIn('"status": "ok"', self.add('add 2501.00011', user='v'))


class Hollow(unittest.TestCase):
    def test_template_and_literal_compare_are_hollow(self):
        self.assertTrue(ci.hollow("print('CHECK pass ...')"))
        self.assertTrue(ci.hollow("assert r'L^3' != r'L^2'\nprint('CHECK fail x')"))

    def test_real_arithmetic_is_not_hollow(self):
        self.assertFalse(ci.hollow("s = 1 + 2\nprint('CHECK pass', s)"))
        self.assertFalse(ci.hollow("from fractions import Fraction as F\nassert F(1, 2) * 2 == 1\nprint('CHECK pass')"))



class BigSubmission(unittest.TestCase):
    """正文放不下（超过 65536 字）时，JSON 可以作为附件或放在自己的 Gist。"""
    J = '{"claims": [{"label": "T1", "status": "pass"}]}'

    def test_code_block_attachment_and_gist(self):
        urls = []
        def fetch(url):
            urls.append(url)
            if 'api.github.com/gists' in url:
                return json.dumps({'files': {'a.md': {'filename': 'a.md', 'content': 'x'},
                                             'r.json': {'filename': 'r.json', 'content': '', 'truncated': True, 'raw_url': 'RAW'}}})
            return self.J
        self.assertEqual(ci.extract('```json\n' + self.J + '\n```', 'u', fetch)['claims'][0]['label'], 'T1')
        ci.extract('见附件 [r.json](https://github.com/user-attachments/files/123/r.json)', 'u', fetch)
        ci.extract('https://gist.github.com/Alice/0123456789abcdef0123', 'alice', fetch)
        self.assertEqual(urls, ['https://github.com/user-attachments/files/123/r.json',
                                'https://api.github.com/gists/0123456789abcdef0123', 'RAW'])

    def test_attachment_beats_template_block_and_skips_lean_files(self):
        """网页模板的示例代码块没删、同时拖了 .lean.txt 和 .json 附件：取 .json 附件。"""
        body = ('[claims.lean.json](https://github.com/user-attachments/files/9/claims.lean.json)\n'
                '[m.json](https://github.com/user-attachments/files/8/m.json)\n'
                '```json\n{"claims": []}\n```\n')
        urls = []
        ci.extract(body, 'u', lambda u: urls.append(u) or self.J)
        self.assertEqual(urls, ['https://github.com/user-attachments/files/8/m.json'])

    def test_rejects_other_peoples_gist_and_wrong_types(self):
        with self.assertRaisesRegex(ValueError, '自己的账号'):
            ci.extract('https://gist.github.com/bob/0123456789abcdef0123', 'alice', lambda u: self.J)
        with self.assertRaisesRegex(ValueError, '.json 或 .txt'):
            ci.extract('https://github.com/user-attachments/files/1/x.zip', 'a', lambda u: self.J)
        with self.assertRaisesRegex(ValueError, '没有'):
            ci.extract('nothing here', 'a', lambda u: self.J)


class FetchText(unittest.TestCase):
    def test_cached_and_gist_falls_back_to_git_when_rate_limited(self):
        import urllib.error
        seen = []

        class Resp:
            def __enter__(self): return self
            def __exit__(self, *a): return False
            def read(self, n): return b'{"ok": 1}'

        def fake_open(req, timeout=None):
            seen.append((req.full_url, req.get_header('Authorization')))
            if 'gists/' in req.full_url:
                raise urllib.error.HTTPError(req.full_url, 403, 'rate limit exceeded', {}, None)
            return Resp()
        ci._FETCHED.clear()
        with mock.patch('urllib.request.urlopen', fake_open), mock.patch.dict(os.environ, {'GH_TOKEN': 't0k'}), \
                mock.patch.object(ci, '_gist_by_git', return_value='{"files": {}}') as by_git:
            ci._fetch_text('https://github.com/user-attachments/files/1/a.json')
            ci._fetch_text('https://github.com/user-attachments/files/1/a.json')     # 第二次走缓存
            self.assertEqual(ci._fetch_text('https://api.github.com/gists/0123456789abcdef0123'), '{"files": {}}')
            by_git.assert_called_once_with('0123456789abcdef0123')
        self.assertEqual(len(seen), 2)
        self.assertTrue(all(auth is None for _, auth in seen))    # 不带 token（GITHUB_TOKEN 读不了 Gist）
        ci._FETCHED.clear()


class TwoTrack(unittest.TestCase):
    def test_board_adds_lean_credits_and_keeps_tracks_apart(self):
        subs = [dict(user='a', status='accepted', points=10, confirmed=[dict(severity='实质性')], paper='p')]
        credits = [dict(user='a', kind='formalise', points=5), dict(user='b', kind='refute', points=60),
                   dict(user='b', kind='prove', points=3, count=3), dict(user='c', kind='bogus', points=99)]
        b = {x['user']: x for x in ci.board(subs, credits=credits)}
        self.assertEqual((b['a']['points'], b['a']['clue_points'], b['a']['lean_points']), (5, 10, 5))
        self.assertEqual((b['b']['points'], b['b']['lean']), (63, {'refute': 1, 'prove': 3}))
        self.assertNotIn('c', b)
        self.assertEqual([x['user'] for x in ci.board(subs, credits=credits)], ['b', 'a'])

    def test_early_ai4math_credits_do_not_count(self):
        credits = [dict(user='m', kind='formalise', points=5, source='AI4math'), dict(user='m', kind='refute', points=60, source='AI4math'),
                   dict(user='m', kind='formalise', points=5, source='desk')]
        b = {x['user']: x for x in ci.board([], credits=credits)}['m']
        self.assertEqual((b['points'], b['lean_points'], b['early_points'], b['lean']), (5, 5, 65, {'formalise': 1}))



class PoolVersion(unittest.TestCase):
    def test_pool_decides_version(self):
        lease = {'2501.00001': dict(user='alice', status='claimed', version='v3')}
        with mock.patch.object(ci, 'load', lambda name, default=None: lease if name == 'claims.json' else default), \
                mock.patch.object(ci, 'latest_version', lambda pid: 'v4'):
            self.assertEqual(ci.paper_version('2501.00001', 'Alice', 'v1'), 'v3')   # 领取时记下的版本，不管提交里写什么
            self.assertEqual(ci.paper_version('2501.00001', 'bob', 'v1'), 'v4')     # 别人：现查最新版
        with mock.patch.object(ci, 'load', lambda name, default=None: {}), mock.patch.object(ci, 'latest_version', lambda pid: None):
            self.assertEqual(ci.paper_version('2501.00001', 'bob', 'v2'), 'v2')     # 查不到才用提交里写的


if __name__ == '__main__':
    unittest.main()


class QualityGate(unittest.TestCase):
    def lean(self, verdicts, frozen=0):
        claims = {}
        for i, v in enumerate(verdicts):
            claims[f'A{i}.claim_1'] = dict(user='w', paper=f'p{i}', status='frozen' if i < frozen else ('disputed' if v == 'problem' else 'pending'),
                                           reviews=[dict(user='desk-ai', verdict=v, at=f't{i:03d}')])
        return dict(claims=claims, forms={})

    def test_low_quality_limits_new_papers(self):
        bad = self.lean(['problem'] * 8 + ['ok'] * 4, frozen=0)
        self.assertEqual(ci.quality(bad, 'W'), (12, 8))
        self.assertIn('超过一半', ci.quality_gate(bad, 'w', 'new'))
        good = self.lean(['problem'] * 3 + ['ok'] * 9)
        self.assertIsNone(ci.quality_gate(good, 'w', 'new'))           # 过半才限
        few = self.lean(['problem'] * 6)
        self.assertIsNone(ci.quality_gate(few, 'w', 'new'))            # 审过不到 10 条不限
        fixed = self.lean(['problem'] * 8 + ['ok'] * 4, frozen=12)
        fixed['claims'] = {k: dict(v, status='frozen') if i >= 4 else v for i, (k, v) in enumerate(fixed['claims'].items())}
        stuck = ci.unresolved_papers(fixed, 'w')
        self.assertEqual(len(stuck), 0)
        self.assertIsNone(ci.quality_gate(fixed, 'w', 'new'))          # 没过审的论文不到 5 篇：照常

    def test_coverage_ignores_non_core_results(self):
        f = dict(coverage=dict(
            results=['Theorem 1', 'Main Theorem 2', 'Lemma 3', 'Proposition 4', 'Corollary 5',
                     'Example 6', 'Remark 7', 'Fact 8', 'Claim 9', 'Eq. (10)', 'PR1', 'Reduction 2', 'Example after Theorem 1'],
            missing=['Corollary 5', 'Example 6', 'Remark 7', 'Fact 8', 'Claim 9', 'Eq. (10)', 'PR1', 'Reduction 2', 'Example after Theorem 1'],
        ))
        frac, miss = ci.coverage(f)
        self.assertEqual(miss, ['Corollary 5'])
        self.assertAlmostEqual(frac, 4 / 5)

    def test_quality_excludes_collateral_intended_and_caps_per_paper(self):
        claims = {}
        # 同一篇大论文的 20 条 problem，最多只占窗口 QUALITY_PER_PAPER（5）条
        for i in range(20):
            claims[f'A1.claim_{i}'] = dict(user='w', paper='big', label=f'Lemma {i}', status='disputed',
                                           reviews=[dict(user='desk-ai', verdict='problem', note='写错了', at=f't{i:03d}')])
        # 历史连坐（本身没问题）和 (intended) 命题不计入质量闸门
        claims['A2.claim_1'] = dict(user='w', paper='p2', label='Theorem 1', status='disputed',
                                    reviews=[dict(user='desk-ai', verdict='problem', note='覆盖不全，整份退回（漏了 Lemma 2）', at='u1')])
        claims['A2.claim_2'] = dict(user='w', paper='p2', label='Theorem 1 (intended)', status='disputed',
                                    reviews=[dict(user='desk-ai', verdict='problem', note='没有按印刷版写', at='u2')])
        # 连坐但标注了「这条本身也有问题」的照算
        claims['A2.claim_3'] = dict(user='w', paper='p2', label='Lemma 2', status='disputed',
                                    reviews=[dict(user='desk-ai', verdict='problem', note='覆盖不全，整份退回（漏了 Lemma 3）；这条本身也有问题：少了条件', at='u3')])
        # 另外 6 篇正常过审的论文
        for i in range(6):
            claims[f'A{10 + i}.claim_1'] = dict(user='w', paper=f'ok{i}', label='Theorem 1', status='frozen',
                                                reviews=[dict(user='desk-ai', verdict='ok', note='', at=f'v{i}')])
        n, bad = ci.quality(dict(claims=claims, forms={}), 'w')
        self.assertEqual((n, bad), (12, 6))       # big 占 5 + p2 占 1 + ok 占 6；6/12 未超过一半
        self.assertIsNone(ci.quality_gate(dict(claims=claims, forms={}), 'w', 'new'))

    def test_unsolved_statement_cap_blocks_spam_not_normal_flow(self):
        forms = {f'A{i}': dict(id=f'A{i}', paper=f'p{i}', user='w', package=True) for i in range(10)}
        claims = {f'A{i}.claim_1': dict(id=f'A{i}.claim_1', form=f'A{i}', paper=f'p{i}', user='w', status='frozen', reviews=[])
                  for i in range(10)}
        lean = dict(forms=forms, claims=claims)
        msg = ci.quality_gate(lean, 'w', 'new')
        self.assertIsNotNone(msg)
        self.assertIn('solve ', msg)
        # 其中一篇交了证明后降到 9 篇（< 10），立刻放行
        lean['claims']['A0.claim_1']['status'] = 'proved'
        self.assertIsNone(ci.quality_gate(lean, 'w', 'new'))
