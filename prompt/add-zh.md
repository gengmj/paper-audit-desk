# 给论文审计台推荐论文（给 AI 助手）

你在帮论文审计台找**还没人审过、能用 Lean 审计**的数学或理论计算机论文。只用审计台的命令行 `desk.py`（`curl -O https://lizaixi01.github.io/paper-audit-desk/tools/desk.py`，第一次先 `python3 desk.py login`），用用户自己的 GitHub 账号提交。

## 怎么推荐

```
python3 desk.py add <arXiv 编号或链接> "一句话：哪条结论值得查" --wait --json
```

- 机器人当场检查：编号、是否已在待领池或审过、Google DeepMind formal-papers 是否已形式化、arXiv 主分类是不是数学或离散、理论计算机。不合格返回 `status: rejected` 和 `reason`（`duplicate` / `audited` / `deepmind` / `category` / `not_found` / `bad_id` / `limit`）。
- 通过后审计台 AI 读摘要，判断主要结论能不能忠实地写成 Lean 4 + Mathlib 命题，并在 Mathlib 源码里核对要用的定义。`--wait` 会等到它的判断（通常一小时内）：`status: ok` 表示已进待领池，`claim` 是要形式化的结论；`rejected` 的 `why` 写了原因。
- `status: fault` 是机器问题（比如 arXiv 连不上），过一会儿重交同一条命令。

## 挑什么样的论文

AI 判 true 要同时满足：论文有严格证明的确定数学定理（等式、不等式、存在性、分类、精确值、上下界、收敛/遗憾/隐私/鲁棒性界、不可能定理）；核心对象 Mathlib 已有或 5–30 行就能自包含定义；不依赖 Mathlib 缺失的大块前置理论。数学、理论计算机、纯理论 AI（优化收敛、泛化界、差分隐私、鲁棒性认证、表达能力、RL 遗憾界、社会选择对齐）、经济博弈与机制设计、量子信息与编码、控制论稳定性里**有明确数学定理**的高引论文都很适合；实验刷榜、综述、实证回归、电路/器件实测和需要大块新理论的不要推荐。

## 规矩

- 推荐理由会和 AI 写的结论一起显示在待领池里，写清楚哪条结论值得查、为什么。
- 每人每天最多 100 篇。被判不收的，只有能补充说明哪条结论能写成 Lean 时再推荐。
- 不联系论文作者，不在别处公开没确认的结果（见 [AUDIT_STANDARD.md](https://github.com/lizaixi01/paper-audit-desk/blob/main/AUDIT_STANDARD.md)）。
