# 判断论文能不能用 Lean 审计（给侦察 Agent）

你的任务：逐篇读 `todo.jsonl` 里的论文，判断它的主要结论能不能**忠实地**写成 Lean 4 + Mathlib 的命题。你只做判断，不写 Lean，不写证明，不改审计台的任何文件。

## 输入

`todo.jsonl` 由 `python3 tools/add_screened.py todo` 生成。每行一篇：`arxiv`、`title`、`primary`（arXiv 主分类）、`abstract`。按顺序做，做多少交多少。

## 输出

写一个 `judgements.jsonl`，**每篇一行 JSON**，不要别的文字：

```json
{"arxiv": "1807.06376", "formalisable": true, "mathlib": ["SimpleGraph", "SimpleGraph.cycleGraph", "SimpleGraph.CliqueFree"], "claim": "对 n ≥ 4，圈与完全图的 Ramsey 数 r(C_n, K_4) 的精确值", "why": "只用到图、圈、团，Mathlib 都有"}
{"arxiv": "1904.09237", "formalisable": true, "mathlib": ["ConvexOn", "Real", "Finset.sum"], "claim": "构造反例证伪 Adam 的收敛性证明，并给出 AMSGrad 的在线凸优化遗憾上界", "why": "核心对象是有限维凸函数、梯度序列和求和不等式，Mathlib 零件齐全"}
{"arxiv": "1911.08265", "formalisable": false, "mathlib": [], "claim": "", "why": "主打强化学习实验系统（MuZero）在游戏基准上的表现，不含可形式化审计的严格数学定理"}
```

- `formalisable`：`true` 或 `false`。
- `mathlib`：写命题要用到的 **Mathlib 里真实存在的完整名字**（如 `Nat.Prime`、`ZMod`、`Finset.card`、`SimpleGraph.chromaticNumber`、`Matrix`、`ConvexOn`）。`true` 时至少写 1 个、最多 20 个。
- `claim`：一句话说要形式化的主要结论（中文）。
- `why`：一句话说理由；`false` 时写清缺什么。

## 判断标准（严格把关，拿不准就写 false）

写 `true` 必须同时满足：

1. 论文给出的是**严格证明的确定数学命题**：等式、不等式、存在性、分类、精确值、上下界、收敛界、遗憾界、隐私/鲁棒性界或不可能定理。
2. 主要结论里的核心对象，Mathlib 已经有定义，或者用 5–30 行辅助定义就能自包含写出（例如线性码/LCD 码/极化码、序列/布尔函数、图参数与图谱、有限博弈/拍卖/匹配、有限状态 MDP/老虎机、数字逻辑与量子稳定子码、显式凸优化与概率不等式）。
3. 不依赖 Mathlib 没有的大块前置理论，比如概形与上同调、模形式、朗兰兹纲领、Sobolev 空间与流体 PDE、随机微分方程、无限维流形、量子群等。

以下情况**一律写 `false`**：

- 实验、刷榜、新模型架构、经验规律、综述（survey）、立场报告、软件工具或数值仿真论文（哪怕主分类是 `cs.LG`、`cs.AI`、`stat.ML`、`econ.TH`、`quant-ph`）；
- 实证经济/金融回归、物理/器件/电路实测论文；
- 核心概念要先搭几百行前置理论才能定义；
- 摘要看不出具体已证明的数学结论是什么。

## 会被机器核对

- `mathlib` 里的每个名字都会在本地 Mathlib 源码里查一遍。**只要有一个查不到，这篇就算不合格**。不确定的名字不要写，编造的名字一查就会露馅。
- 编号不在 `todo.jsonl` 里、字段不全、不是合法 JSON 的行，会被直接丢掉。
- 放进待领池后，有人会真的去形式化。判成 `true` 却写不出来的论文，最后会被两个人标记为“暂时没法形式化”并移出待领池。所以宁可少判 `true`。

## 交付

把 `judgements.jsonl` 交给维护者。维护者运行：

```
python3 tools/add_screened.py add screened.jsonl judgements.jsonl --pr
```

这条命令会核对格式和 Mathlib 名字，把通过的论文（一次最多 500 篇）放进待领池，并开一个 PR。
