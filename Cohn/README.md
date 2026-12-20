# A nonzero kernel element for Cohn's Lie algebra in every prime characteristic

作者为 Zhen Wang（王震），School of Mathematics, China University of Mining and Technology, Xuzhou, China，w1957474816@gmail.com。

## 论文内容

论文主定理声称，对每个素数 p 和每个特征 p 的域，Cohn 三生成元李代数中的 Jacobson–Zassenhaus 元在李代数中非零，而在相应包络代数中为零。因此该代数不是 special。论文还给出维数至少为 3p−5 的纸面推论。

## 历史范围

本候选证明的是 Cohn 1963 原始例子的全素数版本。构造本身不宣称为 Math-Fusion 新发现，R02 归档提示其与 Cohn 的一般形式高度相关。论文引用 Cohn 1963 和 Bokut–Chen–Chen 2011，优先权表述保持谨慎。
## Lean 覆盖

formalization 形式化了 Cohn 的截断系数环、表示、Jacobson 递推、测试模型、非零性和 universal property。Verify.lean 显示定理类型和公理依赖。此次复跑得到 8 个本地模块，138 个安全声明和 93 个定理，未发现本地 axiom，主端点依赖 propext、Classical.choice、Quot.sound。

Lean 覆盖的是列出的端点和代数模型。维数 3p−5 推论、较短的非特殊性推导和完整论文叙述仍以纸面证明为准。

## 构建和复跑

项目固定 Lean 4.24.0 与 Mathlib commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7。在本目录安装对应 Lean 和依赖后运行 lake env python3 replay.py。verification/replay.txt 是本次空目录内核重放记录。该记录不是远程 CI 记录。

## AI 使用

AI 工具包括 OpenAI Codex（GPT-6）参与了论证开发、形式化检查和稿件编辑。论文把实际参与范围写在文末，并没有把 AI 列为作者。

