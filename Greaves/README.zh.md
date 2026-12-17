# 整除计数与加权筛法的零亏损猜想

**王震** · 中国矿业大学数学学院 · 2026 年 12 月 17 日预印本

[中文论文](paper-zh/main.pdf) · [英文论文](paper/main.pdf) · [English guide](README.md) · [GitHub Actions 复验](https://github.com/Yichenyu19/math/actions/runs/49970810442)

知道每个正整数在一个集合里有多少个倍数，能否保证其中有一个素因子很少的数？本文在 Greaves 讨论的抽象加权筛法条件下给出反例。对充分大的固定 R，即使所有模数的计数误差都由同一个绝对常数控制，而且元素大小满足严格的指数限制，每个元素仍可有超过 R 个不同素因子。

- **定理 1 与推论 2** 给出全模数构造及其对零亏损猜想的推论。第 6 节解释为什么各个类别必须一起舍入。
- **命题 2.1** 是两种构造共用的概率分布定理。第 9 至 11 节给出证明。
- **定理 3** 用另一个集合精确匹配有限筛水平内的计数。这个集合没有全模数误差保证。

文中保留了 ChatGPT 对研究与写作的贡献说明。形式化核验的范围是相应的 Lean 命题。预印本尚未经外部同行评审。

[中文源文件](paper-zh/main.tex) · [编译说明](paper-zh/BUILD.md) · [Lean 复验步骤](formalization/README.md) · [定理与源码对照](evidence/manuscript-concordance/README.md)
