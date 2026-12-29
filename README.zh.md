# 数学 · 王震（Zhen Wang）

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/cover-dark.svg">
  <img width="100%" src="assets/cover.svg" alt="王震的数学研究：证明、Lean 4 与计算">
</picture>

**证明 · Lean 4 · 计算**

[English](README.md)　/　**简体中文**

School of Mathematics, China University of Mining and Technology, Xuzhou, China

[w1957474816@gmail.com](mailto:w1957474816@gmail.com) · [复现检查](REPRODUCTION.zh.md) · [引用方式](CITATION.bib) · [发布验收报告](PUBLIC_RELEASE_REPORT.md)

我研究组合数学、代数、离散几何和数论。这个仓库把论文、Lean 形式化、有限计算和复现记录放在同一个公开索引里。

## Zenodo 预印本总目录

[查看所有已公开预印本、DOI 及材料](preprints/README.md)。每篇论文均附准确研究范围及 AI 参与说明；预印本尚未经过期刊同行评审。

## 有限域 Bateman–Horn

[项目说明](finite-field-prime-values/README.zh.md) · [24 页预印本](finite-field-prime-values/paper/inseparable-quadratics.pdf) · [Lean 入口](finite-field-prime-values/formalization/VerifyBH.lean) · [验证范围](finite-field-prime-values/verification/characteristic-two.md)

- **单个不可分二次式。** 在固定特征二有限域上，对满足条件的 (AF^2+B) 给出不可约值计数渐近。特别地，(F^2+T) 的主项为 (q^n/(2n))。
- **二元域上的特定双式。** 对一对明确的二次式，证明无穷多个相同输入使两式同时不可约。
- **一般多项式组。** 更大的研究稿仍有公开证明义务，不能把以上特例说成完整一般 BH。

## 代表性项目

| 项目 | 结果 | 证据范围 |
| --- | --- | --- |
| [Vizing 最大度七](https://github.com/Yichenyu19/Vizing-Average-Degree-Delta7) | (|E(G)|\ge 3|V(G)|+2) | R162 Lean 冻结证明和历史 Actions |
| [Greaves 加权筛](Greaves/README.zh.md) | 零亏损预测的反例构造 | Lean 声明和历史复验 |
| [Cohn 李代数](Cohn/README.zh.md) | 任意素特征下的非零核元 | 本地 Lean 内核复放 |
| [Valtr 平面 spread](Valtr/README.zh.md) | 凸位置子集下界 | 本地 Lean 下界和文献上界 |
| [Kronecker 系数](Kronecker/README.zh.md) | 广义单峰猜想的两个反例 | 有限 Lean 算术和两套精确程序 |
| [Latin tableaux](LTC/README.zh.md) | 单调性结果和有限反例 | 严格 Lean 编译及有限计算 |

## 证据规则

Lean 检查只适用于明确列出的声明。有限计算只检查指定输入。GitHub Actions 只证明它实际运行的提交和目标。任何这些都不能替代同行评审、发表或优先权判断。

## 授权与 AI 使用

math 没有选择统一的原创材料许可证。第三方说明仍按各自文件执行。各论文均披露了 AI 工具参与研究、形式化、计算或编辑的范围。AI 不是作者。

[English](README.md)
