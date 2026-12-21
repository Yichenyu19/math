# 固定有限域上的 Bateman–Horn

[English](README.md)　/　**简体中文**

**王震（Zhen Wang）** · 中国矿业大学数学学院，江苏徐州 · [邮箱](mailto:w1957474816@gmail.com)

[单个不可分二次式预印本](paper/inseparable-quadratics.pdf) · [TeX](paper/inseparable-quadratics.tex) · [Lean 入口](formalization/VerifyBH.lean) · [验证记录](verification/characteristic-two.md) · [全部项目](../README.zh.md)

这里的“素数值”指不可约多项式。有限域保持固定，输入多项式的次数增长。本项目包含两个已经核验的特例，以及一个仍在研究中的一般多项式组草稿。

## 特征二上的单个不可分二次式

令 $K=\mathbb F_q$ 为特征二有限域。固定 $A,B\in K[T]$，满足 $A\ne0$、$\gcd(A,B)=1$，且 $B/A$ 在 $K(T)$ 中不是平方。固定输入首项系数 $\gamma\ne0$。令 $N(n)$ 统计次数为 $n$、首项为 $\gamma$，且 $AF^2+B$ 不可约的 $F$。则存在常数 $C>0$，使得

$$
|N(n)-M(n)|\le C M(n)\frac{(\log n)^3}{n^{1/3}},
$$

其中

$$
M(n)=\frac{q^n}{2n+\deg A}\prod_{P\mid A}(1-q^{-\deg P})^{-1}.
$$

特别地，$F^2+T$ 的主项为 $q^n/(2n)$，并且每个充分大的次数都有不可约值。

## 二元域上的一对固定二次式

对同一个输入 $B\in\mathbb F_2[T]$，定义

$$
\Gamma_0(B)=1+(T+1)B+T(T+1)^2B^2,
$$
$$
\Gamma_1(B)=1+TB+T^2(T+1)B^2.
$$

对每个奇数 $a\ge3$，至少有 $\varphi(2^a-1)/(2a)$ 个首一输入，次数为 $2^{a-1}-2$，使两式同时不可约。输出次数为 $2^a-1$。这是一条稀疏次数序列上的下界，不是每个次数的渐近公式。

## 一般多项式组仍未完成

[一般研究稿](paper/CP20-paper.pdf) · [论文状态](paper/STATUS.md) · [中文研究资料](docs/README.zh.md) · [证明义务](docs/证明义务.zh.md)

一般多项式组的同时不可约渐近仍有周期性、几何与上同调输入、中程估计和最终联合 Möbius 矩等缺口。现有 GitHub Actions 只检查 CP20.lean 的四个辅助声明，不等于一般主定理已完成。

## 复现与引用

[复现命令](verification/reproducibility.md) · [CFF](CITATION.cff) · [根目录 BibTeX](../CITATION.bib)。单个二次式预印本使用 `Wang2026Inseparable`，一般研究稿使用 `Wang2026FiniteFields`。请注明精确 Git 提交、模块和声明。AI 工具参与了研究、形式化和编辑。没有宣称发表、同行评审或优先权。
