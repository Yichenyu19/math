# 有界 spread 的平面凸位置

**王震（Zhen Wang）** · 中国矿业大学数学学院，江苏徐州 · [邮箱](mailto:w1957474816@gmail.com)

[English](README.md) · [论文 PDF](paper/Valtr.pdf) · [Lean 入口](formalization/PlanarCheck.lean) · [验证记录](verification/README.md) · [全部项目](../README.zh.md)

## 结果

对平面中 $n\ge 2$ 个不同点，令 $D$ 为最大距离与不同点之间最小距离之比。论文证明存在凸位置子集 $S$，满足

\[
|S|\ge \frac{(n/D)^{2/3}}{1\,310\,720}.
\]

不要求一般位置，子集外的点不受限制。

## 验证范围

Lean 明确写出距离比、凸包条件和两个下界声明。固定 $A>0$、$1/2<\gamma<1$ 时的匹配阶上界使用 Valtr 已有构造和论文中的参数调整，不是本仓库的 Lean 定理。

复放覆盖 29 个模块，分为 2 个和 27 个模块的两组。使用 Lean 4.24.0 和固定 Mathlib。本地 replay 不是远程 CI，也不是同行评审。

## 复现和引用

进入 `Valtr/formalization` 运行锁定依赖和 `python3 replay.py`。根目录 BibTeX 使用 `Wang2026Valtr`。
