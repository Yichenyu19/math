# Cohn 李代数中的非零核元

**王震（Zhen Wang）** · 中国矿业大学数学学院，江苏徐州 · [邮箱](mailto:w1957474816@gmail.com)

[English](README.md) · [论文 PDF](paper/Cohn.pdf) · [Lean 形式化](formalization/CohnMain.lean) · [验证记录](verification/README.md) · [全部项目](../README.zh.md)

## 结果

对素数 (p) 和特征为 (p) 的域 (k)，论文研究 Cohn 的三生成元李代数。构造出的 Jacobson–Zassenhaus 元在李代数中非零，但被送到每个相应结合代数的交换子表示中为零，因此泛包络代数的标准映射有非零核。

构造归于 Cohn 1963。本文不声称构造原创，也不声称证明拥有第一优先权。

## 验证范围

Lean 形式化覆盖非零性、所有结合代数映射中的消失、不可嵌入性和表示的泛性质。核维数下界 (3p-5) 及论文中的简短推导仍是纸面证明。本地 replay 不是远程 CI，也不是同行评审。

## 复现和引用

进入 `Cohn/formalization`，使用锁定的 Lean 4.24.0、Mathlib 和 `replay.py`。引用时使用根目录 BibTeX 中的 `Wang2026Cohn`，代码请注明目录和 Git 提交。

AI 工具参与了论证开发、Lean 检查、稿件起草和编辑。