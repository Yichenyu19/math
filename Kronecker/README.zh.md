# 平移 Kronecker 系数的内部低谷

**王震（Zhen Wang）** · 中国矿业大学数学学院，江苏徐州 · [邮箱](mailto:w1957474816@gmail.com)

[English](README.md) · [论文 PDF](paper/Kronecker.pdf) · [Lean 检查](formalization/SmallCheck.lean) · [验证记录](verification/README.md) · [全部项目](../README.zh.md)

## 结果

论文给出 Amanov–Yeliussizov 三因子广义单峰猜想的两个反例。宽度六的低谷为 ((g_0,g_2,g_9)=(1,0,1))。宽度四的完整序列为

[
(1,2,6,5,6,2,1).
]

相同矩形的另一项猜想不在本文结论范围内。

## 证据边界

表示论分解和外幂论证属于论文。Lean 检查十一种循环类型的整数算术，并在给定系数数值的前提下推出非单峰。两套 Node.js 程序使用不同算法重算七个系数，并与同一证书比对。

## 复现和引用

进入 `Kronecker/formalization` 运行 Lean replay，再运行两个 Node.js 程序。根目录 BibTeX 使用 `Wang2026Kronecker`。引用时注明确切 Git 提交。