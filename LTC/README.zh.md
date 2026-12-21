# Latin tableaux

**王震（Zhen Wang）** · 中国矿业大学数学学院，江苏徐州 · [邮箱](mailto:w1957474816@gmail.com)

[English](README.md) · [论文 PDF](paper/latin_tableaux.pdf) · [Lean 源码](lean/) · [验证记录](verification/README.md) · [全部项目](../README.zh.md)

## 结果

论文研究拉丁表格的两项单调性猜想。有限模型中有 (88>64) 的反例。另一项关于增加完整列的猜想给出乘法下界，并且对应的原始类型声明通过严格 Lean 编译。

有限反例使用可执行列表模型，尚未形式化它与原始关系定义的完整对应关系。论文尚未经外部同行评评审，也不宣称优先权。

## 复现和引用

进入 `LTC/lean`，使用 Lean 4.34.1 严格编译两个文件，然后从根目录运行两项 Python 检查。引用根目录 BibTeX 的 `Wang2026LatinTableaux`。