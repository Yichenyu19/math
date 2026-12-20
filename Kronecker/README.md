# Interior dips in shifted Kronecker coefficients

作者为 Zhen Wang（王震），School of Mathematics, China University of Mining and Technology, Xuzhou, China，w1957474816@gmail.com。

## 论文内容

论文给出 Amanov–Yeliussizov 广义单峰猜想的两个反例。宽度六的例子把决定性系数降到 S6 的角色内积并得到 1,0,1 的三项障碍。宽度四的例子由两套独立整数程序得到完整数列 1,2,6,5,6,2,1。论文明确区分广义猜想和相同矩形的另一猜想。

## Lean 覆盖

formalization/SmallCheck.lean 无公理地核对 S6 类大小、角色值、贡献和为零，并核对局部低谷推出非单峰。此次复跑得到 1 个本地模块，34 个安全声明和 20 个定理，未发现本地 axiom。两套程序在 computation 中，verification 保存端点、递归和复跑记录。

Lean 没有形式化全部表示论分块论证，也没有替代宽度四的两套程序。计算结果由两套独立递推实现和证书交叉核对。

## 构建和复跑

项目固定 Lean 4.24.0，仅使用 Std。运行 lake env python3 replay.py 可做 Lean 内核复跑。node computation/verify.mjs 和 node computation/jacobi-trudi.mjs 可重算两套程序。verification/replay.txt 是本次记录。

## AI 使用

AI 工具包括 OpenAI Codex（GPT-6）参与了论证开发、角色计算准备与测试、有限 Lean 检查和稿件编辑。论文把实际参与范围写在文末，并没有把 AI 列为作者。
