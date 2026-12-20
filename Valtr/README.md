# Convex position in planar point sets with bounded spread

作者为 Zhen Wang（王震），School of Mathematics, China University of Mining and Technology, Xuzhou, China，w1957474816@gmail.com。

## 论文内容

论文给出平面 n 点集的凸位置子集下界 (n/D)^(2/3) / 1,310,720，其中 D 是最大距离与最小距离之比，不要求一般位置。结合 Valtr 的已有构造，论文得到固定 A>0 和 1/2<gamma<1 时的平面阶 Theta(n^(2(1-gamma)/3))。

## Lean 覆盖

formalization 形式化了质量估计、删除短命中、暴露凸点、参数缩放、主下界和固定指数推论。PlanarCheck.lean 明确展开距离比和凸包外点条件。此次复跑得到 27 个本地模块，252 个安全声明和 195 个定理，未发现本地 axiom，主端点依赖 propext、Classical.choice、Quot.sound。

已有文献中的 Valtr 上界、任意 A 的平移分块调整和论文中的解释仍属于纸面论证。论文没有把高维问题、最优常数或一般位置以外的结论列入主定理。

## 构建和复跑

项目固定 Lean 4.24.0 与 Mathlib commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7。在本目录安装对应 Lean 和依赖后运行 lake env python3 replay.py。verification/replay.txt 是本次空目录内核重放记录。该记录不是远程 CI 记录。

## AI 使用

AI 工具包括 OpenAI Codex（GPT-6）参与了数学工作、Lean 形式化、检查和稿件编辑。论文把实际参与范围写在文末，并没有把 AI 列为作者。
