# 王震 CP20｜Lean 形式化 R24（阶段性成果）

**这不是整篇论文的验证证书。** R24 已完成第 7 节单中心、合并簇、分离簇单端、不同剩余位置双端的整盘解析分裂判据。仍缺共同剩余位置的分离双端联合、几何下降、一般命题 3.1 等主链。各阶段的责任边界与正文索引见《证明义务.zh.md》。原始附件 SHA256：`4f892c8e517b7ecffcd9d209c48dc112ec5840deaa9fb728030018483d1462c9`。不在此增量包重复附入英文稿与数值样例。inherited/ 是原件摘录，不应以其中的历史输出替代本次验证。

## 重放

需要相同版本的 Lean、Lake（通常经 Elan）、Git、Bash 和 Python 3。若有相同依赖缓存则跳过缓存获取。

```bash
# 在本包根目录；按需，首次安装工具链
elan toolchain install leanprover/lean4:v4.34.1
# 可选：安装与锁文件一致的 mathlib 增量缓存，不从头编译它
lake exe cache get Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.FieldTheory.Finite.GaloisField Mathlib.Tactic.FinCases Mathlib.FieldTheory.Finite.Extension Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure Mathlib.LinearAlgebra.Lagrange Mathlib.Algebra.Polynomial.Reverse Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Analysis.Complex.Basic Mathlib.LinearAlgebra.Matrix.Trace Mathlib.Algebra.Order.BigOperators.Ring.Finset Mathlib.Algebra.Order.Ring.Abs Mathlib.RingTheory.Polynomial.Resultant.Basic Mathlib.RingTheory.Polynomial.GaussLemma Mathlib.FieldTheory.RatFunc.Basic Mathlib.Algebra.MvPolynomial.CommRing Mathlib.Algebra.Order.Antidiag.FinsuppEquiv Mathlib.LinearAlgebra.Matrix.ToLinearEquiv Mathlib.RingTheory.MvPolynomial.Basic Mathlib.Data.Nat.Choose.Bounds Mathlib.Algebra.Polynomial.FieldDivision Mathlib.FieldTheory.Perfect Mathlib.GroupTheory.GroupAction.Jordan Mathlib.GroupTheory.Sylow Mathlib.Data.Nat.Prime.Pow Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis Mathlib.RingTheory.AlgebraicIndependent.Adjoin Mathlib.NumberTheory.Bertrand Mathlib.GroupTheory.SpecificGroups.Alternating.Simple Mathlib.Analysis.Normed.Field.Lemmas Mathlib.Analysis.Normed.Field.Ultra Mathlib.Analysis.Normed.Group.InfiniteSum Mathlib.Analysis.Normed.Ring.Lemmas Mathlib.Analysis.SpecificLimits.Basic Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean Mathlib.Topology.MetricSpace.Contracting Mathlib.RingTheory.PowerSeries.Derivative Mathlib.RingTheory.PowerSeries.Inverse Mathlib.Analysis.SpecialFunctions.Pow.Real Mathlib.RingTheory.Polynomial.ScaleRoots Mathlib.RingTheory.PowerSeries.Restricted Mathlib.RingTheory.PowerSeries.Trunc Mathlib.RingTheory.PowerSeries.Expand Mathlib.Analysis.Calculus.Deriv.Basic Mathlib.Analysis.Calculus.Deriv.Add
bash verify.sh
```

复现原始起点可切到 inherited/ 运行 `lean --version; lake build; lake env lean CP20.lean`。本次版本为 Lean 4.34.1 Linux x86_64，commit 5045d0056413266e57c625dcd7c365b10e377c52，和 Windows 交接版相同 commit；mathlib v4.34.1 固定为 d13f23b723b8a846827a245b89c10fc7d3f11612，其他版本逐项见 lake-manifest.json。无需更新锁文件。本地复编会覆盖 logs/ 下同名日志，建议复制目录操作。

CP20.lean 保持逐字节原样。默认目标 `lake build` 编译所有新增模块，单独跑 CP20.lean 只检验原四条。Audit.lean 逐项给出 #check 和 #print axioms；verify.sh 校验条数与公理白名单。包括定义在内的 1945 项声明均已检查；相对交接版新增 1562 条公开 theorem（含各步辅助引理），不是 1562 项正文主结论。历史四条仅用 propext 和 Quot.sound；其他可含标准 Classical.choice。无占位证明或自定义公理。完整输出在 logs/，原工程本次复现为 logs/baseline.log。SHA256SUMS 对应本包；inherited/SHA256SUMS.txt 对应原始附件。

归档仅供私下增量接续，不是正式发表版本。

## 直接看结论

在根目录运行 `lake env lean Audit.lean`，或直接在 logs/axioms.log 中搜索：

* CP20.Quadratic.formula_seven：三式真实 μ 乘积即 (−1)^(f⌊n/2⌋)。
* CP20.Quadratic.no_triple：不假设该恒等式，直接排除指定情形的三个不可约值。
* CP20.Quadratic.products：任意有限指标子集满足逆元和为零时的乘积律。
* CP20.Quadratic.corollary_two_three：把 t/cᵢ 关系空间上的 μ 加权和化成 0 或 2^(k−r)，包含仿射超平面判据，且 t 可以取在扩域内。
* CP20.Quadratic.no_tuple：任意族精确排除（不是“主项为零故计数为零”）。

原 CP20.lean 与 R01 的条件性中间引理保留不改，不能据旧文件注释判断新版验收范围。上述 5 条均由 R02 新增模块推出，均不要求预先给出 μ 乘积律。R02 新增 71 条公开证明；特征二的证明思路见《式7证明路线.zh.md》。

## R03 新增

* Divisor.tuple_opening：对任意有限组正次数首一多项式证明式 (8)，允许重根。B 是实际首一除子上 μ 的和。
* Divisor.B_complement、profile_complement、class_complement：高位角落的互补除子翻转；对整类只要求高位符号乘积不变。
* Divisor.affine_cancellation：对任意有限域、单个 Q(T,X)=aX+b(T)、非零常数 a、固定非零首项 γ、n>deg b、无额外同余或高项限制，长段 2≤j≤n 的归一化 Bⱼ 总和精确为 0。这里“归一化”指把 Q(T,F) 除以首项 aγ。
* Divisor.affine_mobius、affine_prime_bound：同族 n≥2 的原多项式 μ 和为 0；n>deg b 时素值计数与 qⁿ/n 之差的绝对值不超过 2q^⌊n/2⌋/n。不依赖任何未证几何输入。
* Trace.separable_transfer、inseparable_transfer 仍是有条件的有限谱比较，不能当作命题 3.1 的一般证明。详见《命题3.1审查.zh.md》。

R03 新增 62 条公开证明。全库检查仍须使用 verify.sh，不能仅运行旧入口 CP20.lean。

## R04 新增

见《二次族抵消证明.zh.md》，直接入口为 CP20/QuadraticResults.lean。新增 91 条公开证明，首要结果是：

* **CP20.Quadratic.relation_product**：对 H 上逆元和为 0，任意正次数输入的真实首一化多项式 μ 乘积为 (−1)^(|H| f ⌊n/2⌋)。
* **CP20.Quadratic.nonrelation_product**：逆元和非零时，在任何指定首项、另外 M 个高位系数及模 S 余类上，绝对均值 ≤ 2q^(−⌊n/64⌋)，只要 n≥64 且 100M、100deg S 均不超过 n。无任何互素条件。
* **CP20.Quadratic.unbalanced_range**：在二次族整个不平衡角落（不是只有 jᵢ=Nᵢ），只需 n≥64、200deg S≤n、100M≤n、200kA≤n。原始 B 的和绝对值 ≤ 2·2^(2kn) q^(D−⌊n/64⌋)。这里 A 为角落中单个方向的短段阈值。
* **CP20.Classes.card_progression**、**CP20.Quadratic.top_class** 说明上述类确实是式 (2) 的同余与高项约束，且恰有 q^D 个输入，D=n−deg S−M。其余关于任意非空类的量词由任取一个代表 F 表示。

这些结论无需正文的几何消失、Weil 权重或额外解析猜想。涉及非平衡角落的界带指数因子 2^(2kn)，若 q 过小不保证数值节省；联合 μ 均值的界没有这个因子。R04 时尚未证明二次族中段、二次族素值渐近，也没有把特例替代一般命题。


## R05 新增

累计 49 个新增 Lean 模块，较 R04 新增 15 个模块、71 条公开证明，共 345 条。440 项声明包含定义及交接版 4 条。核心说明和精确范围见《类计数与中段.zh.md》。

* **Classes.tuple_local、project_fibers**：真实有限商域根数、含重叠和重因子的任意模数及高项细分的等纤维计数。
* **Classes.jointMean_invariant、zero_exact**：一般形式的条件结论，保留类内关系积恒定等前提，不再要求提供等纤维数或预先给出素值元组覆盖关系。
* **Quadratic.nu_away、nu_at_X、no_local_obstruction、joint_correction**：二次族所有局部根数和可容许类上的实际 λγ 平均值，无需输入类内积恒定。
* **Quadratic.balanced_middle**：对关系翻转后的总次数 J≤D 的二次族中段，给出指数节省 tᵢ−1；不自动覆盖 J>D、非关系翻转或一般元组。一般几何输入仍缺失。

《公开依赖适配.zh.md》仅核对候选定理签名，未导入或编译外部几何工程。


## R06 新增

较 R05 新增 12 个模块、74 条公开证明。累计 61 个新增 Lean 模块、419 条公开证明、539 项命名声明通过本轮重放与公理审计。说明见《一般坏素处与短段.zh.md》。

* **Fixed.core_exists、Core.unique、good_exists**：分解 Q(T,X)=R(T,X^(p^h)) 的存在唯一、真实结果式的非零性与统一坏素处模数。
* **Fixed.Good.simple、pairwise、correction**：一般可容许输入的不可分项平方自由、各项互素，以及在输入关系列时的单个输入修正二分。尚未给出一般类内恒定。
* **Euler.short_euler**：对任意总次数 J≤D 的短段，真实 B 的类均值等于任一截断 L≥J 的欧拉乘积的实际多元系数。**Euler.balanced_euler** 仍有该高位集合的符号乘积恒定前提。

均未将短段恒等式替代长段抵消；一般命题 3.1、几何消失与主定理 1.2 仍未闭合。


## R07 新增

较 R06 新增 20 个模块、85 条公开证明。累计 81 个新增 Lean 模块，8113 行、504 条公开证明，含原四条及定义的 650 项命名声明逐项核验。证明说明见《重根点数与素值替换.zh.md》。入口在 CP20.Separation。

* **Window.geometric_bound、Window.large_lemma_points**：一般可容许类上，即使平方因子仅有扩域见证，含次数至少 2H 的平方因子的输入数也至多 C_s^n q^(D−H)，其中 4H≤D。取 H=⌊D/5⌋ 即文稿第 3 节多重根引理的有理点结论。未证明几何闭性或维数。
* **Window.prime_replacement_sum、Window.prime_replacement**：一般可容许类上，真实归一化 von Mangoldt 乘积平均与不可约元组比例之差的绝对值 ≤ C_s^n / q^⌊D/5⌋。不再把真素数幂的误差估计当作前提。
* **large_bound、medium_bound**：不依赖上同调的有限代数路线，覆盖重数被特征整除的情形。仅隔离了重根异常集；不是命题 3.1 所要求的一般抵消估计。


## R08 新增

较 R07 增加 13 个模块、48 条公开证明。累计 94 个新增 Lean 模块，9036 行、552 条公开证明，含原四条及定义的 707 项命名声明逐项核验。第 6 节证明说明见《泛型根传递.zh.md》，入口在 CP20.Monodromy。

* **generic_transitivity**：泛型多项式 (H+A)∘B−cX 在低 t 项系数构成超越基、B'=0、c 非零、环境域代数闭时，固定 K 和全部系数的域自同构在不同根有序 t 元组上传递。代入 B=原文 B 的 e 次幂、H=a X^m 时 t=m−7。这里只要有两个这种有序组，就有自同构逐位搬动；存在足够多的根需另核次数。
* **alternating_from_orbits**：若有论文指定的惯性群、野群与轨道数据，则包含交错群。计入已证的仅是条件性群论蕴含；未证明相应局部专门化给出这些数据。
* **reverse_aligned**：新路线的中间步骤，不假设惯性群。在高度传递的群里，可以在正规化一个 Sylow 子群的同时，对两个小轨道分别实现平移和翻转加平移。R08 尚未从这里推出包含交错群。


## R09 新增

较 R08 增加 7 个模块、24 条公开证明。累计 101 个新增 Lean 模块，9519 行、576 条公开证明，含原四条及定义的 737 项命名声明逐项核验。R08 的“尚缺交错群”仅记载上一轮历史。详见《交错群与独立变量.zh.md》。

* **CP20.Monodromy.paper_small_support**（CP20/PaperSmallSupport.lean）：原文第 6 节首个引理的多项式在真正的独立变量分式域的代数闭包上有 (deg B)em 个不同根。每个偶置换均由一个固定基域与每个独立变量的域自同构实现。无需输入惯性群、轨道大小、小支集或超越基假设。
* **generic_contains_alternating**：更一般地，对于 (H+A)∘B−cX、B'=0、c≠0、deg A<t≤deg H，低 t 个系数构成超越基，若 8≤t≤N≤⌊t/4⌋² 且 N=deg H·deg B，则实际根群包含交错群。
* **highly_transitive_alternating**：纯群论的高重传递判据。该步骤与原文惯性群路线互相独立。单个剩余域多项式的结论尚不等于多个块独立行动，尤其未证明解析提升或几何单值群性质。


## R10 新增

较 R09 增加 12 个模块、49 条公开证明。累计 113 个新增 Lean 模块，10425 行、625 条公开证明，含原四条及定义的 800 项命名声明逐项核验。详见《双中心剩余方程.zh.md》。

* **Monodromy.paper_middle、paper_no_halves**：特征二中间圆盘的实际剩余方程有 2m 个不同根，重数都为 e。Q 值不同的有序根对传递，任何 m 对 m 的二分都被某个固定全部参数的域自同构打破。
* **Monodromy.other_sheet_small、independent_block、mix_generates**：其余残根簇大小估计、最大交错群独立性和半块合并的纯代数与群论命题。
* **Monodromy.independent_reduction、lifted_independence**：条件性组合定理。仍缺实际几何族的提升、簇对应和 Gauss 点处相反两半的差值范数比较；不是原文第 6 节所有几何引理已经验证。


## R11 新增

较 R10 增加 17 个模块、83 条公开证明。累计 130 个新增 Lean 模块，11881 行、708 条公开证明。连同原四条及定义，共 903 项命名声明逐项核验。详见《圆盘定向与拼接.zh.md》。

* **Disc.paper_disk_orientation**：完整的受限幂级数，正次数 D=ed，8∣D，e≥4 为二的幂。实际闭单位圆盘中恰有 D 个不同根。证明 H²+H 与平移系数的统一估计，定向就是一个排列奇偶类，不要求先给出根或假定估计。
* **Disc.zero_boundary**：原文第 1868 行若按字面允许 d=0，则取 e=4、a₀=c=1、其余系数全零，1−z 有单位根 1，不能有恰 0 个根。建议把 D 改为“正的 8 的倍数”；后文应用均为正次数。
* **Disc.paired_orientation、locally_constant、common_test**：完成分离双簇在共同坐标中的拼接规则，根次序上的局部常性和消去缩放因子的检验。未从一般几何族证明所需的坐标逆展开及各尾界。


## R12 新增

较 R11 增加 19 个模块、135 条公开证明。累计 149 个新增 Lean 模块，13532 行、843 条公开证明。连同原四条及定义，共 1078 项命名声明逐项核验。详见《二次野分歧与首跳.zh.md》。

* **Wild.paper_first_jump**：从非空可容许片集上的形式 Taylor 级数恒等式出发，推得真实带重根的迹之和在跳点前恒零，且在跳点处对任意非零首项都存在符合系数限制的非零奇次检验多项式。
* **Wild.P_trace、S_trace、Tzero_trace、T_trace**：任意正偶数次数，根按重数计，已证 P+yS、S、T₀ 以及 Tⱼ 的完整偶次展开。**P_nonzero、S_nonzero、jump_nonzero** 证明相应表达式并非恒零。
* **Wild.artin_function_obstruction、inverse_chart、radius_break、merged_break**：闭单位圆盘上真正的级数可解性障碍、分离坐标逆级数及两种临界值换算。还缺 e=2 的符号准备估计、从几何方程到具体检验的误差控制和几何下降。


## R13 新增

较 R12 增加 10 个模块、98 条公开证明。累计 159 个新增 Lean 模块，14626 行、941 条公开证明。连同原四条及定义，共 1190 项命名声明逐项核验。详见《闭盘准备与稳定性.zh.md》。

* **Tate.Shape.prepare、Shape.factor、Factor.unique**：一般受限级数在闭单位盘上的单首多项式与单位级数准备分解，含唯一性和真实根多重集。
* **Tate.Prepared.stable、Prepared.variation**：完成系数一致扰动的稳定界和一次近似后的二阶余项估计。
* **Tate.Shape.wild_factors**：对 φ 和 φ(X²)−cX 同时给出完整圆盘根系统，并证明两者准备多项式的偶次系数差为 O(η|c|²)、除线性项外的奇次系数为 O(η|c|)。还需由系数比较转成定向判别量、完成变分公式及几何应用。


## R14 新增

较 R13 增加 11 个模块、57 条公开证明。累计 170 个新增 Lean 模块，15509 行、998 条公开证明。连同原四条及定义，共 1260 项命名声明逐项核验。详见《野分歧双估计.zh.md》。

* **Tate.paper_sign_estimates**：原文第 7 节 (prepare-wild) 两个估计。闭单位盘、任意受限级数，d 是 4 的正倍数，0<|c|≤1。无需先给出准备分解、根列表或可分性；Θ 误差甚至 ≤ |c|η。没有完成其后 P 的变分和带参数解析性。
* **Tate.wild_zero_boundary**：和 R11 一样，次数 d=0 使“恰有 2d 个根”的字面版本不成立；须明确取正次数。


## R15 新增

较 R14 增加 11 个模块、59 条公开证明。累计 181 个新增 Lean 模块，16178 行、1057 条公开证明。连同原四条及定义，共 1327 项命名声明逐项核验。详见《迹变分与二次余项.zh.md》。

* **Tate.Shape.directional、Shape.variation**：P 的任意受限方向导数（实际 HasDerivAt）及精确二阶余项界，允许中间方程重根，无稠密性或简单根前提。仅要求 d 为正偶数。
* **Tate.Shape.sign_expansion**：直接把带严格误差的一阶近似传入 §7 Artin–Schreier 定向统计量，含除以很小的 c² 之后的误差控制。仍缺带参数整解析性、实际片函数代入和相关几何下降。


## R16 新增

较 R15 增加 17 个模块、80 条公开证明。累计 198 个新增 Lean 模块，17310 行、1137 条公开证明。连同原四条及定义，共 1427 项命名声明逐项核验。详见《闭多圆盘解析性.zh.md》。

* **Tate.paper_integral_analytic、paper_integral_family**：第 7 节符号准备中的 P 及伴随迹 ∑φ'(r) 在闭多圆盘上都有唯一的实际多元受限级数，所有系数在单位球内，所有点的 HasSum 都是原根迹。系数方向允许低次项在整个单位盘内变化，固定最高单位项的剩余类。一般非线性版要求输入的每个系数解析且高次尾一致趋零。
* **Tate.coefficient_patch、Represents.gauss**：直接以级数自身各系数为自变量的整系数多项式一致逼近；实际多元级数的点值界推出逐系数 Gauss 界。未从具体几何族给出全部解析输入，未声称几何符号命题已完。


## R17 新增

较 R16 增加 16 个模块、56 条公开证明。累计 214 个新增 Lean 模块，18221 行、1193 条公开证明。连同原四条及定义，共 1487 项命名声明逐项核验。详见《全管邻域二阶消失.zh.md》。

* **Tate.TubeApprox.sharp、origin_zero、tube_estimates、tube_orientation**：从正文的逐片系数近似模型与两条形式级数恒等式出发，证明共同管邻域的 |v|²|g|⁴ 和 |v||g|² 两个关键界，并得到相应的实际圆盘根数、排列定向检验和共同坐标变换不变性。模型与级数恒等式是本版明确保留的输入；未将其当成已从一般几何族推出。


## R18 新增

较 R17 增加 11 个模块、59 条公开证明。累计 225 个新增 Lean 模块，18993 行、1252 条公开证明。连同原四条及定义，共 1559 项命名声明逐项核验。详见《双中心原方程.zh.md》。

* **CP20.Tate.paper_pair_tube**：整系数 Taylor 数据、单位斜率和原文的可容许性 V=0 即可推出双中心原方程的每片根数、无重根、联合定向和共同换中心、换尺度不变性。不再以显式模型、单独的两项消失或根数结论为输入。仍需验证全局几何族产生这些局部 Taylor 数据并拼接。


## R19 新增

较 R18 增加 13 个模块、40 条公开证明。累计 238 个新增 Lean 模块，19705 行、1292 条公开证明。连同原四条及定义，共 1611 项命名声明逐项核验。详见《合并簇符号.zh.md》。

* **CP20.Tate.paper_merged_sign**：取消子集可容许性限制，对任意合并簇子集证明原文 e:merged-sign 公式，显式误差≤|g|²，每片平移迹≤|g|。**merged_preferred** 给出允许区间的排序判据。**PeakLevel.hasDeriv_P_S** 证明公式中的方向导数是真导数。不将排序判据表述为几何下降或必要性结论。


## R20 新增

较 R19 增加 12 个模块、39 条公开证明。累计 250 个新增 Lean 模块，20372 行、1331 条公开证明。连同原四条及定义，共 1657 项命名声明逐项核验。详见《合并簇禁止区间.zh.md》。

* **CP20.Tate.paper_merged_ranges**：在原文的局部整级数、良点单位前提下，在允许区间得到实际根的排序判据，在禁止区间给出不可能解析分裂的显式系数曲线；定理使用 Δ、g、w 的原始半径。**stable_odd_test、S_unit、P_unit、jump_unit、dotS_tangent** 是可复用的非平凡性工具。该结果还不是几何单值群分类。


## R21 新增

较 R20 增加 20 个模块、72 条公开证明。累计 270 个新增 Lean 模块，21644 行、1403 条公开证明。连同原四条及定义，共 1743 项命名声明逐项核验。详见《合并簇解析分裂.zh.md》。

* **CP20.Tate.paper_merged_pair**：对原始双中心方程，以位置 T 的幂为自由系数坐标，在整个闭多圆盘上，逐点对每一种实际根排序都成立的 Artin–Schreier 解析解存在，当且仅当位置落在原文合并簇的三个允许区域之一。**paper_merged_section** 给出允许区间的统一小解及收敛级数。未将其等同为已完成几何单值群与下降的证明。


## R22 新增

较 R21 增加 15 个模块、39 条公开证明。累计 285 个新增 Lean 模块，22445 行、1442 条公开证明。连同原四条及定义，共 1795 项命名声明逐项核验。详见《单中心符号与解析分裂.zh.md》。

* **CP20.Tate.paper_single_sign**：分离公式在单中心 τ=0 时的全部主项及误差，同时保留平移迹。**CP20.Tate.paper_singleton**：原始 T 自由系数整盘上的解析分裂，当且仅当 V_H 在该片形式邻域恒零。未将此结论扩大至双中心分离、几何单值及下降。


## R23 新增

较 R22 增加 24 个模块、89 条公开证明。累计 309 个新增 Lean 模块，23940 行、1531 条公开证明。连同原四条及定义，共 1907 项命名声明逐项核验。详见《分离簇逆坐标与单端阈值.zh.md》。

* **CP20.Tate.paper_separated_sign**：含无穷迹级数的分离公式，余项有显式一致界。**CP20.Tate.paper_separated_endpoint**：双中心分离时，一端实际根在共同自由系数整盘的 AS 解析分裂，等价于容许性和严格越过首跳半径；含等号禁阻。这里确指一端，不是双端乘积分类。


## R24 新增

较 R23 增加 13 个模块、31 条公开证明。累计 322 个新增 Lean 模块，24531 行、1562 条公开证明。连同原四条及定义，共 1945 项命名声明逐项核验。详见《不同剩余位置的双端符号.zh.md》。

* **CP20.Tate.paper_distinct_pair**：|u′−u|=1 时，在同一组原始自由系数上，两端任意片子集的联合 AS 解析分裂等价于各自容许。没有把两端设为独立系数空间，也没有假设所有一阶信息能同时随意指定。
