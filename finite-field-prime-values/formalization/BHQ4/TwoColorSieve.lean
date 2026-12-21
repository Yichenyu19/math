import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# CP20-Q4 §7 与 §9：双色正交上界筛、除子切换双射与 `2j + 1` 求和恒等式

本模块形式化 `CP20-Q4.tex` 第 7 节（式 (19)–(20)）与第 9 节的核心代数与概率筛法机制：

1. **无平方因子双色除子切换双射（`two_color_divisor_switch`）**：
   在任意域 `K` 上的多项式环 `K[X]` 中，给定首一无平方因子多项式 `Y` 及互素首一无平方因子多项式
   `A, B`，映射 `L ↦ L * B` 建立了
   `{L : K[X] | L.Monic ∧ L ∣ Y ∧ L.natDegree = n + d ∧ A ∣ L ∧ B ∣ (Y / L)}`
   到
   `{L' : K[X] | L'.Monic ∧ L' ∣ Y ∧ L'.natDegree = n + d + B.natDegree ∧ (A * B) ∣ L'}`
   的精确双射（逆映射为 `L' ↦ L' / B`），且由 `Squarefree Y` 自动蕴含 `IsCoprime L B` 与 `Squarefree L'`。

2. **双色模型参数与 `q = 2` 极端紧界（`two_color_prob_bounds`）**：
   对任意 `q ≥ 2` 与素因子次数 `h ≥ 1`，定义 `twoColorProb q h = 2 / ((q : ℝ) ^ h + 1)`，证明：
   - `0 < p_P` 且 `p_P ≤ 2 / 3`（在 `q = 2, h = 1` 取等）；
   - `1 / (1 - p_P) ≤ 3` 且 `1 / (1 - p_P) ≤ 3 ^ h`（对应 `|b_R| / v_R ≤ 3 ^ Z`）；
   - `1 + 1 + p_P ≤ 8 / 3 < 3`（对应展开 `X_P - p_P` 的系数绝对值之和 `< 3`）；
   - 围道因子界 `1 / (Real.sqrt 2 - 1) < 3` 及复平面围道 `‖x‖ = (Real.sqrt q)⁻¹` 上
     `‖x ^ h / (1 + x ^ h)‖ ≤ 1 / (Real.sqrt 2 - 1) < 3`。

3. **抽象有限正交平方上界筛（`orthogonal_square_upper_sieve`）**：
   - 筛权逐点上界（`sieve_indicator_le_sq`）；
   - 独立模型精确正交性与主项 `1 / B0`（`model_sq_expectation_eq_inv_B0`），以及规范有限独立
     Bernoulli 乘积模型上正交性的显式证明（`indep_model_orthogonality`）；
   - Markov 截断质量 `≥ 1/2` 引理（`markov_truncation_half`）与主项推论
     `1 / B0 ≤ 2 * ∏ i ∈ I, (1 - p i)`；
   - 第 9 节按 `2j + 1` 求和恒等式（`sum_odd_eq_sq`）及其加权期望交换版本。
-/

noncomputable section
open scoped Classical
open Polynomial Finset

namespace BHQ4

/-! ## 第一部分：无平方因子双色除子切换双射（`CP20-Q4` 式 (19)） -/

section DivisorSwitch

variable {K : Type*} [Field K]

/-- 双色除子切换的左集合：满足 `L ∣ Y`、`deg L = n + d`、`A ∣ L` 且 `B ∣ Y / L` 的首一多项式。 -/
def TwoColorLeftSet (Y A B : K[X]) (n d : ℕ) : Set K[X] :=
  {L : K[X] | L.Monic ∧ L ∣ Y ∧ L.natDegree = n + d ∧ A ∣ L ∧ B ∣ (Y / L)}

/-- 双色除子切换的右集合：满足 `L' ∣ Y`、`deg L' = n + d + deg B` 且 `(A * B) ∣ L'` 的首一多项式。 -/
def TwoColorRightSet (Y A B : K[X]) (n d : ℕ) : Set K[X] :=
  {L' : K[X] | L'.Monic ∧ L' ∣ Y ∧ L'.natDegree = n + d + B.natDegree ∧ (A * B) ∣ L'}

/-- 若首一多项式 `B` 整除 `L * B` 的乘积且 `L * B` 首一，则 `L` 首一。 -/
private lemma monic_of_mul_monic_right {L B : K[X]} (hLB : (L * B).Monic) (hB : B.Monic) :
    L.Monic := by
  have h : L.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul]
    exact hLB.leadingCoeff
  rwa [hB.leadingCoeff, mul_one] at h

/-- 在 `K[X]` 中，若 `L ∣ Y` 且 `L ≠ 0`，则 `L * (Y / L) = Y`。 -/
private lemma mul_div_of_dvd {L Y : K[X]} (hL0 : L ≠ 0) (hdvd : L ∣ Y) :
    L * (Y / L) = Y :=
  EuclideanDomain.mul_div_cancel' hL0 hdvd

/-- 在 `K[X]` 中，若 `B ≠ 0`，则 `(B * Q) / B = Q`。 -/
private lemma mul_div_left_cancel {B Q : K[X]} (hB0 : B ≠ 0) :
    (B * Q) / B = Q := by
  have h : B * ((B * Q) / B) = B * Q := mul_div_of_dvd hB0 (dvd_mul_right B Q)
  exact mul_left_cancel₀ hB0 h

/-- 在 `K[X]` 中，若 `B ≠ 0`，则 `(L * B) / B = L`。 -/
private lemma mul_div_right_cancel {L B : K[X]} (hB0 : B ≠ 0) :
    (L * B) / B = L := by
  rw [mul_comm]
  exact mul_div_left_cancel hB0

/-- 正向保持性：`L ∈ TwoColorLeftSet` 时 `L * B ∈ TwoColorRightSet`。 -/
lemma two_color_switch_mapsTo {Y A B : K[X]} {n d : ℕ}
    (hB : B.Monic) {L : K[X]} (hL : L ∈ TwoColorLeftSet Y A B n d) :
    L * B ∈ TwoColorRightSet Y A B n d := by
  rcases hL with ⟨hL_mon, hL_dvd, hL_deg, hA_dvd, hB_dvd⟩
  refine ⟨hL_mon.mul hB, ?_, ?_, mul_dvd_mul hA_dvd dvd_rfl⟩
  · rcases hB_dvd with ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    have hmul : L * (Y / L) = Y := mul_div_of_dvd hL_mon.ne_zero hL_dvd
    rw [hQ] at hmul
    calc
      Y = L * (B * Q) := hmul.symm
      _ = L * B * Q := (mul_assoc L B Q).symm
  · rw [Polynomial.natDegree_mul hL_mon.ne_zero hB.ne_zero, hL_deg]

/-- 反向保持性：`L' ∈ TwoColorRightSet` 时 `L' / B ∈ TwoColorLeftSet`。 -/
lemma two_color_switch_inv_mapsTo {Y A B : K[X]} {n d : ℕ}
    (hB : B.Monic) {L' : K[X]} (hL' : L' ∈ TwoColorRightSet Y A B n d) :
    L' / B ∈ TwoColorLeftSet Y A B n d := by
  rcases hL' with ⟨hL'_mon, hL'_dvd, hL'_deg, hAB_dvd⟩
  have hB_dvd_L' : B ∣ L' := dvd_trans (dvd_mul_left B A) hAB_dvd
  have hmul_L' : (L' / B) * B = L' := by
    rw [mul_comm]
    exact mul_div_of_dvd hB.ne_zero hB_dvd_L'
  have hL_mon : (L' / B).Monic := by
    apply monic_of_mul_monic_right _ hB
    rwa [hmul_L']
  have hL_dvd_Y : L' / B ∣ Y := by
    refine dvd_trans ?_ hL'_dvd
    exact ⟨B, hmul_L'.symm⟩
  have hL_deg : (L' / B).natDegree = n + d := by
    have hdeg := congrArg Polynomial.natDegree hmul_L'
    rw [Polynomial.natDegree_mul hL_mon.ne_zero hB.ne_zero, hL'_deg] at hdeg
    omega
  have hA_dvd : A ∣ L' / B := by
    rcases hAB_dvd with ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    have hcancel : (L' / B) * B = (A * Q) * B := by
      calc
        (L' / B) * B = L' := hmul_L'
        _ = A * B * Q := hQ
        _ = A * Q * B := by ring
    exact mul_right_cancel₀ hB.ne_zero hcancel
  have hB_dvd_quot : B ∣ Y / (L' / B) := by
    rcases hL'_dvd with ⟨Q, hQ⟩
    refine ⟨Q, ?_⟩
    have hY_eq : Y = (L' / B) * (B * Q) := by
      calc
        Y = L' * Q := hQ
        _ = ((L' / B) * B) * Q := by rw [hmul_L']
        _ = (L' / B) * (B * Q) := mul_assoc _ _ _
    rw [hY_eq, mul_div_left_cancel hL_mon.ne_zero]
  exact ⟨hL_mon, hL_dvd_Y, hL_deg, hA_dvd, hB_dvd_quot⟩

/-- **无平方因子双色除子切换双射（`CP20-Q4.tex` 式 (19) 核心）**：
对任意首一无平方因子多项式 `Y ∈ K[X]` 及互素首一无平方因子多项式 `A, B ∈ K[X]`，
映射 `L ↦ L * B` 建立了 `TwoColorLeftSet Y A B n d` 到 `TwoColorRightSet Y A B n d`
的精确双射，其逆映射为 `L' ↦ L' / B`。 -/
def two_color_divisor_switch {Y A B : K[X]} {n d : ℕ}
    (_hY_mon : Y.Monic) (_hY_sq : Squarefree Y)
    (_hA_mon : A.Monic) (_hA_sq : Squarefree A)
    (hB_mon : B.Monic) (_hB_sq : Squarefree B)
    (_hAB : IsCoprime A B) :
    TwoColorLeftSet Y A B n d ≃ TwoColorRightSet Y A B n d where
  toFun L := ⟨L.1 * B, two_color_switch_mapsTo hB_mon L.2⟩
  invFun L' := ⟨L'.1 / B, two_color_switch_inv_mapsTo hB_mon L'.2⟩
  left_inv L := by
    apply Subtype.ext
    exact mul_div_right_cancel hB_mon.ne_zero
  right_inv L' := by
    apply Subtype.ext
    dsimp only
    have hB_dvd : B ∣ L'.1 := dvd_trans (dvd_mul_left B A) L'.2.2.2.2
    rw [mul_comm]
    exact mul_div_of_dvd hB_mon.ne_zero hB_dvd

/-- 集合层面 `Set.BijOn` 表述的双色除子切换双射。 -/
theorem two_color_divisor_switch_bijOn {Y A B : K[X]} {n d : ℕ}
    (_hY_mon : Y.Monic) (_hY_sq : Squarefree Y)
    (_hA_mon : A.Monic) (_hA_sq : Squarefree A)
    (hB_mon : B.Monic) (_hB_sq : Squarefree B)
    (_hAB : IsCoprime A B) :
    Set.BijOn (· * B)
      (TwoColorLeftSet Y A B n d)
      (TwoColorRightSet Y A B n d) := by
  refine ⟨fun _ hL => two_color_switch_mapsTo hB_mon hL, ?_, ?_⟩
  · intro L₁ _ L₂ _ hEq
    exact mul_right_cancel₀ hB_mon.ne_zero hEq
  · intro L' hL'
    refine ⟨L' / B, two_color_switch_inv_mapsTo hB_mon hL', ?_⟩
    dsimp only
    have hB_dvd : B ∣ L' := dvd_trans (dvd_mul_left B A) hL'.2.2.2
    rw [mul_comm]
    exact mul_div_of_dvd hB_mon.ne_zero hB_dvd

/-- 无平方因子性蕴含切换中的 `L` 与 `B` 自动互素，且像 `L * B` 无平方因子。 -/
theorem two_color_switch_coprime_and_squarefree {Y A B : K[X]} {n d : ℕ}
    (hY_sq : Squarefree Y) (hB_mon : B.Monic)
    {L : K[X]} (hL : L ∈ TwoColorLeftSet Y A B n d) :
    IsCoprime L B ∧ Squarefree (L * B) := by
  have hLB_mem := two_color_switch_mapsTo hB_mon hL
  have hLB_sq : Squarefree (L * B) := hY_sq.squarefree_of_dvd hLB_mem.2.1
  have hcop : IsCoprime L B := by
    rw [← EuclideanDomain.gcd_isUnit_iff]
    set g := EuclideanDomain.gcd L B
    have hgL : g ∣ L := EuclideanDomain.gcd_dvd_left L B
    have hgB : g ∣ B := EuclideanDomain.gcd_dvd_right L B
    exact hLB_sq g (mul_dvd_mul hgL hgB)
  exact ⟨hcop, hLB_sq⟩

end DivisorSwitch

/-! ## 第二部分：双色模型参数与 `q = 2` 极端紧界（`CP20-Q4` §7） -/

section TwoColorProbBounds

/-- 双色单素事件概率：`p_P = 2 / (q ^ h + 1)`。 -/
def twoColorProb (q h : ℕ) : ℝ :=
  2 / ((q : ℝ) ^ h + 1)

/-- 对任意 `q ≥ 2`、`h ≥ 1`，`(q : ℝ) ^ h ≥ 2`。 -/
lemma two_le_pow_of_two_le {q h : ℕ} (hq : 2 ≤ q) (hh : 1 ≤ h) :
    (2 : ℝ) ≤ (q : ℝ) ^ h := by
  have hq' : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  calc
    (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
    _ ≤ (2 : ℝ) ^ h := pow_le_pow_right₀ (by norm_num) hh
    _ ≤ (q : ℝ) ^ h := pow_le_pow_left₀ (by norm_num) hq' h

/-- (a1) 双色单素概率严格为正。 -/
lemma twoColorProb_pos {q h : ℕ} (hq : 2 ≤ q) (hh : 1 ≤ h) :
    0 < twoColorProb q h := by
  unfold twoColorProb
  have h2 : (2 : ℝ) ≤ (q : ℝ) ^ h := two_le_pow_of_two_le hq hh
  positivity

/-- (a2) 双色单素概率上界：`p_P ≤ 2 / 3`。 -/
lemma twoColorProb_le_two_thirds {q h : ℕ} (hq : 2 ≤ q) (hh : 1 ≤ h) :
    twoColorProb q h ≤ 2 / 3 := by
  unfold twoColorProb
  have h2 : (2 : ℝ) ≤ (q : ℝ) ^ h := two_le_pow_of_two_le hq hh
  have hden : (3 : ℝ) ≤ (q : ℝ) ^ h + 1 := by linarith
  have hden_pos : (0 : ℝ) < (q : ℝ) ^ h + 1 := by linarith
  rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 3)]
  linarith

/-- (a3) `q = 2, h = 1` 时 `p_P = 2 / 3` 精确取等。 -/
lemma twoColorProb_two_one : twoColorProb 2 1 = 2 / 3 := by
  unfold twoColorProb
  norm_num

/-- (b1) 因子倒数上界：`1 / (1 - p_P) ≤ 3`。 -/
lemma inv_one_sub_twoColorProb_le_three {q h : ℕ} (hq : 2 ≤ q) (hh : 1 ≤ h) :
    1 / (1 - twoColorProb q h) ≤ 3 := by
  have hp : twoColorProb q h ≤ 2 / 3 := twoColorProb_le_two_thirds hq hh
  have h1 : (1 : ℝ) / 3 ≤ 1 - twoColorProb q h := by linarith
  have hpos : 0 < 1 - twoColorProb q h := by linarith
  rw [div_le_iff₀ hpos]
  linarith

/-- (b2) 次数幂上界：`1 / (1 - p_P) ≤ 3 ^ h`（对应 `|b_R| / v_R ≤ 3 ^ Z`）。 -/
lemma inv_one_sub_twoColorProb_le_three_pow {q h : ℕ} (hq : 2 ≤ q) (hh : 1 ≤ h) :
    1 / (1 - twoColorProb q h) ≤ (3 : ℝ) ^ h := by
  calc
    1 / (1 - twoColorProb q h) ≤ 3 := inv_one_sub_twoColorProb_le_three hq hh
    _ = (3 : ℝ) ^ 1 := by norm_num
    _ ≤ (3 : ℝ) ^ h := pow_le_pow_right₀ (by norm_num) hh

/-- 乘积推论：对任意素因子集 `R`，`∏ P ∈ R, 1 / (1 - p_P) ≤ 3 ^ (∑ P ∈ R, deg P)`。 -/
lemma prod_inv_one_sub_twoColorProb_le {ι : Type*} {q : ℕ} (hq : 2 ≤ q)
    (deg : ι → ℕ) (R : Finset ι) (hdeg : ∀ P ∈ R, 1 ≤ deg P) :
    (∏ P ∈ R, (1 / (1 - twoColorProb q (deg P)))) ≤ (3 : ℝ) ^ (∑ P ∈ R, deg P) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun P hP => ?_) (fun P hP => inv_one_sub_twoColorProb_le_three_pow hq (hdeg P hP))
  have hp : twoColorProb q (deg P) ≤ 2 / 3 := twoColorProb_le_two_thirds hq (hdeg P hP)
  have hpos : 0 < 1 - twoColorProb q (deg P) := by linarith
  positivity

/-- (c) 系数绝对值之和上界：`1 + 1 + p_P ≤ 8 / 3 < 3`（对应展开 `X_P - p_P`）。 -/
lemma twoColorProb_coeff_sum_le {q h : ℕ} (hq : 2 ≤ q) (hh : 1 ≤ h) :
    1 + 1 + twoColorProb q h ≤ 8 / 3 ∧ 1 + 1 + twoColorProb q h < 3 := by
  have hp : twoColorProb q h ≤ 2 / 3 := twoColorProb_le_two_thirds hq hh
  exact ⟨by linarith, by linarith⟩

/-- (d1) 围道常数紧界：`1 / (√2 - 1) < 3`。 -/
theorem contour_factor_bound : 1 / (Real.sqrt 2 - 1) < 3 := by
  have h43 : (4 : ℝ) / 3 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpos : 0 < Real.sqrt 2 - 1 := by linarith
  rw [div_lt_iff₀ hpos]
  linarith

/-- (d2) 复平面围道 `‖x‖ = (√q)⁻¹` 上的局部因子界：`‖x^h / (1 + x^h)‖ ≤ 1 / (√2 - 1) < 3`
（对应 `CP20-Q4` 式 (19) 围道估计）。 -/
theorem contour_local_factor_le {q h : ℕ} (hq : 2 ≤ q) (hh : 1 ≤ h)
    {x : ℂ} (hx : ‖x‖ = (Real.sqrt (q : ℝ))⁻¹) :
    ‖x ^ h / (1 + x ^ h)‖ ≤ 1 / (Real.sqrt 2 - 1) ∧ ‖x ^ h / (1 + x ^ h)‖ < 3 := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_le : Real.sqrt 2 ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt hq2
  have hsqrtq_pos : (0 : ℝ) < Real.sqrt (q : ℝ) := lt_of_lt_of_le hsqrt2_pos hsqrt2_le
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hx_nonneg : 0 ≤ ‖x‖ := norm_nonneg x
  have hx_le : ‖x‖ ≤ (Real.sqrt 2)⁻¹ := by
    rw [hx]
    exact inv_anti₀ hsqrt2_pos hsqrt2_le
  have hinv_lt1 : (Real.sqrt 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt2_gt1
  have hxh_le : ‖x ^ h‖ ≤ (Real.sqrt 2)⁻¹ := by
    rw [norm_pow]
    calc
      ‖x‖ ^ h ≤ ‖x‖ ^ 1 := pow_le_pow_of_le_one hx_nonneg (le_of_lt (lt_of_le_of_lt hx_le hinv_lt1)) hh
      _ = ‖x‖ := pow_one _
      _ ≤ (Real.sqrt 2)⁻¹ := hx_le
  have h1sub_pos : 0 < 1 - ‖x ^ h‖ := by linarith
  have hrev : 1 - ‖x ^ h‖ ≤ ‖1 + x ^ h‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (-(x ^ h))
    rw [norm_one, norm_neg, sub_neg_eq_add] at htri
    exact htri
  have hden_pos : 0 < ‖1 + x ^ h‖ := lt_of_lt_of_le h1sub_pos hrev
  have hbound : ‖x ^ h / (1 + x ^ h)‖ ≤ 1 / (Real.sqrt 2 - 1) := by
    rw [norm_div]
    calc
      ‖x ^ h‖ / ‖1 + x ^ h‖ ≤ ‖x ^ h‖ / (1 - ‖x ^ h‖) :=
        div_le_div_of_nonneg_left (norm_nonneg _) h1sub_pos hrev
      _ ≤ (Real.sqrt 2)⁻¹ / (1 - (Real.sqrt 2)⁻¹) := by
        have h1sub2_pos : 0 < 1 - (Real.sqrt 2)⁻¹ := by linarith
        rw [div_le_div_iff₀ h1sub_pos h1sub2_pos]
        nlinarith
      _ = 1 / (Real.sqrt 2 - 1) := by
        have hne : Real.sqrt 2 ≠ 0 := hsqrt2_pos.ne'
        have hne1 : Real.sqrt 2 - 1 ≠ 0 := by linarith
        field_simp [hne, hne1]
  exact ⟨hbound, lt_of_le_of_lt hbound contour_factor_bound⟩

/-- **双色模型参数与 `q = 2` 极端紧界汇总定理（`two_color_prob_bounds`）**。 -/
theorem two_color_prob_bounds {q h : ℕ} (hq : 2 ≤ q) (hh : 1 ≤ h) :
    (0 < twoColorProb q h ∧ twoColorProb q h ≤ 2 / 3) ∧
    (1 / (1 - twoColorProb q h) ≤ 3 ∧ 1 / (1 - twoColorProb q h) ≤ (3 : ℝ) ^ h) ∧
    (1 + 1 + twoColorProb q h ≤ 8 / 3 ∧ 1 + 1 + twoColorProb q h < 3) ∧
    (1 / (Real.sqrt 2 - 1) < 3) :=
  ⟨⟨twoColorProb_pos hq hh, twoColorProb_le_two_thirds hq hh⟩,
   ⟨inv_one_sub_twoColorProb_le_three hq hh, inv_one_sub_twoColorProb_le_three_pow hq hh⟩,
   twoColorProb_coeff_sum_le hq hh,
   contour_factor_bound⟩

end TwoColorProbBounds

/-! ## 第三部分：抽象有限正交平方上界筛（`CP20-Q4` §7 与 §9） -/

section OrthogonalSquareSieve

variable {ι Ω : Type*}

/-- 正交化基：`Z_R(ω) = ∏_{i ∈ R} (X_i(ω) - p_i)`。 -/
def sieveZ (X : ι → Ω → ℝ) (p : ι → ℝ) (R : Finset ι) (ω : Ω) : ℝ :=
  ∏ i ∈ R, (X i ω - p i)

/-- 全零事件下的基值：`b_R = ∏_{i ∈ R} (-p_i)`。 -/
def sieveB (p : ι → ℝ) (R : Finset ι) : ℝ :=
  ∏ i ∈ R, (-p i)

/-- 独立模型方差：`v_R = ∏_{i ∈ R} p_i (1 - p_i)`。 -/
def sieveV (p : ι → ℝ) (R : Finset ι) : ℝ :=
  ∏ i ∈ R, (p i * (1 - p i))

/-- 截断族 `D` 上的筛分母：`B_0 = ∑_{R ∈ D} b_R^2 / v_R`。 -/
def sieveB0 (p : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ R ∈ D, (sieveB p R) ^ 2 / sieveV p R

/-- 正交平方筛权：`W_D(ω) = ((∑_{R ∈ D} (b_R / v_R) * Z_R(ω)) / B_0)^2`。 -/
def sieveWeight (X : ι → Ω → ℝ) (p : ι → ℝ) (D : Finset (Finset ι)) (ω : Ω) : ℝ :=
  ((∑ R ∈ D, (sieveB p R / sieveV p R) * sieveZ X p R ω) / sieveB0 p D) ^ 2

/-- 当 `p_i ∈ (0, 1)` 时，`v_R > 0`。 -/
lemma sieveV_pos {I R : Finset ι} {p : ι → ℝ} (hRI : R ⊆ I)
    (hp : ∀ i ∈ I, 0 < p i ∧ p i < 1) : 0 < sieveV p R := by
  unfold sieveV
  refine Finset.prod_pos fun i hi => ?_
  have ⟨h0, h1⟩ := hp i (hRI hi)
  have hsub : 0 < 1 - p i := sub_pos.mpr h1
  positivity

/-- 恒等式：`b_R^2 / v_R = ∏_{i ∈ R} (p_i / (1 - p_i))`。 -/
lemma sieveB_sq_div_sieveV_eq_prod {I R : Finset ι} {p : ι → ℝ} (hRI : R ⊆ I)
    (hp : ∀ i ∈ I, 0 < p i ∧ p i < 1) :
    (sieveB p R) ^ 2 / sieveV p R = ∏ i ∈ R, (p i / (1 - p i)) := by
  unfold sieveB sieveV
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have ⟨h0, h1⟩ := hp i (hRI hi)
  have hp_ne : p i ≠ 0 := h0.ne'
  have h1_ne : 1 - p i ≠ 0 := (sub_pos.mpr h1).ne'
  field_simp [hp_ne, h1_ne]

/-- 截断族 `D ⊆ I.powerset` 非空时，`B_0 > 0`。 -/
lemma sieveB0_pos {I : Finset ι} {D : Finset (Finset ι)} {p : ι → ℝ}
    (hD : D ⊆ I.powerset) (hD_ne : D.Nonempty)
    (hp : ∀ i ∈ I, 0 < p i ∧ p i < 1) : 0 < sieveB0 p D := by
  unfold sieveB0
  refine Finset.sum_pos (fun R hR => ?_) hD_ne
  have hRI : R ⊆ I := Finset.mem_powerset.mp (hD hR)
  rw [sieveB_sq_div_sieveV_eq_prod hRI hp]
  refine Finset.prod_pos fun i hi => ?_
  have ⟨h0, h1⟩ := hp i (hRI hi)
  have hsub : 0 < 1 - p i := sub_pos.mpr h1
  positivity

/-- 当样本 `ω` 满足所有 `i ∈ I` 均无事件（`X i ω = 0`）时，每个 `R ⊆ I` 都有 `Z_R(ω) = b_R`。 -/
lemma sieveZ_eq_sieveB_of_zero {I R : Finset ι} {X : ι → Ω → ℝ} {p : ι → ℝ} {ω : Ω}
    (hRI : R ⊆ I) (hzero : ∀ i ∈ I, X i ω = 0) :
    sieveZ X p R ω = sieveB p R := by
  unfold sieveZ sieveB
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [hzero i (hRI hi), zero_sub]

/-- 当 `ω` 满足所有 `i ∈ I` 均 `X i ω = 0` 时，线性组合精确等于 `B_0`。 -/
theorem sieve_linear_eq_B0_of_zero {I : Finset ι} {D : Finset (Finset ι)}
    {X : ι → Ω → ℝ} {p : ι → ℝ} {ω : Ω}
    (hD : D ⊆ I.powerset) (hzero : ∀ i ∈ I, X i ω = 0) :
    ∑ R ∈ D, (sieveB p R / sieveV p R) * sieveZ X p R ω = sieveB0 p D := by
  unfold sieveB0
  refine Finset.sum_congr rfl fun R hR => ?_
  have hRI : R ⊆ I := Finset.mem_powerset.mp (hD hR)
  rw [sieveZ_eq_sieveB_of_zero hRI hzero]
  ring

/-- **(3a) 筛权逐点上界（`sieve_indicator_le_sq`）**：
对任意截断族 `D ⊆ I.powerset`（非空，且 `p i ∈ (0, 1)`），对**所有** `ω : Ω` 都有：
`(if ∀ i ∈ I, X i ω = 0 then (1 : ℝ) else 0) ≤ ((∑ R ∈ D, (b_R / v_R) * Z_R(ω)) / B_0)^2`。 -/
theorem sieve_indicator_le_sq {I : Finset ι} {D : Finset (Finset ι)}
    {X : ι → Ω → ℝ} {p : ι → ℝ}
    (hD : D ⊆ I.powerset) (hD_ne : D.Nonempty)
    (hp : ∀ i ∈ I, 0 < p i ∧ p i < 1) (ω : Ω) :
    (if ∀ i ∈ I, X i ω = 0 then (1 : ℝ) else 0) ≤
      ((∑ R ∈ D, (sieveB p R / sieveV p R) * sieveZ X p R ω) / sieveB0 p D) ^ 2 := by
  split_ifs with hzero
  · rw [sieve_linear_eq_B0_of_zero hD hzero]
    have hB0_pos : 0 < sieveB0 p D := sieveB0_pos hD hD_ne hp
    rw [div_self hB0_pos.ne', one_pow]
  · exact sq_nonneg _

/-- **(3b) 独立模型精确正交性与主项 `1 / B_0`（`model_sq_expectation_eq_inv_B0`）**：
对任意有限样本空间 `S : Finset Ω` 及权函数 `μ : Ω → ℝ`，若模型期望满足正交条件
`∑ ω ∈ S, μ ω * (Z R₁ ω * Z R₂ ω) = if R₁ = R₂ then v R₁ else 0`，则
`∑ ω ∈ S, μ ω * ((∑ R ∈ D, (b_R / v_R) * Z_R(ω)) / B_0)^2 = 1 / B_0`。 -/
theorem model_sq_expectation_eq_inv_B0 {I : Finset ι} {D : Finset (Finset ι)}
    {S : Finset Ω} {μ : Ω → ℝ} {X : ι → Ω → ℝ} {p : ι → ℝ}
    (hD : D ⊆ I.powerset) (hD_ne : D.Nonempty)
    (hp : ∀ i ∈ I, 0 < p i ∧ p i < 1)
    (horth : ∀ R₁ ∈ D, ∀ R₂ ∈ D,
      ∑ ω ∈ S, μ ω * (sieveZ X p R₁ ω * sieveZ X p R₂ ω) =
        if R₁ = R₂ then sieveV p R₁ else 0) :
    ∑ ω ∈ S, μ ω * ((∑ R ∈ D, (sieveB p R / sieveV p R) * sieveZ X p R ω) / sieveB0 p D) ^ 2 =
      1 / sieveB0 p D := by
  have hB0_pos : 0 < sieveB0 p D := sieveB0_pos hD hD_ne hp
  have hB0_ne : sieveB0 p D ≠ 0 := hB0_pos.ne'
  have hstep1 :
      ∑ ω ∈ S, μ ω * ((∑ R ∈ D, (sieveB p R / sieveV p R) * sieveZ X p R ω) / sieveB0 p D) ^ 2 =
      (1 / (sieveB0 p D) ^ 2) *
        ∑ R₁ ∈ D, ∑ R₂ ∈ D,
          (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
            (∑ ω ∈ S, μ ω * (sieveZ X p R₁ ω * sieveZ X p R₂ ω)) := by
    calc
      ∑ ω ∈ S, μ ω * ((∑ R ∈ D, (sieveB p R / sieveV p R) * sieveZ X p R ω) / sieveB0 p D) ^ 2
          = ∑ ω ∈ S, (1 / (sieveB0 p D) ^ 2) *
              (μ ω * (∑ R ∈ D, (sieveB p R / sieveV p R) * sieveZ X p R ω) ^ 2) := by
            refine Finset.sum_congr rfl fun ω _ => ?_
            ring
      _ = (1 / (sieveB0 p D) ^ 2) *
            ∑ ω ∈ S, μ ω * (∑ R ∈ D, (sieveB p R / sieveV p R) * sieveZ X p R ω) ^ 2 := by
            rw [← Finset.mul_sum]
      _ = (1 / (sieveB0 p D) ^ 2) *
            ∑ ω ∈ S, ∑ R₁ ∈ D, ∑ R₂ ∈ D,
              (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
                (μ ω * (sieveZ X p R₁ ω * sieveZ X p R₂ ω)) := by
            congr 1
            refine Finset.sum_congr rfl fun ω _ => ?_
            rw [sq, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun R₁ _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun R₂ _ => ?_
            ring
      _ = (1 / (sieveB0 p D) ^ 2) *
            ∑ R₁ ∈ D, ∑ R₂ ∈ D,
              (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
                (∑ ω ∈ S, μ ω * (sieveZ X p R₁ ω * sieveZ X p R₂ ω)) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun R₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun R₂ _ => ?_
            rw [← Finset.mul_sum]
  rw [hstep1]
  have hstep2 :
      ∑ R₁ ∈ D, ∑ R₂ ∈ D,
        (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
          (∑ ω ∈ S, μ ω * (sieveZ X p R₁ ω * sieveZ X p R₂ ω)) =
      sieveB0 p D := by
    unfold sieveB0
    refine Finset.sum_congr rfl fun R₁ hR₁ => ?_
    have hR₁I : R₁ ⊆ I := Finset.mem_powerset.mp (hD hR₁)
    have hv_ne : sieveV p R₁ ≠ 0 := (sieveV_pos hR₁I hp).ne'
    calc
      ∑ R₂ ∈ D,
          (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
            (∑ ω ∈ S, μ ω * (sieveZ X p R₁ ω * sieveZ X p R₂ ω))
          = ∑ R₂ ∈ D,
              (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
                (if R₁ = R₂ then sieveV p R₁ else 0) := by
            refine Finset.sum_congr rfl fun R₂ hR₂ => ?_
            rw [horth R₁ hR₁ R₂ hR₂]
      _ = (sieveB p R₁ / sieveV p R₁) * (sieveB p R₁ / sieveV p R₁) * sieveV p R₁ := by
            rw [Finset.sum_eq_single R₁]
            · simp
            · intro R₂ _ hne
              simp [hne.symm]
            · intro hnot
              exact absurd hR₁ hnot
      _ = (sieveB p R₁) ^ 2 / sieveV p R₁ := by
            field_simp [hv_ne]
  rw [hstep2]
  field_simp [hB0_ne]

/-- 规范有限独立 Bernoulli 乘积模型上的点质量：`μ_ind(T) = (∏_{i ∈ T} p_i) * (∏_{i ∈ I \ T} (1 - p_i))`。 -/
def indepMeasure (I : Finset ι) (p : ι → ℝ) (T : Finset ι) : ℝ :=
  (∏ i ∈ T, p i) * (∏ i ∈ I \ T, (1 - p i))

/-- 规范有限独立模型上的事件指示函数：`X_ind i T = 1` 若 `i ∈ T`，否则 `0`。 -/
def indepInd (i : ι) (T : Finset ι) : ℝ :=
  if i ∈ T then 1 else 0

/-- 辅助展开：在 `I.powerset` 上，逐点可分离函数 `∏_{i ∈ I} (if i ∈ T then a i else b i)`
的总和等于 `∏_{i ∈ I} (a i + b i)`。 -/
lemma sum_powerset_prod_ite (I : Finset ι) (a b : ι → ℝ) :
    ∑ T ∈ I.powerset, (∏ i ∈ I, if i ∈ T then a i else b i) =
      ∏ i ∈ I, (a i + b i) := by
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hTI : T ⊆ I := Finset.mem_powerset.mp hT
  rw [← Finset.prod_sdiff hTI, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    simp [hi]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hnot : i ∉ T := (Finset.mem_sdiff.mp hi).2
    simp [hnot]

/-- 规范有限独立 Bernoulli 乘积模型精确满足正交性条件：
`∑ T ∈ I.powerset, indepMeasure I p T * (Z_{R₁}(T) * Z_{R₂}(T)) = if R₁ = R₂ then v_{R₁} else 0`。 -/
theorem indep_model_orthogonality (I : Finset ι) (p : ι → ℝ)
    {R₁ R₂ : Finset ι} (hR₁ : R₁ ⊆ I) (hR₂ : R₂ ⊆ I) :
    ∑ T ∈ I.powerset, indepMeasure I p T *
        (sieveZ indepInd p R₁ T * sieveZ indepInd p R₂ T) =
      if R₁ = R₂ then sieveV p R₁ else 0 := by
  let a : ι → ℝ := fun i =>
    p i * (if i ∈ R₁ then (1 - p i) else 1) * (if i ∈ R₂ then (1 - p i) else 1)
  let b : ι → ℝ := fun i =>
    (1 - p i) * (if i ∈ R₁ then (-p i) else 1) * (if i ∈ R₂ then (-p i) else 1)
  have hterm : ∀ T ∈ I.powerset,
      indepMeasure I p T * (sieveZ indepInd p R₁ T * sieveZ indepInd p R₂ T) =
        ∏ i ∈ I, if i ∈ T then a i else b i := by
    intro T hT
    have hTI : T ⊆ I := Finset.mem_powerset.mp hT
    have hmeas : indepMeasure I p T = ∏ i ∈ I, if i ∈ T then p i else (1 - p i) := by
      unfold indepMeasure
      rw [mul_comm (∏ i ∈ T, p i), ← Finset.prod_sdiff hTI]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_sdiff.mp hi).2]
      · exact Finset.prod_congr rfl fun i hi => by simp [hi]
    have hZ₁ : sieveZ indepInd p R₁ T =
        ∏ i ∈ I, if i ∈ T then (if i ∈ R₁ then 1 - p i else 1)
          else (if i ∈ R₁ then -p i else 1) := by
      unfold sieveZ indepInd
      rw [← Finset.prod_sdiff hR₁]
      have hone : (∏ i ∈ I \ R₁, if i ∈ T then (if i ∈ R₁ then 1 - p i else 1)
          else (if i ∈ R₁ then -p i else 1)) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hnot : i ∉ R₁ := (Finset.mem_sdiff.mp hi).2
        simp [hnot]
      rw [hone, one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      by_cases hiT : i ∈ T <;> simp [hi, hiT]
    have hZ₂ : sieveZ indepInd p R₂ T =
        ∏ i ∈ I, if i ∈ T then (if i ∈ R₂ then 1 - p i else 1)
          else (if i ∈ R₂ then -p i else 1) := by
      unfold sieveZ indepInd
      rw [← Finset.prod_sdiff hR₂]
      have hone : (∏ i ∈ I \ R₂, if i ∈ T then (if i ∈ R₂ then 1 - p i else 1)
          else (if i ∈ R₂ then -p i else 1)) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hnot : i ∉ R₂ := (Finset.mem_sdiff.mp hi).2
        simp [hnot]
      rw [hone, one_mul]
      refine Finset.prod_congr rfl fun i hi => ?_
      by_cases hiT : i ∈ T <;> simp [hi, hiT]
    rw [hmeas, hZ₁, hZ₂, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hiT : i ∈ T <;> simp [hiT, a, b, mul_assoc]
  rw [Finset.sum_congr rfl hterm, sum_powerset_prod_ite]
  by_cases heq : R₁ = R₂
  · subst heq
    simp only [↓reduceIte, sieveV]
    rw [← Finset.prod_sdiff hR₁]
    have hone : (∏ i ∈ I \ R₁, (a i + b i)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hnot : i ∉ R₁ := (Finset.mem_sdiff.mp hi).2
      simp only [a, b, hnot, ↓reduceIte, mul_one]
      ring
    rw [hone, one_mul]
    refine Finset.prod_congr rfl fun i hi => ?_
    simp only [a, b, hi, ↓reduceIte]
    ring
  · simp only [heq, ↓reduceIte]
    have hdiff : ∃ i ∈ I, (i ∈ R₁ ∧ i ∉ R₂) ∨ (i ∉ R₁ ∧ i ∈ R₂) := by
      by_contra hall
      push Not at hall
      apply heq
      ext i
      constructor
      · intro hi1
        have hiI := hR₁ hi1
        exact (hall i hiI).1 hi1
      · intro hi2
        have hiI := hR₂ hi2
        by_contra hi1
        exact (hall i hiI).2 hi1 hi2
    rcases hdiff with ⟨i, hiI, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine Finset.prod_eq_zero hiI ?_
      simp only [a, b, h1, h2, ↓reduceIte, mul_one]
      ring
    · refine Finset.prod_eq_zero hiI ?_
      simp only [a, b, h1, h2, ↓reduceIte, mul_one]
      ring

/-- **抽象有限正交平方上界筛主定理（`orthogonal_square_upper_sieve`）**：
给定有限样本空间 `S`、非负实际测度 `μ`、参考正交模型测度 `μ_mod` 及转移误差界 `err`，
若 `μ_mod` 在截断族 `D` 上满足正交性且
`|∑ ω ∈ S, μ ω * sieveWeight X p D ω - ∑ ω ∈ S, μ_mod ω * sieveWeight X p D ω| ≤ err`，则：
`∑ ω ∈ S, μ ω * (if ∀ i ∈ I, X i ω = 0 then (1 : ℝ) else 0) ≤ 1 / sieveB0 p D + err`。 -/
theorem orthogonal_square_upper_sieve {I : Finset ι} {D : Finset (Finset ι)}
    {S : Finset Ω} {μ μ_mod : Ω → ℝ} {X : ι → Ω → ℝ} {p : ι → ℝ} {err : ℝ}
    (hD : D ⊆ I.powerset) (hD_ne : D.Nonempty)
    (hp : ∀ i ∈ I, 0 < p i ∧ p i < 1)
    (hμ_nonneg : ∀ ω ∈ S, 0 ≤ μ ω)
    (horth : ∀ R₁ ∈ D, ∀ R₂ ∈ D,
      ∑ ω ∈ S, μ_mod ω * (sieveZ X p R₁ ω * sieveZ X p R₂ ω) =
        if R₁ = R₂ then sieveV p R₁ else 0)
    (herr : |∑ ω ∈ S, μ ω * sieveWeight X p D ω -
             ∑ ω ∈ S, μ_mod ω * sieveWeight X p D ω| ≤ err) :
    ∑ ω ∈ S, μ ω * (if ∀ i ∈ I, X i ω = 0 then (1 : ℝ) else 0) ≤
      1 / sieveB0 p D + err := by
  have h1 : ∑ ω ∈ S, μ ω * (if ∀ i ∈ I, X i ω = 0 then (1 : ℝ) else 0) ≤
      ∑ ω ∈ S, μ ω * sieveWeight X p D ω := by
    refine Finset.sum_le_sum fun ω hω => ?_
    exact mul_le_mul_of_nonneg_left (sieve_indicator_le_sq hD hD_ne hp ω) (hμ_nonneg ω hω)
  have h2 : ∑ ω ∈ S, μ_mod ω * sieveWeight X p D ω = 1 / sieveB0 p D :=
    model_sq_expectation_eq_inv_B0 hD hD_ne hp horth
  have h3 : ∑ ω ∈ S, μ ω * sieveWeight X p D ω ≤
      ∑ ω ∈ S, μ_mod ω * sieveWeight X p D ω + err := by
    have hle := (abs_le.mp herr).2
    linarith
  linarith

/-! ### (3c) Markov 截断质量 `≥ 1/2` 引理（`markov_truncation_half`） -/

/-- 全质量恒等式：`∑_{R ⊆ I} ∏_{i ∈ R} (p_i / (1 - p_i)) = ∏_{i ∈ I} (1 / (1 - p_i))`。 -/
lemma sum_powerset_ratio_eq_prod (I : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ I, p i ≠ 1) :
    ∑ R ∈ I.powerset, (∏ i ∈ R, (p i / (1 - p i))) =
      ∏ i ∈ I, (1 / (1 - p i)) := by
  have h1 : ∏ i ∈ I, (1 / (1 - p i)) = ∏ i ∈ I, (p i / (1 - p i) + 1) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : 1 - p i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hp i hi))
    field_simp [hne]
    ring
  rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun R _ => ?_
  simp

/-- 伴随概率律恒等式：`indepMeasure I p R * ∏_{i ∈ I} (1 / (1 - p_i)) = ∏_{i ∈ R} (p_i / (1 - p_i))`。 -/
lemma indepMeasure_mul_Binf_eq_ratio {I R : Finset ι} {p : ι → ℝ}
    (hRI : R ⊆ I) (hp : ∀ i ∈ I, p i ≠ 1) :
    indepMeasure I p R * (∏ i ∈ I, (1 / (1 - p i))) =
      ∏ i ∈ R, (p i / (1 - p i)) := by
  unfold indepMeasure
  rw [← Finset.prod_sdiff hRI]
  have hcancel : (∏ i ∈ I \ R, (1 - p i)) * (∏ i ∈ I \ R, (1 / (1 - p i))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i hi => ?_
    have hiI : i ∈ I := (Finset.mem_sdiff.mp hi).1
    have hne : 1 - p i ≠ 0 := sub_ne_zero.mpr (Ne.symm (hp i hiI))
    field_simp [hne]
  have hR : (∏ i ∈ R, p i) * (∏ i ∈ R, (1 / (1 - p i))) = ∏ i ∈ R, (p i / (1 - p i)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    ring
  calc
    (∏ i ∈ R, p i) * (∏ i ∈ I \ R, (1 - p i)) *
        ((∏ i ∈ I \ R, (1 / (1 - p i))) * (∏ i ∈ R, (1 / (1 - p i))))
        = ((∏ i ∈ R, p i) * (∏ i ∈ R, (1 / (1 - p i)))) *
          ((∏ i ∈ I \ R, (1 - p i)) * (∏ i ∈ I \ R, (1 / (1 - p i)))) := by ring
    _ = (∏ i ∈ R, (p i / (1 - p i))) * 1 := by rw [hR, hcancel]
    _ = ∏ i ∈ R, (p i / (1 - p i)) := mul_one _

/-- 独立模型下总次数的期望精确等于 `∑_{i ∈ I} deg(i) * p_i`。 -/
lemma expected_degree_indepMeasure (I : Finset ι) (p : ι → ℝ) (deg : ι → ℝ) :
    ∑ R ∈ I.powerset, indepMeasure I p R * (∑ i ∈ R, deg i) =
      ∑ i ∈ I, deg i * p i := by
  have hswap :
      ∑ R ∈ I.powerset, indepMeasure I p R * (∑ i ∈ R, deg i) =
      ∑ i ∈ I, deg i * (∑ R ∈ I.powerset, if i ∈ R then indepMeasure I p R else 0) := by
    calc
      ∑ R ∈ I.powerset, indepMeasure I p R * (∑ i ∈ R, deg i)
          = ∑ R ∈ I.powerset, ∑ i ∈ I,
              (if i ∈ R then deg i * indepMeasure I p R else 0) := by
            refine Finset.sum_congr rfl fun R hR => ?_
            have hRI : R ⊆ I := Finset.mem_powerset.mp hR
            rw [Finset.mul_sum, ← Finset.sum_filter]
            have hfilt : I.filter (fun i => i ∈ R) = R := by
              ext i
              simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨hRI h, h⟩⟩
            rw [hfilt]
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ = ∑ i ∈ I, ∑ R ∈ I.powerset,
            (if i ∈ R then deg i * indepMeasure I p R else 0) := Finset.sum_comm
      _ = ∑ i ∈ I, deg i * (∑ R ∈ I.powerset, if i ∈ R then indepMeasure I p R else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun R _ => ?_
            split_ifs <;> ring
  rw [hswap]
  refine Finset.sum_congr rfl fun i hi => ?_
  congr 1
  let a : ι → ℝ := fun k => p k
  let b : ι → ℝ := fun k => if k = i then 0 else (1 - p k)
  have hrewrite : ∀ R ∈ I.powerset,
      (if i ∈ R then indepMeasure I p R else 0) =
        ∏ k ∈ I, if k ∈ R then a k else b k := by
    intro R hR
    have hRI : R ⊆ I := Finset.mem_powerset.mp hR
    by_cases hiR : i ∈ R
    · simp only [hiR, ↓reduceIte, indepMeasure]
      rw [mul_comm (∏ k ∈ R, p k), ← Finset.prod_sdiff hRI]
      congr 1
      · refine Finset.prod_congr rfl fun k hk => ?_
        have hk_not : k ∉ R := (Finset.mem_sdiff.mp hk).2
        have hkne : k ≠ i := fun heq => hk_not (heq ▸ hiR)
        simp [hk_not, hkne, b]
      · refine Finset.prod_congr rfl fun k hk => ?_
        simp [hk, a]
    · simp only [hiR, ↓reduceIte]
      symm
      refine Finset.prod_eq_zero hi ?_
      simp [hiR, b]
  rw [Finset.sum_congr rfl hrewrite, sum_powerset_prod_ite]
  rw [← Finset.mul_prod_erase I (fun k => a k + b k) hi]
  have hself : a i + b i = p i := by simp [a, b]
  have hrest : (∏ k ∈ I.erase i, (a k + b k)) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hkne : k ≠ i := (Finset.mem_erase.mp hk).1
    simp only [a, b, hkne, ↓reduceIte]
    ring
  rw [hself, hrest, mul_one]

/-- 权重化期望次数恒等式：`∑_{R ⊆ I} (∏_{i ∈ R} p_i/(1-p_i)) * (∑_{i ∈ R} deg i) = B_inf * ∑_{i ∈ I} deg i * p_i`。 -/
lemma weighted_degree_sum_eq (I : Finset ι) (p : ι → ℝ) (deg : ι → ℝ)
    (hp : ∀ i ∈ I, p i ≠ 1) :
    ∑ R ∈ I.powerset, (∏ i ∈ R, (p i / (1 - p i))) * (∑ i ∈ R, deg i) =
      (∏ i ∈ I, (1 / (1 - p i))) * (∑ i ∈ I, deg i * p i) := by
  rw [← expected_degree_indepMeasure I p deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun R hR => ?_
  have hRI : R ⊆ I := Finset.mem_powerset.mp hR
  rw [← indepMeasure_mul_Binf_eq_ratio hRI hp]
  ring

/-- **(3c) Markov 截断质量 `≥ 1/2` 引理（`markov_truncation_half`）**：
在独立乘积模型中，设 `B_inf = ∏_{i ∈ I} (1 / (1 - p_i))`，`deg : ι → ℝ` 非负，截断上限 `Z : ℝ`。
若期望次数 `∑_{i ∈ I} deg(i) * p_i < Z / 2`，则截断和
`B_0 = ∑_{R ∈ I.powerset, ∑_{i ∈ R} deg(i) ≤ Z} ∏_{i ∈ R} (p_i / (1 - p_i))`
满足：
1. `B_0 ≥ B_inf / 2`；
2. `1 / B_0 ≤ 2 * ∏_{i ∈ I} (1 - p_i)`。 -/
theorem markov_truncation_half {I : Finset ι} {p deg : ι → ℝ} {Z : ℝ}
    (hp : ∀ i ∈ I, 0 < p i ∧ p i < 1)
    (hdeg : ∀ i ∈ I, 0 ≤ deg i)
    (hexp : ∑ i ∈ I, deg i * p i < Z / 2) :
    let B_inf : ℝ := ∏ i ∈ I, (1 / (1 - p i))
    let D : Finset (Finset ι) := I.powerset.filter (fun R => ∑ i ∈ R, deg i ≤ Z)
    let B0 : ℝ := ∑ R ∈ D, ∏ i ∈ R, (p i / (1 - p i))
    B_inf / 2 ≤ B0 ∧ 1 / B0 ≤ 2 * ∏ i ∈ I, (1 - p i) := by
  intro B_inf D B0
  have hp_ne1 : ∀ i ∈ I, p i ≠ 1 := fun i hi => (hp i hi).2.ne
  have hexp_nonneg : 0 ≤ ∑ i ∈ I, deg i * p i := by
    refine Finset.sum_nonneg fun i hi => ?_
    exact mul_nonneg (hdeg i hi) (le_of_lt (hp i hi).1)
  have hZ_pos : 0 < Z := by linarith
  have hBinf_pos : 0 < B_inf := by
    refine Finset.prod_pos fun i hi => ?_
    have hsub : 0 < 1 - p i := sub_pos.mpr (hp i hi).2
    positivity
  have hw_nonneg : ∀ R ∈ I.powerset, 0 ≤ ∏ i ∈ R, (p i / (1 - p i)) := by
    intro R hR
    have hRI : R ⊆ I := Finset.mem_powerset.mp hR
    refine Finset.prod_nonneg fun i hi => ?_
    have ⟨h0, h1⟩ := hp i (hRI hi)
    have hsub : 0 < 1 - p i := sub_pos.mpr h1
    positivity
  let Dc : Finset (Finset ι) := I.powerset.filter (fun R => ¬ (∑ i ∈ R, deg i ≤ Z))
  have hsplit : B0 + ∑ R ∈ Dc, ∏ i ∈ R, (p i / (1 - p i)) = B_inf := by
    have h := Finset.sum_filter_add_sum_filter_not I.powerset
      (fun R => ∑ i ∈ R, deg i ≤ Z) (fun R => ∏ i ∈ R, (p i / (1 - p i)))
    rw [sum_powerset_ratio_eq_prod I p hp_ne1] at h
    exact h
  have hmarkov : Z * (∑ R ∈ Dc, ∏ i ∈ R, (p i / (1 - p i))) ≤
      B_inf * (∑ i ∈ I, deg i * p i) := by
    calc
      Z * (∑ R ∈ Dc, ∏ i ∈ R, (p i / (1 - p i)))
          = ∑ R ∈ Dc, (∏ i ∈ R, (p i / (1 - p i))) * Z := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun R _ => mul_comm _ _
      _ ≤ ∑ R ∈ Dc, (∏ i ∈ R, (p i / (1 - p i))) * (∑ i ∈ R, deg i) := by
            refine Finset.sum_le_sum fun R hR => ?_
            have hmem := Finset.mem_filter.mp hR
            have hgt : Z < ∑ i ∈ R, deg i := not_le.mp hmem.2
            exact mul_le_mul_of_nonneg_left (le_of_lt hgt) (hw_nonneg R hmem.1)
      _ ≤ ∑ R ∈ I.powerset, (∏ i ∈ R, (p i / (1 - p i))) * (∑ i ∈ R, deg i) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro R hR _
            have hRI : R ⊆ I := Finset.mem_powerset.mp hR
            have hd : 0 ≤ ∑ i ∈ R, deg i := Finset.sum_nonneg fun i hi => hdeg i (hRI hi)
            exact mul_nonneg (hw_nonneg R hR) hd
      _ = B_inf * (∑ i ∈ I, deg i * p i) := weighted_degree_sum_eq I p deg hp_ne1
  have htail_le : ∑ R ∈ Dc, ∏ i ∈ R, (p i / (1 - p i)) ≤ B_inf / 2 := by
    have hmul : Z * (∑ R ∈ Dc, ∏ i ∈ R, (p i / (1 - p i))) ≤ Z * (B_inf / 2) := by
      calc
        Z * (∑ R ∈ Dc, ∏ i ∈ R, (p i / (1 - p i)))
            ≤ B_inf * (∑ i ∈ I, deg i * p i) := hmarkov
        _ ≤ B_inf * (Z / 2) := mul_le_mul_of_nonneg_left (le_of_lt hexp) (le_of_lt hBinf_pos)
        _ = Z * (B_inf / 2) := by ring
    exact le_of_mul_le_mul_left hmul hZ_pos
  have hB0_ge : B_inf / 2 ≤ B0 := by linarith
  have hB0_pos : 0 < B0 := by linarith
  have hinv_prod : 1 / B_inf = ∏ i ∈ I, (1 - p i) := by
    change 1 / (∏ i ∈ I, (1 / (1 - p i))) = ∏ i ∈ I, (1 - p i)
    rw [one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  have hinv_le : 1 / B0 ≤ 2 * ∏ i ∈ I, (1 - p i) := by
    rw [← hinv_prod]
    have hstep : 1 / B0 ≤ 1 / (B_inf / 2) :=
      one_div_le_one_div_of_le (by linarith) hB0_ge
    calc
      1 / B0 ≤ 1 / (B_inf / 2) := hstep
      _ = 2 * (1 / B_inf) := by field_simp [hBinf_pos.ne']
  exact ⟨hB0_ge, hinv_le⟩

/-- 桥接推论：用 `sieveB0` 直接表述的 Markov 截断界。 -/
theorem sieveB0_markov_truncation_half {I : Finset ι} {p deg : ι → ℝ} {Z : ℝ}
    (hp : ∀ i ∈ I, 0 < p i ∧ p i < 1)
    (hdeg : ∀ i ∈ I, 0 ≤ deg i)
    (hexp : ∑ i ∈ I, deg i * p i < Z / 2) :
    let D : Finset (Finset ι) := I.powerset.filter (fun R => ∑ i ∈ R, deg i ≤ Z)
    (∏ i ∈ I, (1 / (1 - p i))) / 2 ≤ sieveB0 p D ∧
      1 / sieveB0 p D ≤ 2 * ∏ i ∈ I, (1 - p i) := by
  intro D
  have hB0_eq : sieveB0 p D = ∑ R ∈ D, ∏ i ∈ R, (p i / (1 - p i)) := by
    unfold sieveB0
    refine Finset.sum_congr rfl fun R hR => ?_
    have hRI : R ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
    exact sieveB_sq_div_sieveV_eq_prod hRI hp
  rw [hB0_eq]
  exact markov_truncation_half hp hdeg hexp

/-! ### (3d) 第 9 节按 `2j + 1` 求和恒等式（`CP20-Q4.tex:322-326`） -/

/-- **(3d) 第 9 节按 `2j + 1` 求和恒等式（`sum_odd_eq_sq`）**：
对任意自然数 `b, W : ℕ`，
`∑ j ∈ Finset.range W, (2 * j + 1) * (if j < b then 1 else 0) = (min b W) ^ 2`。 -/
theorem sum_odd_eq_sq (b W : ℕ) :
    ∑ j ∈ Finset.range W, (2 * j + 1) * (if j < b then 1 else 0) = (min b W) ^ 2 := by
  induction W with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hk : k < b
    · have hmin1 : min b k = k := min_eq_right (Nat.le_of_lt hk)
      have hmin2 : min b (k + 1) = k + 1 := min_eq_right hk
      simp only [hk, ↓reduceIte, mul_one, hmin1, hmin2]
      ring
    · have hle : b ≤ k := Nat.le_of_not_lt hk
      have hmin1 : min b k = b := min_eq_left hle
      have hmin2 : min b (k + 1) = b := min_eq_left (Nat.le_succ_of_le hle)
      simp only [hk, ↓reduceIte, mul_zero, add_zero, hmin1, hmin2]

/-- 实数版 `2j + 1` 求和恒等式。 -/
theorem sum_odd_eq_sq_real (b W : ℕ) :
    ∑ j ∈ Finset.range W, ((2 * j + 1 : ℕ) : ℝ) * (if j < b then (1 : ℝ) else 0) =
      ((min b W : ℕ) : ℝ) ^ 2 := by
  have h := congrArg (fun n : ℕ => (n : ℝ)) (sum_odd_eq_sq b W)
  push_cast at h
  rw [Nat.cast_min, ← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hlt : j < b <;> simp [hlt]

/-- 第 9 节计费求和交换恒等式（`CP20-Q4.tex:322-326`）：
`∑_{ω ∈ S} μ(ω) * 1_{E(ω)} * min(b(ω), W)^2 = ∑_{j=0}^{W-1} (2j + 1) * ∑_{ω ∈ S} μ(ω) * 1_{E(ω) ∧ j < b(ω)}`。 -/
theorem weighted_min_sq_eq_sum_odd (S : Finset Ω) (μ : Ω → ℝ)
    (E : Ω → Prop) (b : Ω → ℕ) (W : ℕ) :
    ∑ ω ∈ S, μ ω * (if E ω then ((min (b ω) W : ℕ) : ℝ) ^ 2 else 0) =
      ∑ j ∈ Finset.range W, ((2 * j + 1 : ℕ) : ℝ) *
        (∑ ω ∈ S, μ ω * (if E ω ∧ j < b ω then (1 : ℝ) else 0)) := by
  calc
    ∑ ω ∈ S, μ ω * (if E ω then ((min (b ω) W : ℕ) : ℝ) ^ 2 else 0)
        = ∑ ω ∈ S, ∑ j ∈ Finset.range W,
            ((2 * j + 1 : ℕ) : ℝ) * (μ ω * (if E ω ∧ j < b ω then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun ω _ => ?_
          rw [← sum_odd_eq_sq_real (b ω) W]
          by_cases hE : E ω
          · simp only [hE, ↓reduceIte, true_and, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          · simp only [hE, ↓reduceIte, false_and, mul_zero, Finset.sum_const_zero]
    _ = ∑ j ∈ Finset.range W, ∑ ω ∈ S,
          ((2 * j + 1 : ℕ) : ℝ) * (μ ω * (if E ω ∧ j < b ω then (1 : ℝ) else 0)) :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.range W, ((2 * j + 1 : ℕ) : ℝ) *
          (∑ ω ∈ S, μ ω * (if E ω ∧ j < b ω then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

end OrthogonalSquareSieve

end BHQ4

-- 公理核验：仅允许标准 3 公理（propext, Classical.choice, Quot.sound）
#print axioms BHQ4.two_color_divisor_switch
#print axioms BHQ4.two_color_divisor_switch_bijOn
#print axioms BHQ4.two_color_switch_coprime_and_squarefree
#print axioms BHQ4.two_color_prob_bounds
#print axioms BHQ4.contour_local_factor_le
#print axioms BHQ4.sieve_indicator_le_sq
#print axioms BHQ4.model_sq_expectation_eq_inv_B0
#print axioms BHQ4.indep_model_orthogonality
#print axioms BHQ4.orthogonal_square_upper_sieve
#print axioms BHQ4.markov_truncation_half
#print axioms BHQ4.sieveB0_markov_truncation_half
#print axioms BHQ4.sum_odd_eq_sq
#print axioms BHQ4.weighted_min_sq_eq_sum_odd
