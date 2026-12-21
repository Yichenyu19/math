import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CP20-Q4 光滑截断权函数与四项二阶差分界（`CP20-Q4.tex` §§6, 8, 9）

对应 `CP20-Q4.tex` 第 200 行与第 311–320 行：
定义奇 $C^1$ 分段三次函数 `f : ℝ → ℝ`：
- 当 `|x| ≤ 1` 时 `f x = x`；
- 当 `1 ≤ x ≤ 2` 时 `f x = (2 - x)^2 * (4 - 3 * (2 - x))`；
- 当 `x ≥ 2` 时 `f x = 0`；
- 对负半轴奇延拓 `f (-x) = - f x`。

缩放权函数 `g W x = W * f (x / W)`（`W > 0`），并严格证明：
1. 奇函数性、支集与边界值；
2. 全域连续可微（`HasDerivAt f (fDerivVal x) x`），导数一致有界 `|fDerivVal x| ≤ 2` 且 10-Lipschitz；
3. 核心四项二阶差分界（式 (21) 后第 9 节）：
   `|g W x - g W (x + a) - g W (x + b) + g W (x + a + b)| ≤ 10 * min a W * min b W / W`。
-/

namespace BHQ4

/-- 非负半轴上的分段三次原型函数。 -/
noncomputable def fPos (x : ℝ) : ℝ :=
  if x ≤ 1 then x
  else if x ≤ 2 then (2 - x) ^ 2 * (4 - 3 * (2 - x))
  else 0

/-- 非负半轴上的导数显式公式。 -/
noncomputable def fPosDeriv (x : ℝ) : ℝ :=
  if x ≤ 1 then 1
  else if x ≤ 2 then 9 * x ^ 2 - 28 * x + 20
  else 0

/-- 全实轴上的奇 $C^1$ 光滑截断函数 `f`（`CP20-Q4.tex:200`）。 -/
noncomputable def f (x : ℝ) : ℝ :=
  if 0 ≤ x then fPos x else -fPos (-x)

/-- 全实轴上的导数显式公式（偶函数）。 -/
noncomputable def fDerivVal (x : ℝ) : ℝ :=
  if 0 ≤ x then fPosDeriv x else fPosDeriv (-x)

/-- 缩放后的截断权函数 `g W x = W * f (x / W)`（`CP20-Q4.tex:200`）。 -/
noncomputable def g (W x : ℝ) : ℝ :=
  W * f (x / W)

lemma fPos_zero : fPos 0 = 0 := by simp [fPos]

lemma fPos_one : fPos 1 = 1 := by simp [fPos]

lemma fPos_two : fPos 2 = 0 := by
  unfold fPos
  norm_num

lemma fPosDeriv_zero : fPosDeriv 0 = 1 := by simp [fPosDeriv]

lemma fPosDeriv_one : fPosDeriv 1 = 1 := by simp [fPosDeriv]

lemma fPosDeriv_two : fPosDeriv 2 = 0 := by
  unfold fPosDeriv
  norm_num

/-- `f` 为奇函数。 -/
theorem f_neg (x : ℝ) : f (-x) = -f x := by
  unfold f
  by_cases hx : 0 ≤ x
  · by_cases hx0 : x = 0
    · subst hx0; simp [fPos]
    · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hlt : ¬ (0 ≤ -x) := by linarith
      simp [hx, hlt]
  · have hpos : 0 ≤ -x := by linarith
    simp [hx, hpos]

/-- `fDerivVal` 为偶函数。 -/
theorem fDerivVal_neg (x : ℝ) : fDerivVal (-x) = fDerivVal x := by
  unfold fDerivVal
  by_cases hx : 0 ≤ x
  · by_cases hx0 : x = 0
    · subst hx0; simp
    · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hlt : ¬ (0 ≤ -x) := by linarith
      simp [hx, hlt]
  · have hpos : 0 ≤ -x := by linarith
    simp [hx, hpos]

/-- 当 `|x| ≤ 1` 时 `f x = x`。 -/
theorem f_eq_self {x : ℝ} (hx : |x| ≤ 1) : f x = x := by
  rw [abs_le] at hx
  unfold f fPos
  by_cases h0 : 0 ≤ x
  · simp [h0, hx.2]
  · have h1 : -x ≤ 1 := by linarith
    simp [h0, h1]

/-- 当 `|x| ≥ 2` 时 `f x = 0`。 -/
theorem f_eq_zero {x : ℝ} (hx : 2 ≤ |x|) : f x = 0 := by
  unfold f fPos
  by_cases h0 : 0 ≤ x
  · rw [abs_of_nonneg h0] at hx
    have h1 : ¬ (x ≤ 1) := by linarith
    by_cases h2 : x = 2
    · subst h2; simp [h0, h1]
    · have h2' : ¬ (x ≤ 2) := by
        intro hle
        exact h2 (le_antisymm hle hx)
      simp [h0, h1, h2']
  · have hneg : x < 0 := lt_of_not_ge h0
    rw [abs_of_neg hneg] at hx
    have h1 : ¬ (-x ≤ 1) := by linarith
    by_cases h2 : -x = 2
    · simp [h0, h2]
    · have h2' : ¬ (-x ≤ 2) := by
        intro hle
        exact h2 (le_antisymm hle hx)
      simp [h0, h1, h2']

/-- 局部边界处 `fPos` 的多项式一致上界 `|fPos x| ≤ 2`。 -/
lemma abs_fPos_le_two {x : ℝ} (hx : 0 ≤ x) : |fPos x| ≤ 2 := by
  unfold fPos
  split_ifs with h1 h2
  · rw [abs_of_nonneg hx]; linarith
  · have hnonneg : 0 ≤ (2 - x) ^ 2 * (4 - 3 * (2 - x)) := by
      apply mul_nonneg (sq_nonneg _)
      linarith
    rw [abs_of_nonneg hnonneg]
    have hcube : (2 - x) ^ 2 * (4 - 3 * (2 - x)) ≤ 2 := by
      have : 2 - (2 - x) ^ 2 * (4 - 3 * (2 - x)) =
          (2 - x) ^ 2 * (3 * (2 - x) - 4) + 2 := by ring
      nlinarith [sq_nonneg (x - 1), sq_nonneg (2 - x)]
    exact hcube
  · simp

/-- 全域一致上界 `|f x| ≤ 2`。 -/
theorem abs_f_le_two (x : ℝ) : |f x| ≤ 2 := by
  unfold f
  by_cases h0 : 0 ≤ x
  · simp [h0, abs_fPos_le_two h0]
  · have hpos : 0 ≤ -x := by linarith
    simp [h0, abs_fPos_le_two hpos]

/-- 导数一致上界 `|fPosDeriv x| ≤ 2`（对 `x ≥ 0`）。 -/
lemma abs_fPosDeriv_le_two {x : ℝ} (hx : 0 ≤ x) : |fPosDeriv x| ≤ 2 := by
  unfold fPosDeriv
  split_ifs with h1 h2
  · norm_num
  · rw [abs_le]
    constructor
    · nlinarith [sq_nonneg (3 * x - 14 / 3)]
    · nlinarith [sq_nonneg (x - 1), sq_nonneg (2 - x)]
  · norm_num

/-- 全域导数一致上界 `|fDerivVal x| ≤ 2`。 -/
theorem abs_fDerivVal_le_two (x : ℝ) : |fDerivVal x| ≤ 2 := by
  unfold fDerivVal
  by_cases h0 : 0 ≤ x
  · simp [h0, abs_fPosDeriv_le_two h0]
  · have hpos : 0 ≤ -x := by linarith
    simp [h0, abs_fPosDeriv_le_two hpos]

/-- 非负半轴上 `fPosDeriv` 是 10-Lipschitz 的。 -/
lemma abs_fPosDeriv_sub_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |fPosDeriv x - fPosDeriv y| ≤ 10 * |x - y| := by
  -- 辅助函数：在 [1, 2] 上多项式 p'(t) = 9t^2 - 28t + 20 满足 |p'(a) - p'(b)| ≤ 10 |a - b|
  have hpoly : ∀ a b : ℝ, 1 ≤ a → a ≤ 2 → 1 ≤ b → b ≤ 2 →
      |(9 * a ^ 2 - 28 * a + 20) - (9 * b ^ 2 - 28 * b + 20)| ≤ 10 * |a - b| := by
    intro a b ha1 ha2 hb1 hb2
    have hfac : (9 * a ^ 2 - 28 * a + 20) - (9 * b ^ 2 - 28 * b + 20) =
        (9 * (a + b) - 28) * (a - b) := by ring
    rw [hfac, abs_mul]
    have hcoeff : |9 * (a + b) - 28| ≤ 10 := by
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
  -- 将 x, y 投影到 [1, 2]：因为 fPosDeriv t = p'(clamp_{[1,2]}(t)) 对一切 t ≥ 0 成立！
  have hclamp : ∀ t : ℝ, 0 ≤ t →
      fPosDeriv t = 9 * (max 1 (min 2 t)) ^ 2 - 28 * (max 1 (min 2 t)) + 20 := by
    intro t ht
    unfold fPosDeriv
    split_ifs with h1 h2
    · have hmin : min 2 t = t := min_eq_right (by linarith)
      rw [hmin, max_eq_left h1]; norm_num
    · have hmin : min 2 t = t := min_eq_right h2
      have hgt : 1 ≤ t := by linarith
      rw [hmin, max_eq_right hgt]
    · have hmin : min 2 t = 2 := min_eq_left (by linarith)
      rw [hmin, max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]; norm_num
  rw [hclamp x hx, hclamp y hy]
  set cx := max 1 (min 2 x)
  set cy := max 1 (min 2 y)
  have hcx1 : 1 ≤ cx := le_max_left _ _
  have hcx2 : cx ≤ 2 := max_le (by norm_num) (min_le_left _ _)
  have hcy1 : 1 ≤ cy := le_max_left _ _
  have hcy2 : cy ≤ 2 := max_le (by norm_num) (min_le_left _ _)
  have h1 := hpoly cx cy hcx1 hcx2 hcy1 hcy2
  have hdist : |cx - cy| ≤ |x - y| := by
    -- clamp 是 1-Lipschitz 的
    rw [abs_le]
    have hmin_lip : |min 2 x - min 2 y| ≤ |x - y| := by
      rw [abs_le]; constructor
      · by_cases hx2 : x ≤ 2 <;> by_cases hy2 : y ≤ 2 <;>
        simp [min_eq_left, min_eq_right, le_of_not_ge, hx2, hy2] <;>
        cases le_total x y <;> linarith [abs_sub_comm x y, le_abs_self (x - y), neg_le_abs (x - y)]
      · by_cases hx2 : x ≤ 2 <;> by_cases hy2 : y ≤ 2 <;>
        simp [min_eq_left, min_eq_right, le_of_not_ge, hx2, hy2] <;>
        cases le_total x y <;> linarith [le_abs_self (x - y), neg_le_abs (x - y)]
    have hmax_lip : |max 1 (min 2 x) - max 1 (min 2 y)| ≤ |min 2 x - min 2 y| := by
      set u := min 2 x
      set v := min 2 y
      rw [abs_le]; constructor
      · by_cases hu : 1 ≤ u <;> by_cases hv : 1 ≤ v <;>
        simp [max_eq_left, max_eq_right, le_of_not_ge, hu, hv] <;>
        linarith [le_abs_self (u - v), neg_le_abs (u - v)]
      · by_cases hu : 1 ≤ u <;> by_cases hv : 1 ≤ v <;>
        simp [max_eq_left, max_eq_right, le_of_not_ge, hu, hv] <;>
        linarith [le_abs_self (u - v), neg_le_abs (u - v)]
    have hcomb := le_trans hmax_lip hmin_lip
    exact abs_le.mp hcomb
  exact le_trans h1 (mul_le_mul_of_nonneg_left hdist (by norm_num))

/-- 全实轴上 `fDerivVal` 是 10-Lipschitz 的。 -/
theorem abs_fDerivVal_sub_le (x y : ℝ) :
    |fDerivVal x - fDerivVal y| ≤ 10 * |x - y| := by
  have heq : ∀ t : ℝ, fDerivVal t = fPosDeriv |t| := by
    intro t
    unfold fDerivVal
    by_cases ht : 0 ≤ t
    · simp [ht, abs_of_nonneg ht]
    · have hlt : t < 0 := lt_of_not_ge ht
      simp [ht, abs_of_neg hlt]
  rw [heq x, heq y]
  have h1 := abs_fPosDeriv_sub_le (abs_nonneg x) (abs_nonneg y)
  exact le_trans h1 (mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub x y) (by norm_num))

/-- 辅助：三次多项式在任意点处的导数。 -/
private lemma hasDerivAt_cubic (x : ℝ) :
    HasDerivAt (fun t : ℝ => (2 - t) ^ 2 * (4 - 3 * (2 - t)))
      (9 * x ^ 2 - 28 * x + 20) x := by
  have hpoly : (fun t : ℝ => (2 - t) ^ 2 * (4 - 3 * (2 - t))) =
      (fun t : ℝ => 3 * t ^ 3 - 14 * t ^ 2 + 20 * t - 8) := by
    ext t; ring
  rw [hpoly]
  have h1 : HasDerivAt (fun t : ℝ => 3 * t ^ 3) (3 * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul 3
  have h2 : HasDerivAt (fun t : ℝ => 14 * t ^ 2) (14 * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul 14
  have h3 : HasDerivAt (fun t : ℝ => 20 * t) (20 * 1) x := by
    simpa using (hasDerivAt_id x).const_mul 20
  have h4 : HasDerivAt (fun _ : ℝ => (8 : ℝ)) 0 x := hasDerivAt_const x 8
  have h := ((h1.sub h2).add h3).sub h4
  convert h using 1
  ring

/-- 左右闭射线导数相等则全局可微。 -/
private lemma hasDerivAt_of_Iic_Ici {φ : ℝ → ℝ} {d c : ℝ}
    (hL : HasDerivWithinAt φ d (Set.Iic c) c)
    (hR : HasDerivWithinAt φ d (Set.Ici c) c) :
    HasDerivAt φ d c := by
  have hu : Set.Iic c ∪ Set.Ici c = Set.univ := Set.Iic_union_Ici
  have hU : HasDerivWithinAt φ d Set.univ c := by
    rw [← hu]
    exact hL.union hR
  exact hasDerivWithinAt_univ.mp hU

private lemma hasDerivAt_f_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt f (fPosDeriv x) x := by
  by_cases hlt1 : x < 1
  · -- x ∈ [0, 1)，附近 f t = t
    have hEq : f =ᶠ[nhds x] (fun t : ℝ => t) := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds x := Ioo_mem_nhds (by linarith) hlt1
      filter_upwards [hmem] with t ht
      exact f_eq_self (abs_le.mpr ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    have hd : HasDerivAt f 1 x := (hasDerivAt_id x).congr_of_eventuallyEq hEq
    have hval : fPosDeriv x = 1 := by simp [fPosDeriv, le_of_lt hlt1]
    rwa [hval]
  · by_cases heq1 : x = 1
    · -- 关键拼接点 x = 1：左导数 = 右导数 = 1
      subst heq1
      rw [fPosDeriv_one]
      apply hasDerivAt_of_Iic_Ici
      · have hEq : f =ᶠ[nhdsWithin (1 : ℝ) (Set.Iic 1)] (fun t : ℝ => t) := by
          have hmem : Set.Ioo (0 : ℝ) 2 ∈ nhds (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
          filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht htle
          exact f_eq_self (abs_le.mpr ⟨by linarith [ht.1], htle⟩)
        exact (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hEq
          (f_eq_self (by norm_num))
      · have hEq : f =ᶠ[nhdsWithin (1 : ℝ) (Set.Ici 1)]
            (fun t : ℝ => (2 - t) ^ 2 * (4 - 3 * (2 - t))) := by
          have hmem : Set.Ioo (0 : ℝ) 2 ∈ nhds (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
          filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht htge
          unfold f fPos
          have h0 : 0 ≤ t := le_of_lt ht.1
          have h2 : t ≤ 2 := le_of_lt ht.2
          by_cases h1 : t ≤ 1
          · have hteq : t = 1 := le_antisymm h1 htge
            subst hteq; norm_num
          · simp [h0, h1, h2]
        have hc : HasDerivWithinAt (fun t : ℝ => (2 - t) ^ 2 * (4 - 3 * (2 - t))) (9 * (1 : ℝ) ^ 2 - 28 * 1 + 20) (Set.Ici 1) 1 := (hasDerivAt_cubic 1).hasDerivWithinAt
        have hval : (9 * (1 : ℝ) ^ 2 - 28 * 1 + 20) = 1 := by norm_num
        rw [hval] at hc
        exact hc.congr_of_eventuallyEq hEq (by unfold f fPos; norm_num)
    · have hgt1 : 1 < x := lt_of_le_of_ne (le_of_not_gt hlt1) (Ne.symm heq1)
      by_cases hlt2 : x < 2
      · -- x ∈ (1, 2)
        have hEq : f =ᶠ[nhds x] (fun t : ℝ => (2 - t) ^ 2 * (4 - 3 * (2 - t))) := by
          have hmem : Set.Ioo (1 : ℝ) 2 ∈ nhds x := Ioo_mem_nhds hgt1 hlt2
          filter_upwards [hmem] with t ht
          unfold f fPos
          have h0 : 0 ≤ t := by linarith [ht.1]
          have h1 : ¬ (t ≤ 1) := by linarith [ht.1]
          have h2 : t ≤ 2 := le_of_lt ht.2
          simp [h0, h1, h2]
        have hval : fPosDeriv x = 9 * x ^ 2 - 28 * x + 20 := by
          have h1 : ¬ (x ≤ 1) := by linarith
          simp [fPosDeriv, h1, le_of_lt hlt2]
        rw [hval]
        exact (hasDerivAt_cubic x).congr_of_eventuallyEq hEq
      · by_cases heq2 : x = 2
        · -- 关键拼接点 x = 2：左导数 = 右导数 = 0
          subst heq2
          rw [fPosDeriv_two]
          apply hasDerivAt_of_Iic_Ici
          · have hEq : f =ᶠ[nhdsWithin (2 : ℝ) (Set.Iic 2)]
                (fun t : ℝ => (2 - t) ^ 2 * (4 - 3 * (2 - t))) := by
              have hmem : Set.Ioo (1 : ℝ) 3 ∈ nhds (2 : ℝ) :=
                Ioo_mem_nhds (by norm_num) (by norm_num)
              filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht htle
              unfold f fPos
              have h0 : 0 ≤ t := by linarith [ht.1]
              have h1 : ¬ (t ≤ 1) := by linarith [ht.1]
              have h2 : t ≤ 2 := htle
              simp [h0, h1, h2]
            have hc : HasDerivWithinAt (fun t : ℝ => (2 - t) ^ 2 * (4 - 3 * (2 - t))) (9 * (2 : ℝ) ^ 2 - 28 * 2 + 20) (Set.Iic 2) 2 := (hasDerivAt_cubic 2).hasDerivWithinAt
            have hval : (9 * (2 : ℝ) ^ 2 - 28 * 2 + 20) = 0 := by norm_num
            rw [hval] at hc
            exact hc.congr_of_eventuallyEq hEq (by unfold f fPos; norm_num)
          · have hEq : f =ᶠ[nhdsWithin (2 : ℝ) (Set.Ici 2)] (fun _ : ℝ => (0 : ℝ)) := by
              filter_upwards [self_mem_nhdsWithin] with t htge
              have h2 : 2 ≤ t := htge
              exact f_eq_zero (by rw [abs_of_nonneg (by linarith)]; exact h2)
            exact (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq hEq
              (by unfold f fPos; norm_num)
        · -- x > 2
          have hgt2 : 2 < x := lt_of_le_of_ne (le_of_not_gt hlt2) (Ne.symm heq2)
          have hEq : f =ᶠ[nhds x] (fun _ : ℝ => (0 : ℝ)) := by
            have hmem : Set.Ioi (2 : ℝ) ∈ nhds x := Ioi_mem_nhds hgt2
            filter_upwards [hmem] with t ht
            exact f_eq_zero (by rw [abs_of_nonneg (by linarith [Set.mem_Ioi.mp ht])]; exact le_of_lt ht)
          have hval : fPosDeriv x = 0 := by
            have h1 : ¬ (x ≤ 1) := by linarith
            have h2 : ¬ (x ≤ 2) := by linarith
            simp [fPosDeriv, h1, h2]
          rw [hval]
          exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hEq

/-- `f` 在全实轴处处可微，导数为 `fDerivVal x`。 -/
theorem hasDerivAt_f (x : ℝ) : HasDerivAt f (fDerivVal x) x := by
  by_cases hx : 0 ≤ x
  · have hv : fDerivVal x = fPosDeriv x := by simp [fDerivVal, hx]
    rw [hv]
    exact hasDerivAt_f_of_nonneg hx
  · have hpos : 0 ≤ -x := by linarith
    have hd := (hasDerivAt_f_of_nonneg hpos).comp x (hasDerivAt_neg x)
    have hneg := hd.neg
    have hfun : (fun t : ℝ => -f (-t)) = f := by
      ext t; rw [f_neg, neg_neg]
    have hneg' : HasDerivAt f (-(fPosDeriv (-x) * -1)) x := by
      convert hneg using 1
      exact hfun.symm
    have hv : fDerivVal x = -(fPosDeriv (-x) * -1) := by
      simp [fDerivVal, hx]
    rw [hv]
    exact hneg'

/-- `f` 全域 2-Lipschitz。 -/
theorem f_lipschitz (x y : ℝ) : |f x - f y| ≤ 2 * |x - y| := by
  wlog hle : y ≤ x generalizing x y
  · have h := this y x (le_of_not_ge hle)
    rw [abs_sub_comm x y, abs_sub_comm (f x) (f y)]
    exact h
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f fDerivVal hlt
      (fun t _ => (hasDerivAt_f t).continuousAt.continuousWithinAt)
      (fun t _ => hasDerivAt_f t)
    have hsub : f x - f y = fDerivVal c * (x - y) := by
      have hne : x - y ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      field_simp [hne] at hc
      linarith
    rw [hsub, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_fDerivVal_le_two c) (abs_nonneg _)

/-- `f` 的精确四项二阶差分界（显式常数 10）。 -/
theorem f_second_diff_bound (x u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |f x - f (x + u) - f (x + v) + f (x + u + v)| ≤ 10 * min u 1 * min v 1 := by
  by_cases hu1 : u ≤ 1
  · by_cases hv1 : v ≤ 1
    · -- 情形 1：u ≤ 1 且 v ≤ 1，对 h(t) = f(t + v) - f(t) 在 [x, x + u] 上用中值定理
      rw [min_eq_left hu1, min_eq_left hv1]
      rcases eq_or_lt_of_le hu with rfl | hult
      · simp
      · let h : ℝ → ℝ := fun t => f (t + v) - f t
        let h' : ℝ → ℝ := fun t => fDerivVal (t + v) - fDerivVal t
        have hderiv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t => by
          have h1 : HasDerivAt (fun s => f (s + v)) (fDerivVal (t + v)) t := by
            simpa [Function.comp_def] using (hasDerivAt_f (t + v)).comp t ((hasDerivAt_id t).add_const v)
          exact h1.sub (hasDerivAt_f t)
        have hlt : x < x + u := by linarith
        obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope h h' hlt
          (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
          (fun t _ => hderiv t)
        have hne : (x + u) - x ≠ 0 := by linarith
        have hdiff : h (x + u) - h x = h' c * u := by
          have h1 : (x + u) - x = u := by ring
          rw [h1] at hc
          have hu0 : u ≠ 0 := ne_of_gt hult
          field_simp [hu0] at hc
          linarith
        have hrew : f x - f (x + u) - f (x + v) + f (x + u + v) = h (x + u) - h x := by
          simp [h]; ring
        rw [hrew, hdiff, abs_mul, abs_of_nonneg hu]
        have hlip : |h' c| ≤ 10 * v := by
          have h1 := abs_fDerivVal_sub_le (c + v) c
          have h2 : (c + v) - c = v := by ring
          rw [h2, abs_of_nonneg hv] at h1
          exact h1
        calc |h' c| * u ≤ (10 * v) * u := mul_le_mul_of_nonneg_right hlip hu
          _ = 10 * u * v := by ring
    · -- 情形 2：u ≤ 1 < v，用 2-Lipschitz
      have hvgt : 1 ≤ v := le_of_not_ge hv1
      rw [min_eq_left hu1, min_eq_right hvgt]
      have h1 := f_lipschitz x (x + u)
      have h2 := f_lipschitz (x + u + v) (x + v)
      have hsub1 : |x - (x + u)| = u := by
        have : x - (x + u) = -u := by ring
        rw [this, abs_neg, abs_of_nonneg hu]
      have hsub2 : |(x + u + v) - (x + v)| = u := by
        have : (x + u + v) - (x + v) = u := by ring
        rw [this, abs_of_nonneg hu]
      rw [hsub1] at h1
      rw [hsub2] at h2
      have htri : |f x - f (x + u) - f (x + v) + f (x + u + v)| ≤
          |f x - f (x + u)| + |f (x + u + v) - f (x + v)| := by
        have : f x - f (x + u) - f (x + v) + f (x + u + v) =
            (f x - f (x + u)) + (f (x + u + v) - f (x + v)) := by ring
        rw [this]
        exact abs_add_le _ _
      linarith
  · by_cases hv1 : v ≤ 1
    · -- 情形 3：v ≤ 1 < u，对称用 2-Lipschitz
      have hugt : 1 ≤ u := le_of_not_ge hu1
      rw [min_eq_right hugt, min_eq_left hv1]
      have h1 := f_lipschitz x (x + v)
      have h2 := f_lipschitz (x + u + v) (x + u)
      have hsub1 : |x - (x + v)| = v := by
        have : x - (x + v) = -v := by ring
        rw [this, abs_neg, abs_of_nonneg hv]
      have hsub2 : |(x + u + v) - (x + u)| = v := by
        have : (x + u + v) - (x + u) = v := by ring
        rw [this, abs_of_nonneg hv]
      rw [hsub1] at h1
      rw [hsub2] at h2
      have htri : |f x - f (x + u) - f (x + v) + f (x + u + v)| ≤
          |f x - f (x + v)| + |f (x + u + v) - f (x + u)| := by
        have : f x - f (x + u) - f (x + v) + f (x + u + v) =
            (f x - f (x + v)) + (f (x + u + v) - f (x + u)) := by ring
        rw [this]
        exact abs_add_le _ _
      linarith
    · -- 情形 4：u > 1 且 v > 1，用 |f| ≤ 2
      have hugt : 1 ≤ u := le_of_not_ge hu1
      have hvgt : 1 ≤ v := le_of_not_ge hv1
      rw [min_eq_right hugt, min_eq_right hvgt]
      have h1 := abs_f_le_two x
      have h2 := abs_f_le_two (x + u)
      have h3 := abs_f_le_two (x + v)
      have h4 := abs_f_le_two (x + u + v)
      have htri : |f x - f (x + u) - f (x + v) + f (x + u + v)| ≤
          |f x| + |f (x + u)| + |f (x + v)| + |f (x + u + v)| := by
        have hA := abs_add_le (f x - f (x + u) - f (x + v)) (f (x + u + v))
        have hB := abs_sub (f x - f (x + u)) (f (x + v))
        have hC := abs_sub (f x) (f (x + u))
        linarith
      linarith

/-- 缩放权函数 `g W` 为奇函数。 -/
theorem g_neg (W x : ℝ) : g W (-x) = -g W x := by
  unfold g
  rw [neg_div, f_neg, mul_neg]

/-- 当 `|x| ≤ W` 时 `g W x = x`（`W > 0`）。 -/
theorem g_eq_self {W x : ℝ} (hW : 0 < W) (hx : |x| ≤ W) : g W x = x := by
  unfold g
  have hdiv : |x / W| ≤ 1 := by
    rw [abs_div, abs_of_pos hW, div_le_one hW]
    exact hx
  rw [f_eq_self hdiv]
  field_simp [ne_of_gt hW]

/-- 当 `|x| ≥ 2 * W` 时 `g W x = 0`（`W > 0`）。 -/
theorem g_eq_zero {W x : ℝ} (hW : 0 < W) (hx : 2 * W ≤ |x|) : g W x = 0 := by
  unfold g
  have hdiv : 2 ≤ |x / W| := by
    rw [abs_div, abs_of_pos hW, le_div_iff₀ hW]
    exact hx
  rw [f_eq_zero hdiv, mul_zero]

/-- `g W` 一致上界 `|g W x| ≤ 2 * W`。 -/
theorem abs_g_le {W : ℝ} (hW : 0 < W) (x : ℝ) : |g W x| ≤ 2 * W := by
  unfold g
  rw [abs_mul, abs_of_pos hW]
  nlinarith [abs_f_le_two (x / W)]

/-- `g W` 全域 2-Lipschitz（一致于 `W > 0`，用于 `CP20-Q4 §8` 分部求和）。 -/
theorem g_lipschitz {W : ℝ} (hW : 0 < W) (x y : ℝ) : |g W x - g W y| ≤ 2 * |x - y| := by
  unfold g
  have hsub : W * f (x / W) - W * f (y / W) = W * (f (x / W) - f (y / W)) := by ring
  rw [hsub, abs_mul, abs_of_pos hW]
  have hlip := f_lipschitz (x / W) (y / W)
  have hdiv : |x / W - y / W| = |x - y| / W := by
    rw [← sub_div, abs_div, abs_of_pos hW]
  rw [hdiv] at hlip
  have hmul := mul_le_mul_of_nonneg_left hlip (le_of_lt hW)
  have hcancel : W * (2 * (|x - y| / W)) = 2 * |x - y| := by
    field_simp [ne_of_gt hW]
  linarith

/--
**核心定理（`CP20-Q4 §9` 四项二阶差分界）**：
对任意 `W > 0`、`x ∈ ℝ` 与 `a, b ≥ 0`，有
`|g W x - g W (x + a) - g W (x + b) + g W (x + a + b)| ≤ 10 * min a W * min b W / W`。
-/
theorem g_second_diff_bound {W : ℝ} (hW : 0 < W) (x a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |g W x - g W (x + a) - g W (x + b) + g W (x + a + b)| ≤
      10 * min a W * min b W / W := by
  unfold g
  have hfactor :
      W * f (x / W) - W * f ((x + a) / W) - W * f ((x + b) / W) + W * f ((x + a + b) / W) =
      W * (f (x / W) - f (x / W + a / W) - f (x / W + b / W) + f (x / W + a / W + b / W)) := by
    have h1 : (x + a) / W = x / W + a / W := add_div x a W
    have h2 : (x + b) / W = x / W + b / W := add_div x b W
    have h3 : (x + a + b) / W = x / W + a / W + b / W := by
      rw [add_div, add_div]
    rw [h1, h2, h3]; ring
  rw [hfactor, abs_mul, abs_of_pos hW]
  have hbound := f_second_diff_bound (x / W) (a / W) (b / W)
    (div_nonneg ha (le_of_lt hW)) (div_nonneg hb (le_of_lt hW))
  have hmin_a : min (a / W) 1 = min a W / W := by
    rw [← div_self (ne_of_gt hW), ← min_div_div_right (le_of_lt hW)]
  have hmin_b : min (b / W) 1 = min b W / W := by
    rw [← div_self (ne_of_gt hW), ← min_div_div_right (le_of_lt hW)]
  rw [hmin_a, hmin_b] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt hW)
  have hsimp : W * (10 * (min a W / W) * (min b W / W)) = 10 * min a W * min b W / W := by
    field_simp [ne_of_gt hW]
  linarith

/-- `a ≤ b` 时的推论：`≤ 10 * (min b W)^2 / W`（对应 `CP20-Q4.tex:318`）。 -/
theorem g_second_diff_sq_bound {W : ℝ} (hW : 0 < W) (x a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    |g W x - g W (x + a) - g W (x + b) + g W (x + a + b)| ≤
      10 * (min b W) ^ 2 / W := by
  have hb : 0 ≤ b := le_trans ha hab
  have h1 := g_second_diff_bound hW x a b ha hb
  have hmin : min a W ≤ min b W := min_le_min hab le_rfl
  have hmin_nn : 0 ≤ min b W := le_min hb (le_of_lt hW)
  have hsq : 10 * min a W * min b W / W ≤ 10 * (min b W) ^ 2 / W := by
    apply div_le_div_of_nonneg_right _ (le_of_lt hW)
    nlinarith
  exact le_trans h1 hsq

end BHQ4

#print axioms BHQ4.g_second_diff_bound
#print axioms BHQ4.g_second_diff_sq_bound
#print axioms BHQ4.g_lipschitz
