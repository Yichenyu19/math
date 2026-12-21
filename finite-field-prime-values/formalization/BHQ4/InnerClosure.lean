import BHQ4.OuterBound
import BHQ4.CombinedDegree
import BHQ4.Folding
import BHQ4.PrefixSplit
import BHQ4.TwoColorSieve
import BHQ4.PrimePolyCount
import BHQ4.SmoothWeight
import BHQ4.Reciprocal
import CP20.Monics

/-!
# CP20-Q4 §§1, 6–9 完整内区闭环与最终主渐近定理（式 (1)）

本模块以显式接口 `CorrelationHyp K`
（严格对齐 `CP20-Q4 §§2–4` 式 (5) 与式 (8)）为输入，完整形式化 `CP20-Q4 §§1, 6–9` 的全部环节：

0. **关联与一致分布接口（`fAh`, `CorrelationHyp`）**：
   精确对齐 `CP20-Q4` 式 (5) 与式 (8) 的归一化形式。
1. **Step A（精确期望折叠式 (2)，`expected_folding_eq2`）**：
   利用 `CombinedDegree.symmetric_folding_pointwise` 与 `Folding.card_polyBox_dvd_sq_add_X`
   严格证明 `2 * n * countIrredFsqAddX / q^n = 1 - ∑_{d=1}^n d * a_d`，并建立式 (3) 与式 (16)。
2. **Step B（光滑截断误差，`smooth_truncation_error`）**：
   结合 `OuterBound.outer_coeff_bound_eq15_explicit` 与 `SmoothWeight.g`，将外区截断至 `1 ≤ d ≤ 2W`，
   误差 `≤ 4 / n`。
3. **Step C（§6 前缀分离误差界式 (17)，`prefix_error_bound_eq17`）**：
   利用 `PrefixSplit` 的最小过线前缀双射、循环群秩分离与对角线有理分数计数 + `CorrelationHyp.corr_eq5`，
   证明所有过线前缀贡献之和为 `O_q(1 / n)`（实际 `O_q(n^{-18})`）。
4. **Step D（§7 双色上界筛单层界式 (20)，`two_color_sieve_bound_eq20`）**：
   利用 `TwoColorSieve`、`PrimePolyCount` 与 `CorrelationHyp.unif_eq8` 建立式 (19) 双色矩与式 (20) 单层界。
5. **Step E（§8 均匀项 `O_q(W/n)` 与非正延拓 `O_q(K_*^3/n)`，`uniform_and_nonpos_bound`）**：
   利用 `PrimePolyCount.rough_mobius_mean_bound`、`SmoothWeight.g_lipschitz` 分部求和与
   `PrimePolyCount.rough_sqfMonics_density_le` 界定均匀项与 `d ≤ 0` 边界项。
6. **Step F（§9 四项二阶差分收口与最终主渐近定理式 (1)，`q4_main_asymptotic_of_correlation`）**：
   利用 `Reciprocal.prefix_independent_equiv_eq18_nat`、`SmoothWeight.g_second_diff_sq_bound`、
   `TwoColorSieve.weighted_min_sq_eq_sum_odd` 完成全局记账与全范围 `n ≥ 2` 的式 (1) 证明。
-/

noncomputable section
open scoped Classical
open Polynomial Finset UniqueFactorizationMonoid

namespace BHQ4

/-! ### Section 0: Correlation Interface (`CP20-Q4` eqs. (5), (8)) and Basic Polynomial Helpers -/

section CorrelationInterface

/-- Character-weighted squarefree indicator `f_{A, h}(B)` from `CP20-Q4 §2`:
`1_{AB squarefree} * ψ(resInf (A * B) (h * sqrtMod (A * B)))`. -/
def fAh {K : Type} [Field K] [Fintype K] [CharP K 2] (A h B : K[X]) : ℝ :=
  if Squarefree (A * B) then (psi (resInf (A * B) (h * sqrtMod (A * B))) : ℝ) else 0

theorem abs_fAh_le_one {K : Type} [Field K] [Fintype K] [CharP K 2] (A h B : K[X]) :
    |fAh A h B| ≤ 1 := by
  unfold fAh
  split_ifs
  · rcases psi_eq_one_or_neg_one (resInf (A * B) (h * sqrtMod (A * B))) with h1 | h1 <;> simp [h1]
  · simp

/-- Explicit analytic interface isolating `CP20-Q4 §§2–4` eq. (5) (pairwise correlation bound)
and eq. (8) (single-factor uniform root distribution bound) over a fixed characteristic-2
finite field `K`. -/
structure CorrelationHyp (K : Type) [Field K] [Fintype K] [CharP K 2] : Prop where
  corr_eq5 :
    ∃ C₅ : ℝ, 0 < C₅ ∧ ∃ N₅ : ℕ, ∀ n d r : ℕ,
      N₅ ≤ n → 1 ≤ d → d ≤ n / 10 ^ 6 → r ≤ n / 1000 →
      ∀ A A' : K[X], A ∈ sqfMonics K r → A' ∈ sqfMonics K r →
      ∀ h h' : K[X], h ∈ lowDegPoly K d → h' ∈ lowDegPoly K d →
      h ≠ 0 → h' ≠ 0 → h * A' ≠ h' * A →
      |(1 / (Fintype.card K : ℝ) ^ (n + d - r)) *
        ∑ B ∈ CP20.Divisor.monics K (n + d - r), fAh A h B * fAh A' h' B| ≤
        C₅ * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100)
  unif_eq8 :
    ∃ C₈ : ℝ, 0 < C₈ ∧ ∃ N₈ : ℕ, ∀ n d : ℕ,
      N₈ ≤ n → 1 ≤ d → d ≤ n / 10 ^ 6 →
      ∀ γ : K, γ ≠ 0 →
      ∀ U : K[X], U.Monic → Squarefree U → U.natDegree ≤ n / 1000 →
      |(((sqfMultiples K U (n + d)).filter (fun L => sqrtMod L ∈ polyBox K γ n)).card : ℝ) /
          (Fintype.card K : ℝ) ^ n -
        ((sqfMultiples K U (n + d)).card : ℝ) / (Fintype.card K : ℝ) ^ (n + d)| ≤
        C₈ * (Fintype.card K : ℝ) ^ (-(U.natDegree : ℝ) + (d : ℝ) - (n : ℝ) / 100)

end CorrelationInterface

section BasicHelpers

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- `CP20.value F 1 = F ^ 2 + X`. -/
lemma value_one_eq_sq_add_X (F : K[X]) : CP20.value F 1 = F ^ 2 + X := by
  simp [CP20.value]

omit [Fintype K] in
/-- `F ^ 2 + X` is always squarefree in characteristic 2. -/
theorem sq_add_X_squarefree (F : K[X]) : Squarefree (F ^ 2 + X) := by
  rw [← value_one_eq_sq_add_X]
  exact CP20.value_squarefree F one_ne_zero

omit [CharP K 2] in
/-- For `F ∈ polyBox K γ n` (`γ ≠ 0`, `1 ≤ n`), `F ^ 2 + X` has degree `2 * n`,
leading coefficient `γ ^ 2`, and is nonzero. -/
theorem sq_add_X_props {γ : K} (hγ : γ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {F : K[X]} (hF : F ∈ polyBox K γ n) :
    (F ^ 2 + X).natDegree = 2 * n ∧
    (F ^ 2 + X).leadingCoeff = γ ^ 2 ∧
    F ^ 2 + X ≠ 0 := by
  obtain ⟨hFdeg, hFlc⟩ := (mem_polyBox hγ).mp hF
  have hF0 : F ≠ 0 := ne_zero_of_mem_polyBox hγ hF
  have hF2_0 : F ^ 2 ≠ 0 := pow_ne_zero 2 hF0
  have hF2_deg : (F ^ 2).natDegree = 2 * n := by
    rw [natDegree_pow, hFdeg]
  have hX_lt : (X : K[X]).degree < (F ^ 2).degree := by
    rw [degree_X, degree_eq_natDegree hF2_0, hF2_deg]
    exact_mod_cast (show 1 < 2 * n by omega)
  have hdeg : (F ^ 2 + X).natDegree = 2 * n := by
    rw [← value_one_eq_sq_add_X, CP20.value_degree F (by omega) one_ne_zero, hFdeg]
  have hlc : (F ^ 2 + X).leadingCoeff = γ ^ 2 := by
    rw [leadingCoeff_add_of_degree_lt' hX_lt, leadingCoeff_pow, hFlc]
  have hne : F ^ 2 + X ≠ 0 := by
    intro h0
    rw [h0, leadingCoeff_zero] at hlc
    exact pow_ne_zero 2 hγ hlc.symm
  exact ⟨hdeg, hlc, hne⟩

/-- The monic associate of `F ^ 2 + X` for `F ∈ polyBox K γ n`. -/
def monicY (γ : K) (F : K[X]) : K[X] :=
  C ((γ ^ 2)⁻¹) * (F ^ 2 + X)

theorem monicY_props {γ : K} (hγ : γ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {F : K[X]} (hF : F ∈ polyBox K γ n) :
    (monicY γ F).Monic ∧
    Squarefree (monicY γ F) ∧
    (monicY γ F).natDegree = 2 * n ∧
    Associated (monicY γ F) (F ^ 2 + X) := by
  obtain ⟨hdeg, hlc, hne⟩ := sq_add_X_props hγ hn hF
  have hinv : (γ ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hγ)
  have hunit : IsUnit (C ((γ ^ 2)⁻¹)) := isUnit_C.mpr hinv.isUnit
  have hassoc : Associated (monicY γ F) (F ^ 2 + X) :=
    associated_unit_mul_left (F ^ 2 + X) (C ((γ ^ 2)⁻¹)) hunit
  have hmon : (monicY γ F).Monic := by
    rw [Polynomial.Monic, monicY, leadingCoeff_mul, leadingCoeff_C, hlc,
      inv_mul_cancel₀ (pow_ne_zero 2 hγ)]
  have hsq : Squarefree (monicY γ F) := hassoc.squarefree_iff.mpr (sq_add_X_squarefree F)
  have hnat : (monicY γ F).natDegree = 2 * n := by
    rw [monicY, natDegree_C_mul hinv, hdeg]
  exact ⟨hmon, hsq, hnat, hassoc⟩

omit [CharP K 2] in
/-- For `1 ≤ d`, `lowDegPoly K d` is `insert 0 (nonzeroDegLT K d)`. -/
lemma lowDegPoly_eq_insert_zero_nonzeroDegLT {d : ℕ} (hd : 1 ≤ d) :
    lowDegPoly K d = insert 0 (nonzeroDegLT K d) := by
  ext h
  rw [Finset.mem_insert, mem_lowDegPoly_natDegree hd, mem_nonzeroDegLT]
  by_cases h0 : h = 0
  · subst h0; simp; omega
  · simp [h0]

omit [CharP K 2] in
lemma zero_notMem_nonzeroDegLT (d : ℕ) : (0 : K[X]) ∉ nonzeroDegLT K d := by
  rw [mem_nonzeroDegLT]
  simp

omit [CharP K 2] in
lemma nonzeroDegLT_subset_lowDegPoly {d : ℕ} (hd : 1 ≤ d) :
    nonzeroDegLT K d ⊆ lowDegPoly K d := by
  rw [lowDegPoly_eq_insert_zero_nonzeroDegLT hd]
  exact Finset.subset_insert _ _

omit [CharP K 2] in
lemma monicsFinset_eq_monics (r : ℕ) :
    monicsFinset K r = CP20.Divisor.monics K r := by
  ext P
  rw [mem_monicsFinset, CP20.Divisor.mem_monics]

omit [CharP K 2] in
/-- Sum of `mobius` over `sqfMonics K m` equals `CP20.Divisor.muSum K m`. -/
lemma sum_sqfMonics_mobius_eq_muSum (m : ℕ) :
    ∑ L ∈ sqfMonics K m, CP20.mobius L = CP20.Divisor.muSum K m := by
  unfold sqfMonics CP20.Divisor.muSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun L _ => ?_
  by_cases hsq : Squarefree L
  · simp [hsq]
  · simp [hsq, CP20.mobius_of_not_squarefree hsq]

end BasicHelpers

/-! ### Section 1 (Step A): Exact Expected Folding eq. (2), eq. (3), and eq. (16) -/

section StepA

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- Count of `F ∈ polyBox K γ n` such that `F ^ 2 + X` is irreducible (`CP20-Q4` eq. (1)). -/
def countIrredFsqAddX (K : Type) [Field K] [Fintype K] [CharP K 2] (γ : K) (n : ℕ) : ℕ :=
  ((polyBox K γ n).filter fun F => Irreducible (F ^ 2 + X)).card

/-- Pointwise symmetric folding applied directly to `Y = F ^ 2 + X` (`F ∈ polyBox K γ n`). -/
theorem symmetric_folding_pointwise_sq_add_X {γ : K} (hγ : γ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {F : K[X]} (hF : F ∈ polyBox K γ n) :
    (2 * (n : ℤ)) * (if Irreducible (F ^ 2 + X) then (1 : ℤ) else 0) =
      ∑ d ∈ Finset.Icc 1 n,
        (d : ℤ) * (CP20.Divisor.B (F ^ 2 + X) (n - d) -
          CP20.mobius (F ^ 2 + X) * CP20.Divisor.B (F ^ 2 + X) (n - d)) := by
  obtain ⟨hmon, hsq, hdeg, hassoc⟩ := monicY_props hγ hn hF
  have hfold := symmetric_folding_pointwise hmon hsq hdeg hn
  have hirr : Irreducible (monicY γ F) ↔ Irreducible (F ^ 2 + X) := hassoc.irreducible_iff
  have hmu : CP20.mobius (monicY γ F) = CP20.mobius (F ^ 2 + X) := CP20.mobius_associated hassoc
  have hB : ∀ j, CP20.Divisor.B (monicY γ F) j = CP20.Divisor.B (F ^ 2 + X) j := fun j => by
    unfold CP20.Divisor.B CP20.Divisor.divisors
    rw [hassoc.normalizedFactors_eq]
  simp only [hirr, hmu, hB] at hfold
  exact hfold

/-- Exact short-modulus expectation of `B (F ^ 2 + X) j` over `polyBox K γ n` (`j ≤ n`):
`∑_{F ∈ polyBox K γ n} B (F ^ 2 + X) j = q ^ (n - j) * muSum K j`. -/
theorem sum_polyBox_B_eq {γ : K} (hγ : γ ≠ 0) {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    ∑ F ∈ polyBox K γ n, CP20.Divisor.B (F ^ 2 + X) j =
      (Fintype.card K : ℤ) ^ (n - j) * CP20.Divisor.muSum K j := by
  calc
    ∑ F ∈ polyBox K γ n, CP20.Divisor.B (F ^ 2 + X) j
        = ∑ F ∈ polyBox K γ n, ∑ M ∈ CP20.Divisor.monics K j,
            if M ∣ (F ^ 2 + X) then CP20.mobius M else 0 := by
          refine Finset.sum_congr rfl fun F hF => ?_
          exact B_eq_sum_monics (sq_add_X_props hγ hn hF).2.2 j
    _ = ∑ M ∈ CP20.Divisor.monics K j, ∑ F ∈ polyBox K γ n,
          if M ∣ (F ^ 2 + X) then CP20.mobius M else 0 := Finset.sum_comm
    _ = ∑ M ∈ CP20.Divisor.monics K j,
          (Fintype.card K : ℤ) ^ (n - j) * CP20.mobius M := by
          refine Finset.sum_congr rfl fun M hM => ?_
          obtain ⟨hMmon, hMdeg⟩ := CP20.Divisor.mem_monics.mp hM
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          by_cases hsq : Squarefree M
          · rw [card_polyBox_dvd_sq_add_X hγ hMmon hsq (hMdeg ▸ hj), hMdeg, Nat.cast_pow]
          · rw [CP20.mobius_of_not_squarefree hsq, mul_zero, mul_zero]
    _ = (Fintype.card K : ℤ) ^ (n - j) * CP20.Divisor.muSum K j := by
          rw [← Finset.mul_sum, CP20.Divisor.muSum]

/-- **Step A (`CP20-Q4` eq. (2))**: Exact expected folding identity:
`2 * n * countIrredFsqAddX / q^n = 1 - ∑_{d=1}^n d * a_d`. -/
theorem expected_folding_eq2 {γ : K} (hγ : γ ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    2 * (n : ℝ) * (countIrredFsqAddX K γ n : ℝ) / (Fintype.card K : ℝ) ^ n =
      1 - ∑ d ∈ Finset.Icc 1 n, (d : ℝ) * outerCoeff K γ n d := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  set q : ℝ := (Fintype.card K : ℝ)
  have hqn_ne : q ^ n ≠ 0 := (pow_pos hq_pos n).ne'
  -- Sum the pointwise identity over `polyBox K γ n` in `ℤ`
  have hsum_int :
      (2 * (n : ℤ)) * (countIrredFsqAddX K γ n : ℤ) =
        (∑ d ∈ Finset.Icc 1 n, (d : ℤ) * ((Fintype.card K : ℤ) ^ d * CP20.Divisor.muSum K (n - d))) -
        (∑ d ∈ Finset.Icc 1 n, (d : ℤ) *
          ∑ F ∈ polyBox K γ n, CP20.mobius (F ^ 2 + X) * CP20.Divisor.B (F ^ 2 + X) (n - d)) := by
    have hlhs : (2 * (n : ℤ)) * (countIrredFsqAddX K γ n : ℤ) =
        ∑ F ∈ polyBox K γ n, (2 * (n : ℤ)) * (if Irreducible (F ^ 2 + X) then (1 : ℤ) else 0) := by
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        countIrredFsqAddX]
    rw [hlhs]
    have hpt :
        ∑ F ∈ polyBox K γ n, (2 * (n : ℤ)) * (if Irreducible (F ^ 2 + X) then (1 : ℤ) else 0) =
        ∑ F ∈ polyBox K γ n, ∑ d ∈ Finset.Icc 1 n,
          (d : ℤ) * (CP20.Divisor.B (F ^ 2 + X) (n - d) -
            CP20.mobius (F ^ 2 + X) * CP20.Divisor.B (F ^ 2 + X) (n - d)) :=
      Finset.sum_congr rfl fun F hF => symmetric_folding_pointwise_sq_add_X hγ hn hF
    rw [hpt, Finset.sum_comm]
    have hsplit :
        ∑ d ∈ Finset.Icc 1 n, ∑ F ∈ polyBox K γ n,
          (d : ℤ) * (CP20.Divisor.B (F ^ 2 + X) (n - d) -
            CP20.mobius (F ^ 2 + X) * CP20.Divisor.B (F ^ 2 + X) (n - d)) =
        (∑ d ∈ Finset.Icc 1 n, (d : ℤ) * ∑ F ∈ polyBox K γ n, CP20.Divisor.B (F ^ 2 + X) (n - d)) -
        (∑ d ∈ Finset.Icc 1 n, (d : ℤ) *
          ∑ F ∈ polyBox K γ n, CP20.mobius (F ^ 2 + X) * CP20.Divisor.B (F ^ 2 + X) (n - d)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [hsplit]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_le : d ≤ n := (Finset.mem_Icc.mp hd).2
    rw [sum_polyBox_B_eq hγ hn (Nat.sub_le n d), Nat.sub_sub_self hd_le]
  -- Evaluate the main term `∑_{d=1}^n d * q^d * muSum(n - d) = q^n`
  have hmain_int :
      ∑ d ∈ Finset.Icc 1 n, (d : ℤ) * ((Fintype.card K : ℤ) ^ d * CP20.Divisor.muSum K (n - d)) =
        (Fintype.card K : ℤ) ^ n := by
    by_cases hn1 : n = 1
    · subst hn1
      simp [CP20.Divisor.muSum_zero]
    · have hn2 : 2 ≤ n := by omega
      have hterm0 : ∀ d ∈ Finset.Icc 1 n, d ≠ n → d ≠ n - 1 →
          (d : ℤ) * ((Fintype.card K : ℤ) ^ d * CP20.Divisor.muSum K (n - d)) = 0 := by
        intro d hd hdn hdn1
        have hle : d ≤ n := (Finset.mem_Icc.mp hd).2
        have hge2 : 2 ≤ n - d := by omega
        rw [CP20.Divisor.complete_cancellation K hge2, mul_zero, mul_zero]
      have hn_mem : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn, le_rfl⟩
      have hn1_mem : n - 1 ∈ (Finset.Icc 1 n).erase n :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      rw [← Finset.add_sum_erase _ _ hn_mem, ← Finset.add_sum_erase _ _ hn1_mem]
      have hrest : ∑ d ∈ ((Finset.Icc 1 n).erase n).erase (n - 1),
          (d : ℤ) * ((Fintype.card K : ℤ) ^ d * CP20.Divisor.muSum K (n - d)) = 0 := by
        refine Finset.sum_eq_zero fun d hd => ?_
        have h1 := Finset.mem_erase.mp hd
        have h2 := Finset.mem_erase.mp h1.2
        exact hterm0 d h2.2 h2.1 h1.1
      rw [hrest, add_zero, Nat.sub_self, CP20.Divisor.muSum_zero, mul_one,
        show n - (n - 1) = 1 by omega, CP20.Divisor.muSum_one]
      have hpow : (Fintype.card K : ℤ) ^ (n - 1) * (Fintype.card K : ℤ) = (Fintype.card K : ℤ) ^ n := by
        rw [← pow_succ, show n - 1 + 1 = n by omega]
      have hsub_cast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      rw [hsub_cast]
      calc
        (n : ℤ) * (Fintype.card K : ℤ) ^ n +
            ((n : ℤ) - 1) * ((Fintype.card K : ℤ) ^ (n - 1) * -(Fintype.card K : ℤ))
            = (n : ℤ) * (Fintype.card K : ℤ) ^ n -
                ((n : ℤ) - 1) * ((Fintype.card K : ℤ) ^ (n - 1) * (Fintype.card K : ℤ)) := by ring
        _ = (n : ℤ) * (Fintype.card K : ℤ) ^ n - ((n : ℤ) - 1) * (Fintype.card K : ℤ) ^ n := by
              rw [hpow]
        _ = (Fintype.card K : ℤ) ^ n := by ring
  rw [hmain_int] at hsum_int
  have hsum_real :
      2 * (n : ℝ) * (countIrredFsqAddX K γ n : ℝ) =
        q ^ n - ∑ d ∈ Finset.Icc 1 n, (d : ℝ) *
          ∑ F ∈ polyBox K γ n,
            (CP20.mobius (F ^ 2 + X) * CP20.Divisor.B (F ^ 2 + X) (n - d) : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hsum_int
    push_cast at h
    exact h
  rw [hsum_real, sub_div, div_self hqn_ne, div_eq_mul_inv, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold outerCoeff finAvg
  rw [card_polyBox, Nat.cast_pow]
  change (d : ℝ) * _ * (q ^ n)⁻¹ = (d : ℝ) * (_ / q ^ n)
  rw [div_eq_mul_inv, mul_assoc]

/-- **Equation (3) (`outerCoeff_eq_sum_indicatorI`)**:
For `1 ≤ d ≤ n`, `a_d = q^(-n) * ∑_{L ∈ sqfMonics K (n + d)} μ(L) * I(L)`. -/
theorem outerCoeff_eq_sum_indicatorI {γ : K} (hγ : γ ≠ 0) {n d : ℕ}
    (hn : 1 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    outerCoeff K γ n d =
      (1 / (Fintype.card K : ℝ) ^ n) *
        ∑ L ∈ sqfMonics K (n + d), (CP20.mobius L : ℝ) * (indicatorI K γ n L : ℝ) := by
  unfold outerCoeff finAvg
  rw [card_polyBox, Nat.cast_pow, one_div_mul_eq_div]
  congr 1
  -- Pointwise: `μ(F^2 + X) * B (F^2 + X) (n - d) = B (F^2 + X) (n + d)` via `B_complement`.
  have hcomp_pt : ∀ F ∈ polyBox K γ n,
      (CP20.mobius (F ^ 2 + X) : ℤ) * CP20.Divisor.B (F ^ 2 + X) (n - d) =
        CP20.Divisor.B (F ^ 2 + X) (n + d) := by
    intro F hF
    obtain ⟨hmon, hsq, hdeg, hassoc⟩ := monicY_props hγ hn hF
    have hcomp := CP20.Divisor.B_complement hmon hsq (t := n - d) (by omega)
    rw [hdeg, show 2 * n - (n - d) = n + d by omega] at hcomp
    have hmu : CP20.mobius (monicY γ F) = CP20.mobius (F ^ 2 + X) := CP20.mobius_associated hassoc
    have hB : ∀ j, CP20.Divisor.B (monicY γ F) j = CP20.Divisor.B (F ^ 2 + X) j := fun j => by
      unfold CP20.Divisor.B CP20.Divisor.divisors
      rw [hassoc.normalizedFactors_eq]
    rw [hmu, hB, hB] at hcomp
    exact hcomp.symm
  have hsum_int :
      ∑ F ∈ polyBox K γ n,
        (CP20.mobius (F ^ 2 + X) * CP20.Divisor.B (F ^ 2 + X) (n - d) : ℤ) =
      ∑ L ∈ sqfMonics K (n + d), CP20.mobius L * indicatorI K γ n L := by
    calc
      ∑ F ∈ polyBox K γ n, CP20.mobius (F ^ 2 + X) * CP20.Divisor.B (F ^ 2 + X) (n - d)
          = ∑ F ∈ polyBox K γ n, CP20.Divisor.B (F ^ 2 + X) (n + d) :=
            Finset.sum_congr rfl hcomp_pt
      _ = ∑ F ∈ polyBox K γ n, ∑ L ∈ CP20.Divisor.monics K (n + d),
            if L ∣ (F ^ 2 + X) then CP20.mobius L else 0 :=
            Finset.sum_congr rfl fun F hF => B_eq_sum_monics (sq_add_X_props hγ hn hF).2.2 (n + d)
      _ = ∑ L ∈ CP20.Divisor.monics K (n + d), ∑ F ∈ polyBox K γ n,
            if L ∣ (F ^ 2 + X) then CP20.mobius L else 0 := Finset.sum_comm
      _ = ∑ L ∈ sqfMonics K (n + d), CP20.mobius L * indicatorI K γ n L := by
            unfold sqfMonics
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun L hL => ?_
            obtain ⟨hLmon, hLdeg⟩ := CP20.Divisor.mem_monics.mp hL
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            by_cases hsq : Squarefree L
            · rw [ite_eq_left hsq, card_polyBox_large_divisor_int hγ hd1 hLmon hsq hLdeg, mul_comm]
            · rw [ite_eq_right hsq, CP20.mobius_of_not_squarefree hsq, mul_zero]
  have hcast := congrArg (fun z : ℤ => (z : ℝ)) hsum_int
  push_cast at hcast
  exact hcast

/-- **Equation (16) (`outerCoeff_eq16`)**:
For `1 ≤ d ≤ n`,
`a_d = q^(-(n + d)) * ∑_{L ∈ sqfMonics K (n + d)} μ(L) * (q^d * I(L) - 1)`. -/
theorem outerCoeff_eq16 {γ : K} (hγ : γ ≠ 0) {n d : ℕ}
    (hn : 1 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    outerCoeff K γ n d =
      (1 / (Fintype.card K : ℝ) ^ (n + d)) *
        ∑ L ∈ sqfMonics K (n + d),
          (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1) := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  set q : ℝ := (Fintype.card K : ℝ)
  have hcancel : ∑ L ∈ sqfMonics K (n + d), (CP20.mobius L : ℝ) = 0 := by
    have h1 : (∑ L ∈ sqfMonics K (n + d), CP20.mobius L) = 0 := by
      rw [sum_sqfMonics_mobius_eq_muSum, CP20.Divisor.complete_cancellation K (by omega)]
    exact_mod_cast h1
  rw [outerCoeff_eq_sum_indicatorI hγ hn hd1 hdn]
  have hsplit :
      ∑ L ∈ sqfMonics K (n + d), (CP20.mobius L : ℝ) * (q ^ d * (indicatorI K γ n L : ℝ) - 1) =
        q ^ d * ∑ L ∈ sqfMonics K (n + d), (CP20.mobius L : ℝ) * (indicatorI K γ n L : ℝ) := by
    have h1 :
        ∑ L ∈ sqfMonics K (n + d), (CP20.mobius L : ℝ) * (q ^ d * (indicatorI K γ n L : ℝ) - 1) =
        (∑ L ∈ sqfMonics K (n + d), q ^ d * ((CP20.mobius L : ℝ) * (indicatorI K γ n L : ℝ))) -
        (∑ L ∈ sqfMonics K (n + d), (CP20.mobius L : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun L _ => by ring
    rw [h1, hcancel, sub_zero, ← Finset.mul_sum]
  change (1 / q ^ n) * _ = (1 / q ^ (n + d)) * _
  rw [hsplit, pow_add]
  have hqd_ne : q ^ d ≠ 0 := (pow_pos hq_pos d).ne'
  have hqn_ne : q ^ n ≠ 0 := (pow_pos hq_pos n).ne'
  field_simp [hqd_ne, hqn_ne]

end StepA

/-! ### Section 2: Inner-Range Parameters and Step B Smooth Truncation Error -/

section ParametersAndStepB

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- Window cutoff `W = L_0 = outerL0 n` (`CP20-Q4 §6`, line 197). -/
def innerW (n : ℕ) : ℕ := outerL0 n

/-- Prefix excess `K_* = ⌈50 * log_q n⌉` (`CP20-Q4 §6`, line 197). -/
def innerKstar (K : Type) [Field K] [Fintype K] (n : ℕ) : ℕ :=
  Nat.ceil (50 * Real.log (n : ℝ) / Real.log (Fintype.card K : ℝ))

/-- Small-prime threshold `Z = ⌊n / 10^7⌋` (`CP20-Q4 §6`, line 198). -/
def innerZ (n : ℕ) : ℕ := n / 10 ^ 7

/-- Upper-band sieve threshold `R_0' = ⌊Z / 20⌋` (`CP20-Q4 §7`, line 267). -/
def innerR0 (n : ℕ) : ℕ := innerZ n / 20

/-- Elementary bound `Real.log x ≤ x ^ (1/6)` for `x ≥ 1` (actually `log x ≤ 6 * x^(1/6)`). -/
lemma log_le_six_rpow_one_sixth {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 6 * x ^ ((1 : ℝ) / 6) := by
  have ht_pos : 0 < x ^ ((1 : ℝ) / 6) := Real.rpow_pos_of_pos hx _
  have h1 : Real.log (x ^ ((1 : ℝ) / 6)) ≤ x ^ ((1 : ℝ) / 6) - 1 :=
    Real.log_le_sub_one_of_pos ht_pos
  rw [Real.log_rpow hx] at h1
  linarith

/-- For `n ≥ 2^36`, `innerW n` satisfies `1 ≤ innerW n ≤ 50 * n^(2/3) * log n`. -/
theorem innerW_bounds {n : ℕ} (hn : 2 ^ 36 ≤ n) :
    1 ≤ innerW n ∧ (innerW n : ℝ) ≤ 50 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) := by
  obtain ⟨hk3, _, _, _, hlogn18⟩ := outerK_props hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := lt_of_lt_of_le (by norm_num) one_half_le_log_two
  set k := outerK n
  have h2k_ge8 : 8 ≤ 2 ^ k :=
    le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk3)
  have hm_pos : (0 : ℝ) < ((2 ^ k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ k - 1 := by omega
    exact_mod_cast this
  have hW_ge1 : 1 ≤ innerW n := by
    unfold innerW outerL0
    have hpos : (0 : ℝ) < 12 * (n : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ) := div_pos (by linarith) hm_pos
    exact Nat.ceil_pos.mpr hpos
  -- From `outerK n = ⌊log_2(n^(1/3)/log n)⌋`, we have `n^(1/3)/log n < 2^(k + 1) = 2 * 2^k`.
  have hlt_floor : Real.log ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) / Real.log 2 < (k : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hmul_log2 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) < ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
    have h1 := (div_lt_iff₀ hlog2_pos).mp hlt_floor
    push_cast
    exact h1
  rw [← Real.log_pow] at hmul_log2
  have hratio_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) := by positivity
  have h2k1_gt : (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) < (2 : ℝ) ^ (k + 1) :=
    (Real.log_lt_log_iff hratio_pos (by positivity)).mp hmul_log2
  -- Since `k ≥ 3`, `2^k - 1 ≥ (1/2) * 2^k = (1/4) * 2^(k+1) > (1/4) * n^(1/3) / log n`.
  have hm_ge : (1 : ℝ) / 4 * ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) < ((2 ^ k - 1 : ℕ) : ℝ) := by
    have h1 : 2 ^ (k + 1) ≤ 4 * (2 ^ k - 1) := by rw [pow_succ]; omega
    have h1r : (2 : ℝ) ^ (k + 1) ≤ 4 * ((2 ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hdiv_le : 12 * (n : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ) ≤
      48 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) := by
    rw [div_le_iff₀ hm_pos]
    have hprod : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    have h1 : 12 * (n : ℝ) =
        48 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) *
          ((1 : ℝ) / 4 * ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ))) := by
      have hne : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'
      calc
        12 * (n : ℝ) = 12 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by rw [hprod]
        _ = 48 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) *
              ((1 : ℝ) / 4 * ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ))) := by
              field_simp [hne]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hm_ge.le (by positivity)
  have hW_ceil : (innerW n : ℝ) ≤ 12 * (n : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ) + 1 := by
    unfold innerW outerL0
    have hnn : 0 ≤ 12 * (n : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ) := by positivity
    exact (Nat.ceil_lt_add_one hnn).le
  have h1_le : (1 : ℝ) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := le_trans (by decide : 1 ≤ 2 ^ 36) hn
      exact_mod_cast this
    have hr1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn1 (by norm_num)
    nlinarith
  exact ⟨hW_ge1, by linarith⟩

omit [CharP K 2] in
/-- Properties of `innerKstar K n` for `n ≥ 2`. -/
theorem innerKstar_props {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ innerKstar K n ∧
    (n : ℝ) ^ (50 : ℕ) ≤ (Fintype.card K : ℝ) ^ innerKstar K n ∧
    (innerKstar K n : ℝ) ≤ 100 * Real.log (n : ℝ) + 1 := by
  have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by linarith
  have hlogq_ge : (1 : ℝ) / 2 ≤ Real.log (Fintype.card K : ℝ) :=
    one_half_le_log_two.trans (Real.log_le_log (by norm_num) hq2)
  have hlogq_pos : 0 < Real.log (Fintype.card K : ℝ) := by linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hK1 : 1 ≤ innerKstar K n := by
    unfold innerKstar
    exact Nat.ceil_pos.mpr (div_pos (by linarith) hlogq_pos)
  have hpow : (n : ℝ) ^ (50 : ℕ) ≤ (Fintype.card K : ℝ) ^ innerKstar K n := by
    have hceil : 50 * Real.log (n : ℝ) / Real.log (Fintype.card K : ℝ) ≤ (innerKstar K n : ℝ) :=
      Nat.le_ceil _
    have hmul : ((50 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ (innerKstar K n : ℝ) * Real.log (Fintype.card K : ℝ) := by
      simpa using (div_le_iff₀ hlogq_pos).mp hceil
    rw [← Real.log_pow, ← Real.log_pow] at hmul
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hmul
  have hup : (innerKstar K n : ℝ) ≤ 100 * Real.log (n : ℝ) + 1 := by
    unfold innerKstar
    have hnn : 0 ≤ 50 * Real.log (n : ℝ) / Real.log (Fintype.card K : ℝ) := by positivity
    have h1 := (Nat.ceil_lt_add_one hnn).le
    have h2 : 50 * Real.log (n : ℝ) / Real.log (Fintype.card K : ℝ) ≤ 100 * Real.log (n : ℝ) := by
      rw [div_le_iff₀ hlogq_pos]
      nlinarith
    linarith
  exact ⟨hK1, hpow, hup⟩

/-- Unified asymptotic threshold for all inner-range parameter inequalities. -/
theorem innerParams_eventually (K : Type) [Field K] [Fintype K] [CharP K 2] :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      2 ^ 36 ≤ n ∧
      (40 : ℝ) ≤ Real.log (n : ℝ) ∧
      1 ≤ innerW n ∧
      (innerW n : ℝ) ≤ 50 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) ∧
      1 ≤ innerKstar K n ∧
      (n : ℝ) ^ (50 : ℕ) ≤ (Fintype.card K : ℝ) ^ innerKstar K n ∧
      (innerKstar K n : ℝ) ≤ 101 * Real.log (n : ℝ) ∧
      1 ≤ innerZ n ∧
      4 * innerW n + 2 * innerKstar K n < innerZ n ∧
      2 * innerW n + innerKstar K n + innerZ n ≤ n / 1000 ∧
      2 * innerW n + 3 * innerZ n ≤ n / 10 ^ 6 ∧
      3 * innerZ n ≤ n / 1000 ∧
      3 * innerW n < innerR0 n ∧
      2 * innerZ n ≤ n - innerKstar K n ∧
      2 * innerW n ≤ n ∧
      (n : ℝ) / (3 * 10 ^ 8 : ℝ) ≤ (innerR0 n : ℝ) + 1 ∧
      (n : ℝ) ^ (12 : ℕ) ≤ (Fintype.card K : ℝ) ^ ((n : ℝ) / 500) ∧
      innerKstar K n ≤ innerW n := by
  -- Choose `N₀ = 2 ^ 240`: at `n ≥ 2 ^ 240`, `n^(1/6) ≥ 2^40 > 10^12` dominates all constants.
  refine ⟨2 ^ 240, fun n hn => ?_⟩
  have hn36 : 2 ^ 36 ≤ n := le_trans (Nat.pow_le_pow_right (by decide) (by decide)) hn
  have hn2 : 2 ≤ n := le_trans (by decide : 2 ≤ 2 ^ 36) hn36
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := one_half_le_log_two
  have hlogn_ge120 : (120 : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.log ((2 : ℝ) ^ 240) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hn)
    rw [Real.log_pow] at h1
    norm_num at h1
    linarith
  have hlogn_ge40 : (40 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  obtain ⟨hW1, hWup⟩ := innerW_bounds hn36
  obtain ⟨hK1, hKpow, hKup⟩ := innerKstar_props (K := K) hn2
  have hKup' : (innerKstar K n : ℝ) ≤ 101 * Real.log (n : ℝ) := by linarith
  -- Key growth comparison: `t = n^(1/6) ≥ 2^40 > 10^12`, so `W ≤ 300 * t^5 ≤ n / 3 * 10^(-9)`.
  set t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hn_pos _
  have ht_ge : (2 : ℝ) ^ 40 ≤ t := by
    have hpow : ((2 : ℝ) ^ 40) ^ (6 : ℕ) ≤ (n : ℝ) := by
      have heq : ((2 : ℝ) ^ 40) ^ (6 : ℕ) = (2 : ℝ) ^ 240 := by norm_num
      rw [heq]; exact_mod_cast hn
    have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul (by positivity)] at hr
    norm_num at hr
    change (2 : ℝ) ^ 40 ≤ (n : ℝ) ^ ((1 : ℝ) / 6)
    norm_num
    exact hr
  have ht_ge_tril : (10 ^ 12 : ℝ) ≤ t := by norm_num at ht_ge ⊢; linarith
  have hlog_le_6t : Real.log (n : ℝ) ≤ 6 * t := log_le_six_rpow_one_sixth hn_pos
  have ht6_eq : t ^ 6 = (n : ℝ) := by
    dsimp only [t]
    rw [← Real.rpow_natCast _ 6, ← Real.rpow_mul hn_pos.le]
    norm_num
  have ht4_eq : t ^ 4 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp only [t]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hW_le_n : (innerW n : ℝ) * (10 ^ 9 : ℝ) ≤ (n : ℝ) := by
    have h1 : (innerW n : ℝ) ≤ 300 * t ^ 5 := by
      have hmul := mul_le_mul_of_nonneg_left hlog_le_6t (show 0 ≤ 50 * t ^ 4 by positivity)
      rw [ht4_eq] at hmul
      have h5 : 50 * (n : ℝ) ^ ((2 : ℝ) / 3) * (6 * t) = 300 * t ^ 5 := by
        rw [← ht4_eq]; ring
      linarith
    have h2 : 300 * t ^ 5 * (10 ^ 9 : ℝ) ≤ t ^ 6 := by
      have h3 : (300 * 10 ^ 9 : ℝ) ≤ t := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ t ^ 5 by positivity)
      linarith
    have h3 : (innerW n : ℝ) * (10 ^ 9 : ℝ) ≤ 300 * t ^ 5 * (10 ^ 9 : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith [ht6_eq]
  have hW_nat : innerW n * 10 ^ 9 ≤ n := by exact_mod_cast hW_le_n
  have hK_le_n : (innerKstar K n : ℝ) * (10 ^ 9 : ℝ) ≤ (n : ℝ) := by
    have h1 : (innerKstar K n : ℝ) ≤ 606 * t := by linarith
    have ht1 : (1 : ℝ) ≤ t ^ 5 := one_le_pow₀ (by linarith)
    have h2 : 606 * t * (10 ^ 9 : ℝ) ≤ t ^ 6 := by
      have h3 : 606 * (10 ^ 9 : ℝ) ≤ t := by linarith
      have h4 : t * (606 * (10 ^ 9 : ℝ)) ≤ t * t := mul_le_mul_of_nonneg_left h3 ht_pos.le
      have ht2_le_t6 : t ^ 2 ≤ t ^ 6 := pow_le_pow_right₀ (by linarith) (by decide)
      nlinarith
    have h3 : (innerKstar K n : ℝ) * (10 ^ 9 : ℝ) ≤ 606 * t * (10 ^ 9 : ℝ) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith [ht6_eq]
  have hK_nat : innerKstar K n * 10 ^ 9 ≤ n := by exact_mod_cast hK_le_n
  have hn_big : 10 ^ 12 ≤ n := by
    have h1 : (10 ^ 12 : ℝ) ≤ (n : ℝ) := by
      have : t ≤ t ^ 6 := le_self_pow₀ (by linarith) (by decide)
      linarith [ht6_eq]
    exact_mod_cast h1
  have hZ_def : innerZ n = n / 10 ^ 7 := rfl
  have hR0_def : innerR0 n = innerZ n / 20 := rfl
  have hR0_real : (n : ℝ) / (3 * 10 ^ 8 : ℝ) ≤ (innerR0 n : ℝ) + 1 := by
    have hnat : n ≤ 3 * 10 ^ 8 * (innerR0 n + 1) := by
      rw [hR0_def, hZ_def]
      omega
    have hreal : (n : ℝ) ≤ (3 * 10 ^ 8 : ℝ) * ((innerR0 n : ℝ) + 1) := by
      exact_mod_cast hnat
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hpow_exp : (n : ℝ) ^ (12 : ℕ) ≤ (Fintype.card K : ℝ) ^ ((n : ℝ) / 500) := by
    have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
    have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by linarith
    have hlogq : (1 : ℝ) / 2 ≤ Real.log (Fintype.card K : ℝ) :=
      one_half_le_log_two.trans (Real.log_le_log (by norm_num) hq2)
    rw [← Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hq_pos _),
      Real.log_pow, Real.log_rpow hq_pos]
    -- Need `12 * log n ≤ (n / 500) * log q`, and `12 * log n ≤ 72 * t`, while `n / 1000 = t^6 / 1000`.
    have h72 : 12 * Real.log (n : ℝ) ≤ 72 * t := by linarith
    have h1000 : 72 * t ≤ (n : ℝ) / 1000 := by
      have h1 : 72000 ≤ t ^ 5 := by
        have ht5 : t ≤ t ^ 5 := le_self_pow₀ (by linarith) (by decide)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 ht_pos.le
      nlinarith [ht6_eq]
    have hmul : (n : ℝ) / 500 * (1 / 2) ≤ (n : ℝ) / 500 * Real.log (Fintype.card K : ℝ) :=
      mul_le_mul_of_nonneg_left hlogq (by positivity)
    linarith
  have hK_le_W : innerKstar K n ≤ innerW n := by
    obtain ⟨hk3, h2k_le, _, _, _⟩ := outerK_props hn36
    have h2k_ge8 : 8 ≤ 2 ^ outerK n :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk3)
    have hm_pos : (0 : ℝ) < ((2 ^ outerK n - 1 : ℕ) : ℝ) := by
      have : 1 ≤ 2 ^ outerK n - 1 := by omega
      exact_mod_cast this
    have hm_le : ((2 ^ outerK n - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) := by
      have h1 : ((2 ^ outerK n - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ outerK n := by
        exact_mod_cast Nat.sub_le (2 ^ outerK n) 1
      exact h1.trans h2k_le
    have hW_ge : 12 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) ≤ (innerW n : ℝ) := by
      have hceil : 12 * (n : ℝ) / ((2 ^ outerK n - 1 : ℕ) : ℝ) ≤ (innerW n : ℝ) := Nat.le_ceil _
      have hdiv : 12 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) ≤
          12 * (n : ℝ) / ((2 ^ outerK n - 1 : ℕ) : ℝ) := by
        rw [le_div_iff₀ hm_pos]
        have hprod : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have h1 : 12 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) *
            ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) = 12 * (n : ℝ) := by
          have hne : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'
          calc
            12 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) *
                ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ))
                = 12 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by field_simp [hne]
            _ = 12 * (n : ℝ) := by rw [hprod]
        calc
          12 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) * ((2 ^ outerK n - 1 : ℕ) : ℝ)
              ≤ 12 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) *
                  ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hm_le (by positivity)
          _ = 12 * (n : ℝ) := h1
      linarith
    have hn23_ge : (100 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have : (100 : ℝ) ≤ t ^ 4 := by
        have ht1 : (1 : ℝ) ≤ t := by linarith
        have : t ≤ t ^ 4 := le_self_pow₀ ht1 (by decide)
        linarith
      linarith [ht4_eq]
    have hK_r : (innerKstar K n : ℝ) ≤ (innerW n : ℝ) := by nlinarith
    exact_mod_cast hK_r
  refine ⟨hn36, hlogn_ge40, hW1, hWup, hK1, hKpow, hKup', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hR0_real, hpow_exp, hK_le_W⟩
  · rw [hZ_def]; omega
  · rw [hZ_def]; omega
  · rw [hZ_def]; omega
  · rw [hZ_def]; omega
  · rw [hZ_def]; omega
  · rw [hR0_def, hZ_def]; omega
  · rw [hZ_def]; omega
  · omega

/-- **Step B (`smooth_truncation_error`)**:
Replacing `∑_{d=1}^n d * a_d` by `∑_{d=1}^{2W} g W d * a_d` incurs error at most `4 / n`
whenever `n ≥ 2^36`, `log n ≥ 40`, and `2 * innerW n ≤ n`. -/
theorem smooth_truncation_error {γ : K} (hγ : γ ≠ 0) {n : ℕ}
    (hn36 : 2 ^ 36 ≤ n) (hlog40 : (40 : ℝ) ≤ Real.log (n : ℝ))
    (hW1 : 1 ≤ innerW n) (h2W : 2 * innerW n ≤ n) :
    |(∑ d ∈ Finset.Icc 1 n, (d : ℝ) * outerCoeff K γ n d) -
      (∑ d ∈ Finset.Icc 1 (2 * innerW n), g (innerW n : ℝ) (d : ℝ) * outerCoeff K γ n d)| ≤
      4 / (n : ℝ) := by
  set W := innerW n
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Extend the second sum to `Icc 1 n` using `g W d = 0` for `2 * W < d`.
  have hpad :
      ∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) * outerCoeff K γ n d =
      ∑ d ∈ Finset.Icc 1 n, g (W : ℝ) (d : ℝ) * outerCoeff K γ n d := by
    refine Finset.sum_subset (fun d hd => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1,
      le_trans (Finset.mem_Icc.mp hd).2 h2W⟩) ?_
    intro d hd hnot
    have hgt : 2 * W < d := by
      have := Finset.mem_Icc.mp hd
      simp only [Finset.mem_Icc] at hnot
      omega
    have hge : 2 * (W : ℝ) ≤ |(d : ℝ)| := by
      rw [abs_of_nonneg (Nat.cast_nonneg d)]
      exact_mod_cast (show 2 * W ≤ d by omega)
    rw [g_eq_zero hW_pos hge, zero_mul]
  rw [hpad, ← Finset.sum_sub_distrib]
  have hterm : ∀ d ∈ Finset.Icc 1 n,
      |(d : ℝ) * outerCoeff K γ n d - g (W : ℝ) (d : ℝ) * outerCoeff K γ n d| ≤
        4 * (n : ℝ) * Real.exp (-((1 : ℝ) / 10) * (Real.log (n : ℝ)) ^ 2) := by
    intro d hd
    obtain ⟨hd1, hdn⟩ := Finset.mem_Icc.mp hd
    have hfac : (d : ℝ) * outerCoeff K γ n d - g (W : ℝ) (d : ℝ) * outerCoeff K γ n d =
        ((d : ℝ) - g (W : ℝ) (d : ℝ)) * outerCoeff K γ n d := by ring
    rw [hfac, abs_mul]
    by_cases hleW : d ≤ W
    · have hself : g (W : ℝ) (d : ℝ) = (d : ℝ) := by
        apply g_eq_self hW_pos
        rw [abs_of_nonneg (Nat.cast_nonneg d)]
        exact_mod_cast hleW
      rw [hself, sub_self, abs_zero, zero_mul]
      positivity
    · have hgeW : outerL0 n ≤ d := by
        change W ≤ d
        omega
      have ha := outer_coeff_bound_eq15_explicit (K := K) hγ hn36 hgeW hdn
      have hdiff : |(d : ℝ) - g (W : ℝ) (d : ℝ)| ≤ 4 * (n : ℝ) := by
        have h1 : |(d : ℝ) - g (W : ℝ) (d : ℝ)| ≤ |(d : ℝ)| + |g (W : ℝ) (d : ℝ)| := abs_sub _ _
        have h2 : |(d : ℝ)| ≤ (n : ℝ) := by
          rw [abs_of_nonneg (Nat.cast_nonneg d)]; exact_mod_cast hdn
        have h3 : |g (W : ℝ) (d : ℝ)| ≤ 2 * (W : ℝ) := abs_g_le hW_pos _
        have h4 : 2 * (W : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2W
        linarith
      exact mul_le_mul hdiff ha (abs_nonneg _) (by positivity)
  have hexp_le : Real.exp (-((1 : ℝ) / 10) * (Real.log (n : ℝ)) ^ 2) ≤ ((n : ℝ) ^ 3)⁻¹ := by
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have h1 : ((3 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ (1 : ℝ) / 10 * (Real.log (n : ℝ)) ^ 2 := by
      push_cast; nlinarith
    have h2 : Real.exp (-((1 : ℝ) / 10) * (Real.log (n : ℝ)) ^ 2) ≤
        Real.exp (-(((3 : ℕ) : ℝ) * Real.log (n : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)] at h2
    exact h2
  calc
    |∑ d ∈ Finset.Icc 1 n, ((d : ℝ) * outerCoeff K γ n d - g (W : ℝ) (d : ℝ) * outerCoeff K γ n d)|
        ≤ ∑ d ∈ Finset.Icc 1 n,
            |(d : ℝ) * outerCoeff K γ n d - g (W : ℝ) (d : ℝ) * outerCoeff K γ n d| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 n,
          4 * (n : ℝ) * Real.exp (-((1 : ℝ) / 10) * (Real.log (n : ℝ)) ^ 2) :=
          Finset.sum_le_sum hterm
    _ = (n : ℝ) * (4 * (n : ℝ) * Real.exp (-((1 : ℝ) / 10) * (Real.log (n : ℝ)) ^ 2)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have : n + 1 - 1 = n := by omega
          rw [this]
    _ ≤ (n : ℝ) * (4 * (n : ℝ) * ((n : ℝ) ^ 3)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hn_pos.le
    _ = 4 / (n : ℝ) := by
          field_simp [hn_pos.ne']

end ParametersAndStepB

/-! ### Section 3 (Step C): Prefix Splitting & Equation (17) Error Bound (`CP20-Q4 §6`) -/

section StepC

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- The set of monic irreducible factors of `L` of degree `≤ Z`. -/
def smallPrimes (Z : ℕ) (L : K[X]) : Finset K[X] :=
  (CP20.Divisor.primes L).filter (fun P => P.natDegree ≤ Z)

/-- The set of monic irreducible factors of `L` of degree `> Z`. -/
def largePrimes (Z : ℕ) (L : K[X]) : Finset K[X] :=
  (CP20.Divisor.primes L).filter (fun P => Z < P.natDegree)

/-- The `Z`-smooth part `U(L) = ∏_{P ∣ L, deg P ≤ Z} P`. -/
def smallPart (Z : ℕ) (L : K[X]) : K[X] :=
  CP20.Divisor.block (smallPrimes Z L)

/-- The `Z`-rough part `V(L) = ∏_{P ∣ L, deg P > Z} P`. -/
def largePart (Z : ℕ) (L : K[X]) : K[X] :=
  CP20.Divisor.block (largePrimes Z L)

omit [Fintype K] [CharP K 2] in
lemma smallPrimes_disjoint_largePrimes (Z : ℕ) (L : K[X]) :
    Disjoint (smallPrimes Z L) (largePrimes Z L) := by
  unfold smallPrimes largePrimes
  rw [Finset.disjoint_filter]
  intro P _ h1 h2; omega

omit [Fintype K] [CharP K 2] in
lemma smallPrimes_union_largePrimes (Z : ℕ) (L : K[X]) :
    smallPrimes Z L ∪ largePrimes Z L = CP20.Divisor.primes L := by
  ext P
  simp only [smallPrimes, largePrimes, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    by_cases hle : P.natDegree ≤ Z
    · exact Or.inl ⟨h, hle⟩
    · exact Or.inr ⟨h, by omega⟩

omit [Fintype K] [CharP K 2] in
theorem smallPart_mul_largePart {Z : ℕ} {L : K[X]} (hL : L.Monic) (hsq : Squarefree L) :
    smallPart Z L * largePart Z L = L := by
  unfold smallPart largePart CP20.Divisor.block
  rw [← Finset.prod_union (smallPrimes_disjoint_largePrimes Z L),
    smallPrimes_union_largePrimes]
  exact CP20.Divisor.squarefree_block hL hsq

omit [Fintype K] [CharP K 2] in
theorem smallPart_largePart_props {Z : ℕ} {L : K[X]} (hL : L.Monic) (hsq : Squarefree L) :
    (smallPart Z L).Monic ∧ Squarefree (smallPart Z L) ∧
    (largePart Z L).Monic ∧ Squarefree (largePart Z L) ∧
    (smallPart Z L).natDegree = CP20.Divisor.weight (smallPrimes Z L) ∧
    (largePart Z L).natDegree = CP20.Divisor.weight (largePrimes Z L) ∧
    (smallPart Z L).natDegree + (largePart Z L).natDegree = L.natDegree := by
  have hS := CP20.Divisor.block_props hL (Finset.filter_subset _ _ : smallPrimes Z L ⊆ CP20.Divisor.primes L)
  have hL' := CP20.Divisor.block_props hL (Finset.filter_subset _ _ : largePrimes Z L ⊆ CP20.Divisor.primes L)
  have hSsq : Squarefree (smallPart Z L) := hsq.squarefree_of_dvd hS.2.1
  have hLsq : Squarefree (largePart Z L) := hsq.squarefree_of_dvd hL'.2.1
  have hdeg : (smallPart Z L).natDegree + (largePart Z L).natDegree = L.natDegree := by
    have hmul : smallPart Z L * largePart Z L = L := smallPart_mul_largePart hL hsq
    have hS0 : smallPart Z L ≠ 0 := hS.1.ne_zero
    have hL0 : largePart Z L ≠ 0 := hL'.1.ne_zero
    rw [← natDegree_mul hS0 hL0, hmul]
  exact ⟨hS.1, hSsq, hL'.1, hLsq, hS.2.2.2.1, hL'.2.2.2.1, hdeg⟩

omit [CharP K 2] in
theorem smallPrimes_subset_irreduciblesUpTo {Z : ℕ} {L : K[X]} (hL : L.Monic) :
    smallPrimes Z L ⊆ irreduciblesUpTo K Z := by
  intro P hP
  obtain ⟨hPpr, hPdeg⟩ := Finset.mem_filter.mp hP
  obtain ⟨hPi, hPm, _⟩ := (CP20.Divisor.mem_primes hL.ne_zero).mp hPpr
  have hpos : 0 < P.natDegree := by
    by_contra h0
    have hz : P.natDegree = 0 := by omega
    exact hPi.not_isUnit (by rw [hPm.natDegree_eq_zero.mp hz]; exact isUnit_one)
  exact mem_irreduciblesUpTo.mpr ⟨hPm, hPi, by omega, hPdeg⟩

omit [Fintype K] [CharP K 2] in
lemma primes_mul_of_squarefree {A B : K[X]} (hA : A.Monic) (hB : B.Monic)
    (hsq : Squarefree (A * B)) :
    Disjoint (CP20.Divisor.primes A) (CP20.Divisor.primes B) ∧
    CP20.Divisor.primes (A * B) = CP20.Divisor.primes A ∪ CP20.Divisor.primes B := by
  have hnf := normalizedFactors_mul hA.ne_zero hB.ne_zero
  have hnodup : (normalizedFactors (A * B)).Nodup :=
    (squarefree_iff_nodup_normalizedFactors (mul_ne_zero hA.ne_zero hB.ne_zero)).mp hsq
  rw [hnf] at hnodup
  have hdisj : Disjoint (CP20.Divisor.primes A) (CP20.Divisor.primes B) := by
    rw [Finset.disjoint_left]
    intro P hPA hPB
    have h1 : P ∈ normalizedFactors A := Multiset.mem_toFinset.mp hPA
    have h2 : P ∈ normalizedFactors B := Multiset.mem_toFinset.mp hPB
    have hc := Multiset.nodup_iff_count_le_one.mp hnodup P
    rw [Multiset.count_add] at hc
    have hc1 : 1 ≤ (normalizedFactors A).count P := Multiset.count_pos.mpr h1
    have hc2 : 1 ≤ (normalizedFactors B).count P := Multiset.count_pos.mpr h2
    omega
  have hunion : CP20.Divisor.primes (A * B) = CP20.Divisor.primes A ∪ CP20.Divisor.primes B := by
    unfold CP20.Divisor.primes
    rw [hnf, Multiset.toFinset_add]
  exact ⟨hdisj, hunion⟩

omit [CharP K 2] in
/-- Elementary upper bound on `(irreduciblesUpTo K Z).card`: at most `2 * q ^ Z`. -/
lemma card_irreduciblesUpTo_le (Z : ℕ) :
    (irreduciblesUpTo K Z).card ≤ 2 * Fintype.card K ^ Z := by
  have h1 : (irreduciblesUpTo K Z).card ≤ ∑ h ∈ Finset.Icc 1 Z, primePolyCount K h := by
    unfold irreduciblesUpTo
    refine Finset.card_biUnion_le.trans ?_
    refine Finset.sum_le_sum fun h _ => le_rfl
  have h2 : ∑ h ∈ Finset.Icc 1 Z, primePolyCount K h ≤ ∑ h ∈ Finset.range (Z + 1), Fintype.card K ^ h := by
    calc
      ∑ h ∈ Finset.Icc 1 Z, primePolyCount K h
          ≤ ∑ h ∈ Finset.Icc 1 Z, Fintype.card K ^ h := by
            refine Finset.sum_le_sum fun h hh => ?_
            have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
            have hmul := mul_primePolyCount_le K h
            exact le_trans (Nat.le_mul_of_pos_left _ hh1) hmul
      _ ≤ ∑ h ∈ Finset.range (Z + 1), Fintype.card K ^ h :=
            Finset.sum_le_sum_of_subset (fun h hh => Finset.mem_range.mpr (by
              have := Finset.mem_Icc.mp hh; omega))
  have h3 : ∑ h ∈ Finset.range (Z + 1), Fintype.card K ^ h ≤ 2 * Fintype.card K ^ Z :=
    sum_pow_range_le_two_mul Fintype.one_lt_card Z
  omega

/-- Separated bilinear bound (`CP20-Q4` eq. (17) per separated sum):
given `α` on `sqfMonics K r`, `β` on `monics K (n + d - r)`, `c` on `nonzeroDegLT K d`
all bounded by `1` in norm, Cauchy–Schwarz + `diagonal_fraction_count_eq17` + `corr_eq5` give
`‖(1 / q^(n+d)) ∑_B β_B ∑_A α_A ∑_h c_h fAh A h B‖ ≤ √d * q^((d-r)/2) + √C₅ * q^(d - n/200)`. -/
theorem separated_bilinear_bound
    {C₅ : ℝ} (hC₅ : 0 < C₅) {n d r : ℕ}
    (hd1 : 1 ≤ d) (hdr : d ≤ r) (hrn : r ≤ n + d)
    (hcorr : ∀ A A' : K[X], A ∈ sqfMonics K r → A' ∈ sqfMonics K r →
      ∀ h h' : K[X], h ∈ lowDegPoly K d → h' ∈ lowDegPoly K d →
      h ≠ 0 → h' ≠ 0 → h * A' ≠ h' * A →
      |(1 / (Fintype.card K : ℝ) ^ (n + d - r)) *
        ∑ B ∈ CP20.Divisor.monics K (n + d - r), fAh A h B * fAh A' h' B| ≤
        C₅ * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100))
    (α β c : K[X] → ℂ)
    (hα : ∀ A ∈ sqfMonics K r, ‖α A‖ ≤ 1)
    (hβ : ∀ B ∈ CP20.Divisor.monics K (n + d - r), ‖β B‖ ≤ 1)
    (hc : ∀ h ∈ nonzeroDegLT K d, ‖c h‖ ≤ 1) :
    ‖(1 / ((Fintype.card K : ℂ) ^ (n + d))) *
      ∑ B ∈ CP20.Divisor.monics K (n + d - r), β B *
        ∑ A ∈ sqfMonics K r, α A *
          ∑ h ∈ nonzeroDegLT K d, c h * (fAh A h B : ℂ)‖ ≤
      Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (((d : ℝ) - (r : ℝ)) / 2) +
        Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 200) := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  set q : ℝ := (Fintype.card K : ℝ)
  set M_B := CP20.Divisor.monics K (n + d - r)
  set P_Ah := sqfMonics K r ×ˢ nonzeroDegLT K d
  let z : K[X] → ℂ := fun B =>
    ∑ A ∈ sqfMonics K r, α A * ∑ h ∈ nonzeroDegLT K d, c h * (fAh A h B : ℂ)
  have hz_eq : ∀ B, z B = ∑ p ∈ P_Ah, (α p.1 * c p.2) * (fAh p.1 p.2 B : ℂ) := by
    intro B
    dsimp only [z, P_Ah]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => by ring
  -- Step 1: Bound the norm of the sum by `(1 / q^(n+d)) * ∑ B, ‖z B‖`
  have hstep1 :
      ‖(1 / ((Fintype.card K : ℂ) ^ (n + d))) * ∑ B ∈ M_B, β B * z B‖ ≤
        (1 / q ^ (n + d)) * ∑ B ∈ M_B, ‖z B‖ := by
    rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ‖∑ B ∈ M_B, β B * z B‖ ≤ ∑ B ∈ M_B, ‖β B * z B‖ := norm_sum_le _ _
      _ ≤ ∑ B ∈ M_B, ‖z B‖ := by
            refine Finset.sum_le_sum fun B hB => ?_
            rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hβ B hB)
  -- Step 2: Real Cauchy-Schwarz on `∑ B ∈ M_B, 1 * ‖z B‖`
  have hcs : (∑ B ∈ M_B, ‖z B‖) ^ 2 ≤ q ^ (n + d - r) * ∑ B ∈ M_B, ‖z B‖ ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq M_B (fun _ => (1 : ℝ)) (fun B => ‖z B‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hcard : (M_B.card : ℝ) = q ^ (n + d - r) := by
      simp only [M_B, CP20.Divisor.card_monics, Nat.cast_pow, q]
    rwa [hcard] at h1
  -- Step 3: Expand `∑ B, ‖z B‖ ^ 2` into pairs `(p, p') ∈ P_Ah × P_Ah`
  have hL2_eq :
      ((∑ B ∈ M_B, ‖z B‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ P_Ah, ∑ p' ∈ P_Ah,
          (α p.1 * c p.2) * starRingEnd ℂ (α p'.1 * c p'.2) *
            ((∑ B ∈ M_B, fAh p.1 p.2 B * fAh p'.1 p'.2 B : ℝ) : ℂ) := by
    have hnorm_sq : ∀ B, ((‖z B‖ ^ 2 : ℝ) : ℂ) = z B * starRingEnd ℂ (z B) := by
      intro B
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum]
    simp_rw [hnorm_sq, hz_eq]
    have hexp : ∀ B,
        (∑ p ∈ P_Ah, (α p.1 * c p.2) * (fAh p.1 p.2 B : ℂ)) *
          starRingEnd ℂ (∑ p' ∈ P_Ah, (α p'.1 * c p'.2) * (fAh p'.1 p'.2 B : ℂ)) =
        ∑ p ∈ P_Ah, ∑ p' ∈ P_Ah,
          (α p.1 * c p.2) * starRingEnd ℂ (α p'.1 * c p'.2) *
            ((fAh p.1 p.2 B * fAh p'.1 p'.2 B : ℝ) : ℂ) := by
      intro B
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p' _ => ?_
      rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [← Finset.mul_sum, Complex.ofReal_sum]
  have hL2_bound :
      ∑ B ∈ M_B, ‖z B‖ ^ 2 ≤
        ∑ p ∈ P_Ah, ∑ p' ∈ P_Ah, |∑ B ∈ M_B, fAh p.1 p.2 B * fAh p'.1 p'.2 B| := by
    have hnn : 0 ≤ ∑ B ∈ M_B, ‖z B‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm_eq : ∑ B ∈ M_B, ‖z B‖ ^ 2 = ‖((∑ B ∈ M_B, ‖z B‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hnorm_eq, hL2_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p' hp' => ?_)
    obtain ⟨hA, hh⟩ := Finset.mem_product.mp hp
    obtain ⟨hA', hh'⟩ := Finset.mem_product.mp hp'
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hw1 : ‖α p.1 * c p.2‖ ≤ 1 := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hα _ hA) |>.trans (hc _ hh)
    have hw2 : ‖α p'.1 * c p'.2‖ ≤ 1 := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hα _ hA') |>.trans (hc _ hh')
    have hw : ‖α p.1 * c p.2‖ * ‖α p'.1 * c p'.2‖ ≤ 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) hw1).trans hw2
    exact mul_le_of_le_one_left (abs_nonneg _) hw
  -- Step 4: Split `(p, p') ∈ P_Ah × P_Ah` into diagonal (`h * A' = h' * A`) and off-diagonal
  let diagPred : (K[X] × K[X]) × (K[X] × K[X]) → Prop := fun pp => pp.1.2 * pp.2.1 = pp.2.2 * pp.1.1
  have hsplit :
      ∑ p ∈ P_Ah, ∑ p' ∈ P_Ah, |∑ B ∈ M_B, fAh p.1 p.2 B * fAh p'.1 p'.2 B| =
        (∑ pp ∈ (P_Ah ×ˢ P_Ah).filter diagPred, |∑ B ∈ M_B, fAh pp.1.1 pp.1.2 B * fAh pp.2.1 pp.2.2 B|) +
        (∑ pp ∈ (P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp),
          |∑ B ∈ M_B, fAh pp.1.1 pp.1.2 B * fAh pp.2.1 pp.2.2 B|) := by
    rw [← Finset.sum_product']
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- Diagonal bound via `diagonal_fraction_count_eq17`
  have hdiag_card : ((P_Ah ×ˢ P_Ah).filter diagPred).card ≤ d * Fintype.card K ^ (r + d) := by
    let φ : (K[X] × K[X]) × (K[X] × K[X]) → K[X] × K[X] × K[X] × K[X] :=
      fun pp => (pp.1.1, pp.1.2, pp.2.1, pp.2.2)
    have hinj : Function.Injective φ := by
      rintro ⟨⟨a1, h1⟩, ⟨a2, h2⟩⟩ ⟨⟨b1, k1⟩, ⟨b2, k2⟩⟩ heq
      simp only [φ, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩; rfl
    have hsub : ((P_Ah ×ˢ P_Ah).filter diagPred).image φ ⊆ diagQuads K d r := by
      intro x hx
      obtain ⟨⟨⟨A, h⟩, ⟨A', h'⟩⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hprod, hdp⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
      obtain ⟨hA, hh⟩ := Finset.mem_product.mp hp1
      obtain ⟨hA', hh'⟩ := Finset.mem_product.mp hp2
      obtain ⟨hAm, hAd, _⟩ := mem_sqfMonics.mp hA
      obtain ⟨hA'm, hA'd, _⟩ := mem_sqfMonics.mp hA'
      obtain ⟨hh0, hhd⟩ := mem_nonzeroDegLT.mp hh
      obtain ⟨hh'0, hh'd⟩ := mem_nonzeroDegLT.mp hh'
      exact mem_diagQuads.mpr ⟨⟨hAm, hAd⟩, ⟨hh0, hhd⟩, ⟨hA'm, hA'd⟩, ⟨hh'0, hh'd⟩, hdp⟩
    calc
      ((P_Ah ×ˢ P_Ah).filter diagPred).card
          = (((P_Ah ×ˢ P_Ah).filter diagPred).image φ).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (diagQuads K d r).card := Finset.card_le_card hsub
      _ ≤ d * Fintype.card K ^ (r + d) := diagonal_fraction_count_eq17 K hd1 hdr
  have hdiag_bound :
      ∑ pp ∈ (P_Ah ×ˢ P_Ah).filter diagPred, |∑ B ∈ M_B, fAh pp.1.1 pp.1.2 B * fAh pp.2.1 pp.2.2 B| ≤
        (d : ℝ) * q ^ (r + d) * q ^ (n + d - r) := by
    have hpt : ∀ pp : (K[X] × K[X]) × (K[X] × K[X]),
        |∑ B ∈ M_B, fAh pp.1.1 pp.1.2 B * fAh pp.2.1 pp.2.2 B| ≤ q ^ (n + d - r) := by
      intro pp
      calc
        |∑ B ∈ M_B, fAh pp.1.1 pp.1.2 B * fAh pp.2.1 pp.2.2 B|
            ≤ ∑ B ∈ M_B, |fAh pp.1.1 pp.1.2 B * fAh pp.2.1 pp.2.2 B| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _B ∈ M_B, (1 : ℝ) := by
              refine Finset.sum_le_sum fun B _ => ?_
              rw [abs_mul]
              exact (mul_le_of_le_one_left (abs_nonneg _) (abs_fAh_le_one _ _ _)).trans (abs_fAh_le_one _ _ _)
        _ = q ^ (n + d - r) := by
              simp [M_B, CP20.Divisor.card_monics, q]
    calc
      ∑ pp ∈ (P_Ah ×ˢ P_Ah).filter diagPred, |∑ B ∈ M_B, fAh pp.1.1 pp.1.2 B * fAh pp.2.1 pp.2.2 B|
          ≤ ∑ _pp ∈ (P_Ah ×ˢ P_Ah).filter diagPred, q ^ (n + d - r) :=
            Finset.sum_le_sum fun pp _ => hpt pp
      _ = (((P_Ah ×ˢ P_Ah).filter diagPred).card : ℝ) * q ^ (n + d - r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d * Fintype.card K ^ (r + d) : ℕ) : ℝ) * q ^ (n + d - r) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hdiag_card) (by positivity)
      _ = (d : ℝ) * q ^ (r + d) * q ^ (n + d - r) := by push_cast; rfl
  -- Off-diagonal bound via `hcorr`
  have hPAh_card : (P_Ah.card : ℝ) ≤ q ^ (r + d) := by
    have h1 : (sqfMonics K r).card ≤ Fintype.card K ^ r := by
      calc
        (sqfMonics K r).card ≤ (CP20.Divisor.monics K r).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = Fintype.card K ^ r := CP20.Divisor.card_monics K r
    have h2 : (nonzeroDegLT K d).card ≤ Fintype.card K ^ d := by
      rw [card_nonzeroDegLT]; exact Nat.sub_le _ _
    have h3 : P_Ah.card ≤ Fintype.card K ^ (r + d) := by
      simp only [P_Ah, Finset.card_product]
      rw [pow_add]
      exact Nat.mul_le_mul h1 h2
    change (P_Ah.card : ℝ) ≤ (Fintype.card K : ℝ) ^ (r + d)
    exact_mod_cast h3
  have hoff_bound :
      ∑ pp ∈ (P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp),
        |∑ B ∈ M_B, fAh pp.1.1 pp.1.2 B * fAh pp.2.1 pp.2.2 B| ≤
      C₅ * q ^ (2 * r + 2 * d) * q ^ (n + d - r) * q ^ (-(n : ℝ) / 100) := by
    have hpt : ∀ pp ∈ (P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp),
        |∑ B ∈ M_B, fAh pp.1.1 pp.1.2 B * fAh pp.2.1 pp.2.2 B| ≤
          C₅ * q ^ (n + d - r) * q ^ (-(n : ℝ) / 100) := by
      intro pp hpp
      obtain ⟨hprod, hnd⟩ := Finset.mem_filter.mp hpp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
      obtain ⟨hA, hh⟩ := Finset.mem_product.mp hp1
      obtain ⟨hA', hh'⟩ := Finset.mem_product.mp hp2
      have hcor := hcorr pp.1.1 pp.2.1 hA hA' pp.1.2 pp.2.2
        (nonzeroDegLT_subset_lowDegPoly hd1 hh) (nonzeroDegLT_subset_lowDegPoly hd1 hh')
        (mem_nonzeroDegLT.mp hh).1 (mem_nonzeroDegLT.mp hh').1 hnd
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / q ^ (n + d - r))] at hcor
      have hmul := mul_le_mul_of_nonneg_left hcor (show 0 ≤ q ^ (n + d - r) by positivity)
      have hcancel : q ^ (n + d - r) * (1 / q ^ (n + d - r) * |∑ B ∈ M_B, fAh pp.1.1 pp.1.2 B * fAh pp.2.1 pp.2.2 B|) =
          |∑ B ∈ M_B, fAh pp.1.1 pp.1.2 B * fAh pp.2.1 pp.2.2 B| := by
        field_simp [(pow_pos hq_pos _).ne']
      linarith
    have hcard_off : (((P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp)).card : ℝ) ≤ q ^ (2 * r + 2 * d) := by
      have hsub : ((P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp)).card ≤ (P_Ah ×ˢ P_Ah).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h1 : (((P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp)).card : ℝ) ≤ (P_Ah.card : ℝ) ^ 2 := by
        have h2 : (((P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp)).card : ℝ) ≤ ((P_Ah ×ˢ P_Ah).card : ℝ) := by
          exact_mod_cast hsub
        rw [Finset.card_product, Nat.cast_mul, ← sq] at h2
        exact h2
      have hsq : (P_Ah.card : ℝ) ^ 2 ≤ (q ^ (r + d)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hPAh_card 2
      have hpow : (q ^ (r + d)) ^ 2 = q ^ (2 * r + 2 * d) := by
        rw [← pow_mul]; congr 1; omega
      linarith
    calc
      ∑ pp ∈ (P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp),
          |∑ B ∈ M_B, fAh pp.1.1 pp.1.2 B * fAh pp.2.1 pp.2.2 B|
          ≤ ∑ _pp ∈ (P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp),
              C₅ * q ^ (n + d - r) * q ^ (-(n : ℝ) / 100) := Finset.sum_le_sum hpt
      _ = (((P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp)).card : ℝ) *
            (C₅ * q ^ (n + d - r) * q ^ (-(n : ℝ) / 100)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q ^ (2 * r + 2 * d) * (C₅ * q ^ (n + d - r) * q ^ (-(n : ℝ) / 100)) :=
            mul_le_mul_of_nonneg_right hcard_off (by positivity)
      _ = C₅ * q ^ (2 * r + 2 * d) * q ^ (n + d - r) * q ^ (-(n : ℝ) / 100) := by ring
  -- Step 5: Combine and take square root
  set LHS : ℝ := (1 / q ^ (n + d)) * ∑ B ∈ M_B, ‖z B‖
  set T1 : ℝ := (d : ℝ) * q ^ ((d : ℝ) - (r : ℝ))
  set T2 : ℝ := C₅ * q ^ (2 * (d : ℝ) - (n : ℝ) / 100)
  have hLHS_sq : LHS ^ 2 ≤ T1 + T2 := by
    have hL2_tot : ∑ B ∈ M_B, ‖z B‖ ^ 2 ≤
        (d : ℝ) * q ^ (r + d) * q ^ (n + d - r) +
        C₅ * q ^ (2 * r + 2 * d) * q ^ (n + d - r) * q ^ (-(n : ℝ) / 100) := by
      linarith [hL2_bound, hsplit, hdiag_bound, hoff_bound]
    have hmul_cs : (∑ B ∈ M_B, ‖z B‖) ^ 2 ≤
        q ^ (n + d - r) * ((d : ℝ) * q ^ (r + d) * q ^ (n + d - r) +
          C₅ * q ^ (2 * r + 2 * d) * q ^ (n + d - r) * q ^ (-(n : ℝ) / 100)) :=
      hcs.trans (mul_le_mul_of_nonneg_left hL2_tot (by positivity))
    have hLHS_eq : LHS ^ 2 = (1 / q ^ (2 * (n + d))) * (∑ B ∈ M_B, ‖z B‖) ^ 2 := by
      dsimp only [LHS]
      rw [mul_pow, one_div, inv_pow, ← pow_mul, mul_comm (n + d) 2, one_div]
    rw [hLHS_eq]
    have hdiv_le := mul_le_mul_of_nonneg_left hmul_cs (show 0 ≤ 1 / q ^ (2 * (n + d)) by positivity)
    -- Simplify the two RHS terms using `Real.rpow`
    have hterm1 :
        (1 / q ^ (2 * (n + d))) * (q ^ (n + d - r) * ((d : ℝ) * q ^ (r + d) * q ^ (n + d - r))) = T1 := by
      dsimp only [T1]
      rw [← Real.rpow_natCast q (2 * (n + d)), ← Real.rpow_natCast q (n + d - r),
        ← Real.rpow_natCast q (r + d), one_div, ← Real.rpow_neg hq_pos.le]
      have : q ^ (-((2 * (n + d) : ℕ) : ℝ)) *
          (q ^ ((n + d - r : ℕ) : ℝ) * ((d : ℝ) * q ^ ((r + d : ℕ) : ℝ) * q ^ ((n + d - r : ℕ) : ℝ))) =
          (d : ℝ) * (q ^ (-((2 * (n + d) : ℕ) : ℝ)) * q ^ ((n + d - r : ℕ) : ℝ) *
            q ^ ((r + d : ℕ) : ℝ) * q ^ ((n + d - r : ℕ) : ℝ)) := by ring
      rw [this, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
      congr 2
      rw [Nat.cast_sub hrn]; push_cast; ring
    have hterm2 :
        (1 / q ^ (2 * (n + d))) *
          (q ^ (n + d - r) * (C₅ * q ^ (2 * r + 2 * d) * q ^ (n + d - r) * q ^ (-(n : ℝ) / 100))) = T2 := by
      dsimp only [T2]
      rw [← Real.rpow_natCast q (2 * (n + d)), ← Real.rpow_natCast q (n + d - r),
        ← Real.rpow_natCast q (2 * r + 2 * d), one_div, ← Real.rpow_neg hq_pos.le]
      have : q ^ (-((2 * (n + d) : ℕ) : ℝ)) *
          (q ^ ((n + d - r : ℕ) : ℝ) * (C₅ * q ^ ((2 * r + 2 * d : ℕ) : ℝ) *
            q ^ ((n + d - r : ℕ) : ℝ) * q ^ (-(n : ℝ) / 100))) =
          C₅ * (q ^ (-((2 * (n + d) : ℕ) : ℝ)) * q ^ ((n + d - r : ℕ) : ℝ) *
            q ^ ((2 * r + 2 * d : ℕ) : ℝ) * q ^ ((n + d - r : ℕ) : ℝ) * q ^ (-(n : ℝ) / 100)) := by ring
      rw [this, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos,
        ← Real.rpow_add hq_pos]
      congr 2
      rw [Nat.cast_sub hrn]; push_cast; ring
    calc
      (1 / q ^ (2 * (n + d))) * (∑ B ∈ M_B, ‖z B‖) ^ 2
          ≤ (1 / q ^ (2 * (n + d))) *
              (q ^ (n + d - r) * ((d : ℝ) * q ^ (r + d) * q ^ (n + d - r) +
                C₅ * q ^ (2 * r + 2 * d) * q ^ (n + d - r) * q ^ (-(n : ℝ) / 100))) := hdiv_le
      _ = (1 / q ^ (2 * (n + d))) * (q ^ (n + d - r) * ((d : ℝ) * q ^ (r + d) * q ^ (n + d - r))) +
          (1 / q ^ (2 * (n + d))) *
            (q ^ (n + d - r) * (C₅ * q ^ (2 * r + 2 * d) * q ^ (n + d - r) * q ^ (-(n : ℝ) / 100))) := by ring
      _ = T1 + T2 := by rw [hterm1, hterm2]
  have hLHS_nn : 0 ≤ LHS := by dsimp only [LHS]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hsqrt_T1 : Real.sqrt T1 = Real.sqrt (d : ℝ) * q ^ (((d : ℝ) - (r : ℝ)) / 2) := by
    dsimp only [T1]
    rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_eq_rpow (q ^ _), ← Real.rpow_mul hq_pos.le]
    congr 2; ring
  have hsqrt_T2 : Real.sqrt T2 = Real.sqrt C₅ * q ^ ((d : ℝ) - (n : ℝ) / 200) := by
    dsimp only [T2]
    rw [Real.sqrt_mul hC₅.le, Real.sqrt_eq_rpow (q ^ _), ← Real.rpow_mul hq_pos.le]
    congr 2; ring
  have hsqrt_le : LHS ≤ Real.sqrt T1 + Real.sqrt T2 := by
    have h1 : LHS ≤ Real.sqrt (T1 + T2) := by
      rw [← Real.sqrt_sq hLHS_nn]
      exact Real.sqrt_le_sqrt hLHS_sq
    have h2 : Real.sqrt (T1 + T2) ≤ Real.sqrt T1 + Real.sqrt T2 := by
      rw [Real.sqrt_le_left (by positivity)]
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hcross : 0 ≤ 2 * Real.sqrt T1 * Real.sqrt T2 := by positivity
      linarith
    exact h1.trans h2
  rw [hsqrt_T1, hsqrt_T2] at hsqrt_le
  exact hstep1.trans hsqrt_le

/-- The prefix subset of `sqfMonics K (n + d)`: those `L` whose `Z`-smooth part has degree `≥ d + K_*`. -/
def prefixSqf (K : Type) [Field K] [Fintype K] (Z Kstar n d : ℕ) : Finset K[X] :=
  (sqfMonics K (n + d)).filter (fun L => d + Kstar ≤ (smallPart Z L).natDegree)

/-- The remainder subset of `sqfMonics K (n + d)`: those `L` whose `Z`-smooth part has degree `< d + K_*`. -/
def remSqf (K : Type) [Field K] [Fintype K] (Z Kstar n d : ℕ) : Finset K[X] :=
  (sqfMonics K (n + d)).filter (fun L => (smallPart Z L).natDegree < d + Kstar)

/-- Small-prime index set in `Fin Np` associated to a bijection `e : ↥(irreduciblesUpTo K Z) ≃ Fin Np`. -/
private def smallIdxOf {Z Np : ℕ} (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np) (L : K[X]) :
    Finset (Fin Np) :=
  ((irreduciblesUpTo K Z).attach.filter (fun P => P.1 ∈ smallPrimes Z L)).image e

/-- Product of the small primes indexed by `I : Finset (Fin Np)`. -/
private def blockIdxOf {Z Np : ℕ} (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np) (I : Finset (Fin Np)) :
    K[X] :=
  ∏ i ∈ I, (e.symm i).1

omit [CharP K 2] in
private lemma blockIdxOf_props {Z Np : ℕ} (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np)
    (I : Finset (Fin Np)) :
    (blockIdxOf e I).Monic ∧ Squarefree (blockIdxOf e I) ∧
    (blockIdxOf e I).natDegree = ∑ i ∈ I, (e.symm i).1.natDegree ∧
    CP20.Divisor.primes (blockIdxOf e I) = I.image (fun i => (e.symm i).1) ∧
    smallIdxOf e (blockIdxOf e I) = I := by
  let S : Finset K[X] := I.image (fun i => (e.symm i).1)
  have hinj : Function.Injective (fun i : Fin Np => (e.symm i).1) :=
    fun i₁ i₂ h => e.symm.injective (Subtype.ext h)
  have hS_sub : ∀ P ∈ S, P.Monic ∧ Irreducible P := by
    intro P hP
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
    have hm := mem_irreduciblesUpTo.mp (e.symm i).2
    exact ⟨hm.1, hm.2.1⟩
  have hblk_eq : blockIdxOf e I = CP20.Divisor.block S := by
    unfold blockIdxOf S CP20.Divisor.block
    rw [Finset.prod_image (fun a _ b _ h => hinj h)]
  have hmon : (blockIdxOf e I).Monic := by
    rw [hblk_eq]
    exact monic_prod_of_monic S id (fun P hP => (hS_sub P hP).1)
  have hnf : normalizedFactors (blockIdxOf e I) = S.val := by
    rw [hblk_eq]
    have hb : CP20.Divisor.block S = S.val.prod := by rw [CP20.Divisor.block, Finset.prod_val]; rfl
    rw [hb, normalizedFactors_prod_eq S.val (fun P hP => (hS_sub P hP).2)]
    exact (Multiset.map_congr rfl (g := id) (fun P hP => (hS_sub P hP).1.normalize_eq_self)).trans
      (Multiset.map_id _)
  have hsq : Squarefree (blockIdxOf e I) :=
    (squarefree_iff_nodup_normalizedFactors hmon.ne_zero).mpr (hnf.symm ▸ S.nodup)
  have hpr : CP20.Divisor.primes (blockIdxOf e I) = S := by
    unfold CP20.Divisor.primes; rw [hnf]; ext P; simp
  have hdeg : (blockIdxOf e I).natDegree = ∑ i ∈ I, (e.symm i).1.natDegree := by
    unfold blockIdxOf
    exact natDegree_prod_of_monic I _ (fun i _ => (mem_irreduciblesUpTo.mp (e.symm i).2).1)
  have hsm : smallIdxOf e (blockIdxOf e I) = I := by
    ext i
    simp only [smallIdxOf, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      smallPrimes, hpr, S]
    constructor
    · rintro ⟨P, ⟨⟨j, hjI, hPj⟩, _⟩, rfl⟩
      have hPeq : P = e.symm j := Subtype.ext hPj.symm
      rw [hPeq, e.apply_symm_apply]; exact hjI
    · intro hiI
      refine ⟨e.symm i, ⟨⟨i, hiI, rfl⟩, (mem_irreduciblesUpTo.mp (e.symm i).2).2.2.2⟩,
        e.apply_symm_apply i⟩
  exact ⟨hmon, hsq, hdeg, hpr, hsm⟩

omit [CharP K 2] in
private lemma smallIdxOf_props {Z Np : ℕ} (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np)
    {L : K[X]} (hL : L.Monic) (_hsq : Squarefree L) :
    (smallIdxOf e L).image (fun i => (e.symm i).1) = smallPrimes Z L ∧
    blockIdxOf e (smallIdxOf e L) = smallPart Z L ∧
    ∑ i ∈ smallIdxOf e L, (e.symm i).1.natDegree = (smallPart Z L).natDegree := by
  have himg : (smallIdxOf e L).image (fun i => (e.symm i).1) = smallPrimes Z L := by
    ext P
    simp only [smallIdxOf, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨i, ⟨Q, hQ, rfl⟩, rfl⟩
      simpa using hQ
    · intro hP
      have hPall : P ∈ irreduciblesUpTo K Z := smallPrimes_subset_irreduciblesUpTo hL hP
      exact ⟨e ⟨P, hPall⟩, ⟨⟨P, hPall⟩, hP, rfl⟩, by simp⟩
  have hblk : blockIdxOf e (smallIdxOf e L) = smallPart Z L := by
    unfold blockIdxOf smallPart CP20.Divisor.block
    have hinj : Function.Injective (fun i : Fin Np => (e.symm i).1) :=
      fun i₁ i₂ h => e.symm.injective (Subtype.ext h)
    rw [← himg, Finset.prod_image (fun a _ b _ h => hinj h)]
  have hwt : ∑ i ∈ smallIdxOf e L, (e.symm i).1.natDegree = (smallPart Z L).natDegree := by
    rw [← (blockIdxOf_props e (smallIdxOf e L)).2.2.1, hblk]
  exact ⟨himg, hblk, hwt⟩

omit [CharP K 2] in
private lemma smallIdxOf_mul {Z Np : ℕ} (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np)
    {A B : K[X]} (hA : A.Monic) (hB : B.Monic) (hsq : Squarefree (A * B)) :
    Disjoint (smallIdxOf e A) (smallIdxOf e B) ∧
    smallIdxOf e (A * B) = smallIdxOf e A ∪ smallIdxOf e B := by
  obtain ⟨hdisj_p, hunion_p⟩ := primes_mul_of_squarefree hA hB hsq
  have hsm_union : smallPrimes Z (A * B) = smallPrimes Z A ∪ smallPrimes Z B := by
    ext P
    simp only [smallPrimes, Finset.mem_filter, Finset.mem_union, hunion_p]
    tauto
  have hsm_disj : Disjoint (smallPrimes Z A) (smallPrimes Z B) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_p
  constructor
  · rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [smallIdxOf, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at hiA hiB
    obtain ⟨P, hPA, rfl⟩ := hiA
    obtain ⟨Q, hQB, hPQ⟩ := hiB
    have hEq : P = Q := e.injective hPQ.symm
    rw [← hEq] at hQB
    exact Finset.disjoint_left.mp hsm_disj hPA hQB
  · ext i
    simp only [smallIdxOf, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      Finset.mem_union, hsm_union]
    constructor
    · rintro ⟨P, hPA | hPB, rfl⟩
      · exact Or.inl ⟨P, hPA, rfl⟩
      · exact Or.inr ⟨P, hPB, rfl⟩
    · rintro (⟨P, hPA, rfl⟩ | ⟨P, hPB, rfl⟩)
      · exact ⟨P, Or.inl hPA, rfl⟩
      · exact ⟨P, Or.inr hPB, rfl⟩

/-- Valid crossing prefix index sets of weight `r` for threshold `T`. -/
private def validPrefixIdx {Z Np : ℕ} (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np) (T r : ℕ) :
    Finset (Finset (Fin Np)) :=
  (Finset.univ : Finset (Fin Np)).powerset.filter fun I =>
    ∃ hI : I.Nonempty,
      ∑ i ∈ I, (e.symm i).1.natDegree = r ∧
      ∑ i ∈ I.erase (I.max' hI), (e.symm i).1.natDegree < T

private def prefixMaxRank {Np : ℕ} (I : Finset (Fin Np)) : ℕ :=
  if hI : I.Nonempty then 1 + (I.max' hI).val else 1

private def suffixMinRank {Z Np : ℕ} (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np) (B : K[X]) : ℕ :=
  if hB : (smallIdxOf e B).Nonempty then 1 + ((smallIdxOf e B).min' hB).val else Np + 1

private lemma finset_min'_val_congr {Np : ℕ} {S T : Finset (Fin Np)}
    (h : S = T) (hS : S.Nonempty) (hT : T.Nonempty) :
    (S.min' hS).val = (T.min' hT).val := by
  subst h; rfl

omit [CharP K 2] in
private lemma prefixSqf_surj_witness {Z Np Kstar n d : ℕ}
    (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np)
    (hT_pos : 0 < d + Kstar)
    {L : K[X]} (hL : L ∈ prefixSqf K Z Kstar n d) :
    ∃ r ∈ Finset.Ico (d + Kstar) (d + Kstar + Z),
      ∃ I ∈ validPrefixIdx e (d + Kstar) r,
        ∃ B ∈ sqfMonics K (n + d - r),
          Squarefree (blockIdxOf e I * B) ∧
          prefixMaxRank I < suffixMinRank e B ∧
          blockIdxOf e I * B = L := by
  set T := d + Kstar
  let w : Fin Np → ℕ := fun i => (e.symm i).1.natDegree
  have hw_le : ∀ i : Fin Np, w i ≤ Z := fun i => (mem_irreduciblesUpTo.mp (e.symm i).2).2.2.2
  obtain ⟨hLsqf, hLge⟩ := Finset.mem_filter.mp hL
  obtain ⟨hLm, hLd, hLsq⟩ := mem_sqfMonics.mp hLsqf
  have hwt_ge : T ≤ ∑ i ∈ smallIdxOf e L, w i := by
    change T ≤ ∑ i ∈ smallIdxOf e L, (e.symm i).1.natDegree
    rw [(smallIdxOf_props e hLm hLsq).2.2]; exact hLge
  obtain ⟨hU_eq, hsp⟩ := crossingPrefix_spec hT_pos hwt_ge
  generalize hIA_eq : crossingPrefix w T (smallIdxOf e L) = I_A at hU_eq hsp
  generalize hIB_eq : crossingSuffix w T (smallIdxOf e L) = I_B at hU_eq hsp
  generalize hr_eq : (∑ i ∈ I_A, w i) = r
  let A := blockIdxOf e I_A
  let B := blockIdxOf e I_B * largePart Z L
  obtain ⟨hAm, _, hAd, _, hAsm⟩ := blockIdxOf_props e I_A
  obtain ⟨hIBm, _, _, _, _⟩ := blockIdxOf_props e I_B
  obtain ⟨_, _, hVm, _, _, _, _⟩ := smallPart_largePart_props (Z := Z) hLm hLsq
  have hAB_eq : A * B = L := by
    calc
      A * B = (blockIdxOf e I_A * blockIdxOf e I_B) * largePart Z L := by ring
      _ = blockIdxOf e (I_A ∪ I_B) * largePart Z L := by
            unfold blockIdxOf; rw [← Finset.prod_union hsp.disjoint]
      _ = blockIdxOf e (smallIdxOf e L) * largePart Z L := by rw [hU_eq]
      _ = smallPart Z L * largePart Z L := by rw [(smallIdxOf_props e hLm hLsq).2.1]
      _ = L := smallPart_mul_largePart hLm hLsq
  have hBm : B.Monic := hIBm.mul hVm
  have hBsq : Squarefree B := hLsq.squarefree_of_dvd ⟨A, by rw [mul_comm, hAB_eq]⟩
  have hr_bounds : T ≤ r ∧ r < T + Z := by
    rw [← hr_eq]
    exact hsp.sum_bounds (fun i _ => hw_le i)
  have hBd : B.natDegree = n + d - r := by
    have h1 : A.natDegree + B.natDegree = L.natDegree := by
      rw [← natDegree_mul hAm.ne_zero hBm.ne_zero, hAB_eq]
    rw [hAd, hLd] at h1
    change ∑ i ∈ I_A, (e.symm i).1.natDegree = r at hr_eq
    omega
  have hsmB : smallIdxOf e B = I_B := by
    have hdisjAB := (smallIdxOf_mul e hAm hBm (hAB_eq.symm ▸ hLsq)).1
    have hunionAB := (smallIdxOf_mul e hAm hBm (hAB_eq.symm ▸ hLsq)).2
    rw [hAB_eq, hAsm] at hunionAB
    rw [hAsm] at hdisjAB
    have h1 : (I_A ∪ smallIdxOf e B) \ I_A = smallIdxOf e B := Finset.union_sdiff_cancel_left hdisjAB
    have h2 : (I_A ∪ I_B) \ I_A = I_B := Finset.union_sdiff_cancel_left hsp.disjoint
    rw [← h1, ← hunionAB, ← hU_eq, h2]
  have hxy : prefixMaxRank I_A < suffixMinRank e B := by
    unfold prefixMaxRank suffixMinRank
    rw [dite_eq_left hsp.nonempty]
    split_ifs with hBne
    · have hIBne : I_B.Nonempty := hsmB ▸ hBne
      have hlt : (I_A.max' hsp.nonempty).val < (I_B.min' hIBne).val := hsp.max_lt_min hIBne
      rw [finset_min'_val_congr hsmB hBne hIBne]
      omega
    · have hlt := (I_A.max' hsp.nonempty).isLt
      omega
  have hIA_val : I_A ∈ validPrefixIdx e T r :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
      hsp.nonempty, hr_eq, hsp.erase_max_lt⟩
  have hB_mem : B ∈ sqfMonics K (n + d - r) := mem_sqfMonics.mpr ⟨hBm, hBd, hBsq⟩
  exact ⟨r, Finset.mem_Ico.mpr hr_bounds, I_A, hIA_val, B, hB_mem, hAB_eq.symm ▸ hLsq, hxy, hAB_eq⟩

omit [CharP K 2] in
private lemma prefixSqf_mapsTo {Z Np Kstar n d r : ℕ}
    (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np)
    (hrT : d + Kstar ≤ r) (hrn : r ≤ n + d)
    {I : Finset (Fin Np)} {B : K[X]}
    (hI : I ∈ validPrefixIdx e (d + Kstar) r) (hB : B ∈ sqfMonics K (n + d - r))
    (hsqAB : Squarefree (blockIdxOf e I * B)) :
    blockIdxOf e I * B ∈ prefixSqf K Z Kstar n d := by
  obtain ⟨hI_ne, hI_wt, _⟩ := (Finset.mem_filter.mp hI).2
  obtain ⟨hBm, hBd, _⟩ := mem_sqfMonics.mp hB
  obtain ⟨hAm, _, hAd, _, hAsm⟩ := blockIdxOf_props e I
  have hABm : (blockIdxOf e I * B).Monic := hAm.mul hBm
  have hABd : (blockIdxOf e I * B).natDegree = n + d := by
    rw [natDegree_mul hAm.ne_zero hBm.ne_zero, hAd, hI_wt, hBd]; omega
  refine Finset.mem_filter.mpr ⟨mem_sqfMonics.mpr ⟨hABm, hABd, hsqAB⟩, ?_⟩
  obtain ⟨hdisj, hunion⟩ := smallIdxOf_mul e hAm hBm hsqAB
  have hsm_deg := (smallIdxOf_props e hABm hsqAB).2.2
  rw [← hsm_deg, hunion, Finset.sum_union hdisj, hAsm, hI_wt]
  omega

omit [CharP K 2] in
private lemma prefixSqf_inj {Z Np Kstar n d r₁ r₂ : ℕ}
    (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np)
    (hr₁ : d + Kstar ≤ r₁) (hr₂ : d + Kstar ≤ r₂)
    {I₁ I₂ : Finset (Fin Np)} {B₁ B₂ : K[X]}
    (hI₁ : I₁ ∈ validPrefixIdx e (d + Kstar) r₁) (hB₁ : B₁ ∈ sqfMonics K (n + d - r₁))
    (hsq₁ : Squarefree (blockIdxOf e I₁ * B₁)) (hxy₁ : prefixMaxRank I₁ < suffixMinRank e B₁)
    (hI₂ : I₂ ∈ validPrefixIdx e (d + Kstar) r₂) (hB₂ : B₂ ∈ sqfMonics K (n + d - r₂))
    (hsq₂ : Squarefree (blockIdxOf e I₂ * B₂)) (hxy₂ : prefixMaxRank I₂ < suffixMinRank e B₂)
    (hEq : blockIdxOf e I₁ * B₁ = blockIdxOf e I₂ * B₂) :
    r₁ = r₂ ∧ I₁ = I₂ ∧ B₁ = B₂ := by
  let w : Fin Np → ℕ := fun i => (e.symm i).1.natDegree
  obtain ⟨hI₁ne, hI₁wt, hI₁er⟩ := (Finset.mem_filter.mp hI₁).2
  obtain ⟨hI₂ne, hI₂wt, hI₂er⟩ := (Finset.mem_filter.mp hI₂).2
  obtain ⟨hB₁m, _, _⟩ := mem_sqfMonics.mp hB₁
  obtain ⟨hB₂m, _, _⟩ := mem_sqfMonics.mp hB₂
  obtain ⟨hA₁m, _, _, _, hA₁sm⟩ := blockIdxOf_props e I₁
  obtain ⟨hA₂m, _, _, _, hA₂sm⟩ := blockIdxOf_props e I₂
  have hsp₁ : IsCrossingSplit w (d + Kstar) I₁ (smallIdxOf e B₁) := by
    refine IsCrossingSplit.of_max_lt_min (by change d + Kstar ≤ ∑ i ∈ I₁, (e.symm i).1.natDegree; omega)
      hI₁ne hI₁er fun hne => ?_
    unfold prefixMaxRank suffixMinRank at hxy₁
    rw [dite_eq_left hI₁ne, dite_eq_left hne] at hxy₁
    exact Fin.lt_def.mpr (by omega)
  have hsp₂ : IsCrossingSplit w (d + Kstar) I₂ (smallIdxOf e B₂) := by
    refine IsCrossingSplit.of_max_lt_min (by change d + Kstar ≤ ∑ i ∈ I₂, (e.symm i).1.natDegree; omega)
      hI₂ne hI₂er fun hne => ?_
    unfold prefixMaxRank suffixMinRank at hxy₂
    rw [dite_eq_left hI₂ne, dite_eq_left hne] at hxy₂
    exact Fin.lt_def.mpr (by omega)
  have hU₁ := (smallIdxOf_mul e hA₁m hB₁m hsq₁).2
  have hU₂ := (smallIdxOf_mul e hA₂m hB₂m hsq₂).2
  rw [hA₁sm] at hU₁; rw [hA₂sm] at hU₂
  have hUeq : I₁ ∪ smallIdxOf e B₁ = I₂ ∪ smallIdxOf e B₂ := by
    rw [← hU₁, ← hU₂, hEq]
  have hIeq : I₁ = I₂ := (crossing_split_unique hsp₁ hsp₂ hUeq).1
  have hreq : r₁ = r₂ := by rw [← hI₁wt, ← hI₂wt, hIeq]
  have hBeq : B₁ = B₂ := by
    rw [hIeq] at hEq
    exact mul_left_cancel₀ hA₂m.ne_zero hEq
  exact ⟨hreq, hIeq, hBeq⟩

omit [CharP K 2] in
private lemma prefixSqf_crossing_sum_eq {Z Np Kstar n d : ℕ}
    (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np)
    (hT_pos : 0 < d + Kstar) (hr_max_n : d + Kstar + Z ≤ n + d)
    (F : K[X] → ℝ) :
    ∑ L ∈ prefixSqf K Z Kstar n d, F L =
      ∑ r ∈ Finset.Ico (d + Kstar) (d + Kstar + Z),
        ∑ p ∈ ((validPrefixIdx e (d + Kstar) r) ×ˢ (sqfMonics K (n + d - r))).filter
            (fun p => Squarefree (blockIdxOf e p.1 * p.2) ∧
              prefixMaxRank p.1 < suffixMinRank e p.2),
          F (blockIdxOf e p.1 * p.2) := by
  let tFam : ℕ → Finset (Finset (Fin Np) × K[X]) := fun r =>
    ((validPrefixIdx e (d + Kstar) r) ×ˢ (sqfMonics K (n + d - r))).filter
      (fun p => Squarefree (blockIdxOf e p.1 * p.2) ∧ prefixMaxRank p.1 < suffixMinRank e p.2)
  change ∑ L ∈ prefixSqf K Z Kstar n d, F L =
    ∑ r ∈ Finset.Ico (d + Kstar) (d + Kstar + Z), ∑ p ∈ tFam r, F (blockIdxOf e p.1 * p.2)
  rw [← Finset.sum_sigma (Finset.Ico (d + Kstar) (d + Kstar + Z)) tFam
    (fun t => F (blockIdxOf e t.2.1 * t.2.2))]
  symm
  refine Finset.sum_bij (fun t _ => blockIdxOf e t.2.1 * t.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨r, ⟨I, B⟩⟩ ht
    rcases Finset.mem_sigma.mp ht with ⟨hr, hp⟩
    rcases Finset.mem_filter.mp hp with ⟨hprod, hsqAB, _⟩
    rcases Finset.mem_product.mp hprod with ⟨hI, hB⟩
    rcases Finset.mem_Ico.mp hr with ⟨hrT, hrZ⟩
    exact prefixSqf_mapsTo e hrT (by omega) hI hB hsqAB
  · rintro ⟨r₁, ⟨I₁, B₁⟩⟩ ht₁ ⟨r₂, ⟨I₂, B₂⟩⟩ ht₂ hEq
    rcases Finset.mem_sigma.mp ht₁ with ⟨hr₁, hp₁⟩
    rcases Finset.mem_filter.mp hp₁ with ⟨hprod₁, hsq₁, hxy₁⟩
    rcases Finset.mem_product.mp hprod₁ with ⟨hI₁, hB₁⟩
    rcases Finset.mem_sigma.mp ht₂ with ⟨hr₂, hp₂⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hprod₂, hsq₂, hxy₂⟩
    rcases Finset.mem_product.mp hprod₂ with ⟨hI₂, hB₂⟩
    obtain ⟨rfl, rfl, rfl⟩ := prefixSqf_inj e (Finset.mem_Ico.mp hr₁).1
      (Finset.mem_Ico.mp hr₂).1 hI₁ hB₁ hsq₁ hxy₁ hI₂ hB₂ hsq₂ hxy₂ hEq
    rfl
  · intro L hL
    obtain ⟨r, hr, I_A, hIA, B, hB, hsqAB, hxy, hAB_eq⟩ := prefixSqf_surj_witness e hT_pos hL
    exact ⟨⟨r, (I_A, B)⟩, Finset.mem_sigma.mpr ⟨hr,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hIA, hB⟩, hsqAB, hxy⟩⟩, hAB_eq⟩

/-- Single-`d` prefix sum bound (`CP20-Q4 §6`, eq. (17)):
under `corr_eq5` and parameter inequalities,
`|q^(-(n+d)) ∑_{L ∈ prefixSqf} μ(L) (q^d I(L) - 1)| ≤
  (3/2 + log(2 q^Z + 2)) * Z * (√d * q^(-K_*/2) + √C₅ * q^(d - n/200))`. -/
theorem prefix_sum_single_d_bound
    {C₅ : ℝ} (hC₅ : 0 < C₅) {γ : K} {n d Z Kstar : ℕ}
    (hd1 : 1 ≤ d) (hK1 : 1 ≤ Kstar) (_hZ1 : 1 ≤ Z)
    (hr_max_n : d + Kstar + Z ≤ n + d)
    (hcorr : ∀ r : ℕ, d + Kstar ≤ r → r < d + Kstar + Z →
      ∀ A A' : K[X], A ∈ sqfMonics K r → A' ∈ sqfMonics K r →
      ∀ h h' : K[X], h ∈ lowDegPoly K d → h' ∈ lowDegPoly K d →
      h ≠ 0 → h' ≠ 0 → h * A' ≠ h' * A →
      |(1 / (Fintype.card K : ℝ) ^ (n + d - r)) *
        ∑ B ∈ CP20.Divisor.monics K (n + d - r), fAh A h B * fAh A' h' B| ≤
        C₅ * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100)) :
    |(1 / (Fintype.card K : ℝ) ^ (n + d)) *
      ∑ L ∈ prefixSqf K Z Kstar n d,
        (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1)| ≤
      (3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2)) * (Z : ℝ) *
        (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
          Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 200)) := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hq_ge1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.card_pos (α := K))
  set P_all := irreduciblesUpTo K Z
  suffices hgen : ∀ (Np : ℕ) (e : ↥P_all ≃ Fin Np), Np = P_all.card →
      |(1 / (Fintype.card K : ℝ) ^ (n + d)) *
        ∑ L ∈ prefixSqf K Z Kstar n d,
          (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1)| ≤
      (3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2)) * (Z : ℝ) *
        (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
          Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 200)) by
    exact hgen P_all.card ((Fintype.equivFin ↥P_all).trans (finCongr (Fintype.card_coe P_all))) rfl
  intro Np e hNp_eq
  set T := d + Kstar
  set J0 := Np + 1
  have hJ0 : 1 ≤ J0 := by omega
  have : NeZero (2 * J0 + 1) := ⟨by omega⟩
  have hx_bounds : ∀ I : Finset (Fin Np), 1 ≤ prefixMaxRank I ∧ prefixMaxRank I ≤ J0 := by
    intro I; unfold prefixMaxRank; split_ifs with hI
    · have := (I.max' hI).isLt; omega
    · omega
  have hy_bounds : ∀ B : K[X], 1 ≤ suffixMinRank e B ∧ suffixMinRank e B ≤ J0 := by
    intro B; unfold suffixMinRank; split_ifs with hB
    · have := ((smallIdxOf e B).min' hB).isLt; omega
    · omega
  have hbij_sum := prefixSqf_crossing_sum_eq e (by omega : 0 < T) hr_max_n
    (fun L => (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1))
  -- Work in `ℂ` so we can apply `lt_indicator_fourier_separation`!
  let cH : K[X] → ℂ := fun h => ((psi (γ * h.coeff (d - 1)) : ℤ) : ℂ)
  have hcH_norm : ∀ h, ‖cH h‖ ≤ 1 := by
    intro h
    dsimp only [cH]
    rcases psi_eq_one_or_neg_one (γ * h.coeff (d - 1)) with h1 | h1 <;> simp [h1]
  have hterm_fourier : ∀ {r : ℕ} {I : Finset (Fin Np)} {B : K[X]},
      I ∈ validPrefixIdx e T r → B ∈ CP20.Divisor.monics K (n + d - r) → r ≤ n + d →
      Squarefree (blockIdxOf e I * B) →
      (((CP20.mobius (blockIdxOf e I * B) : ℝ) *
        ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n (blockIdxOf e I * B) : ℝ) - 1)) : ℂ) =
      (CP20.mobius (blockIdxOf e I) : ℂ) * (CP20.mobius B : ℂ) *
        ∑ h ∈ nonzeroDegLT K d, cH h * (fAh (blockIdxOf e I) h B : ℂ) := by
    intro r I B hIv hBm' hrle hsqAB
    obtain ⟨hAm, _, hAd, _, _⟩ := blockIdxOf_props e I
    obtain ⟨_, hIwt, _⟩ := (Finset.mem_filter.mp hIv).2
    obtain ⟨hBm, hBd⟩ := CP20.Divisor.mem_monics.mp hBm'
    have hABm : (blockIdxOf e I * B).Monic := hAm.mul hBm
    have hABd : (blockIdxOf e I * B).natDegree = n + d := by
      rw [natDegree_mul hAm.ne_zero hBm.ne_zero, hAd, hIwt, hBd]; omega
    have hdet := fourier_detector_indicatorI (γ := γ) hd1 hABm hsqAB hABd
    rw [lowDegPoly_eq_insert_zero_nonzeroDegLT hd1,
      Finset.sum_insert (zero_notMem_nonzeroDegLT d),
      coeff_zero, mul_zero, psi_zero, zero_mul, resInf_zero, psi_zero, mul_one] at hdet
    have hsub_int :
        (Fintype.card K : ℤ) ^ d * indicatorI K γ n (blockIdxOf e I * B) - 1 =
          ∑ h ∈ nonzeroDegLT K d,
            psi (γ * h.coeff (d - 1)) * psi (resInf (blockIdxOf e I * B) (h * sqrtMod (blockIdxOf e I * B))) := by
      omega
    have hsub_c :
        ((Fintype.card K : ℂ) ^ d * (indicatorI K γ n (blockIdxOf e I * B) : ℂ) - 1) =
          ∑ h ∈ nonzeroDegLT K d, cH h * (fAh (blockIdxOf e I) h B : ℂ) := by
      have h1 := congrArg (fun z : ℤ => (z : ℂ)) hsub_int
      push_cast at h1 ⊢
      rw [h1]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [cH, fAh, hsqAB, ↓reduceIte, Complex.ofReal_intCast]
    push_cast
    rw [hsub_c, CP20.mobius_mul hsqAB]
    push_cast; rfl
  -- Rewrite the full sum in `ℂ` via `lt_indicator_fourier_separation`
  have hfull_complex :
      (((1 / (Fintype.card K : ℝ) ^ (n + d)) *
        ∑ L ∈ prefixSqf K Z Kstar n d,
          (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1) : ℝ) : ℂ) =
      ∑ r ∈ Finset.Ico T (T + Z),
        ∑ j : ZMod (2 * J0 + 1),
          fourierCoeff J0 j *
            ((1 / ((Fintype.card K : ℂ) ^ (n + d))) *
              ∑ B ∈ CP20.Divisor.monics K (n + d - r),
                ((CP20.mobius B : ℂ) * cyclicChar (2 * J0 + 1) (j * (suffixMinRank e B : ZMod (2 * J0 + 1)))) *
                ∑ A ∈ sqfMonics K r,
                  (if A ∈ (validPrefixIdx e T r).image (blockIdxOf e) then
                    (CP20.mobius A : ℂ) *
                      cyclicChar (2 * J0 + 1) (-(j * (prefixMaxRank (smallIdxOf e A) : ZMod (2 * J0 + 1))))
                  else 0) *
                  ∑ h ∈ nonzeroDegLT K d, cH h * (fAh A h B : ℂ)) := by
    rw [hbij_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hrT, hrZ⟩ := Finset.mem_Ico.mp hr
    have hrle : r ≤ n + d := by omega
    rw [Complex.ofReal_sum]
    let αj : ZMod (2 * J0 + 1) → K[X] → ℂ := fun j A =>
      if A ∈ (validPrefixIdx e T r).image (blockIdxOf e) then
        (CP20.mobius A : ℂ) *
          cyclicChar (2 * J0 + 1) (-(j * (prefixMaxRank (smallIdxOf e A) : ZMod (2 * J0 + 1))))
      else 0
    have hblock_inj : Function.Injective (blockIdxOf e) := by
      intro I₁ I₂ hEq
      have h1 := (blockIdxOf_props e I₁).2.2.2.2
      have h2 := (blockIdxOf_props e I₂).2.2.2.2
      rw [← h1, ← h2, hEq]
    have himg_sub : (validPrefixIdx e T r).image (blockIdxOf e) ⊆ sqfMonics K r := by
      intro A hA
      obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨hAm, hAsq, hAd, _, _⟩ := blockIdxOf_props e I
      obtain ⟨_, hIwt, _⟩ := (Finset.mem_filter.mp hI).2
      exact mem_sqfMonics.mpr ⟨hAm, by rw [hAd, hIwt], hAsq⟩
    have hinner_eq :
        ∑ p ∈ ((validPrefixIdx e T r) ×ˢ (sqfMonics K (n + d - r))).filter
            (fun p => Squarefree (blockIdxOf e p.1 * p.2) ∧ prefixMaxRank p.1 < suffixMinRank e p.2),
          (((CP20.mobius (blockIdxOf e p.1 * p.2) : ℝ) *
            ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n (blockIdxOf e p.1 * p.2) : ℝ) - 1)) : ℂ) =
        ∑ j : ZMod (2 * J0 + 1), fourierCoeff J0 j *
          ∑ B ∈ CP20.Divisor.monics K (n + d - r),
            ((CP20.mobius B : ℂ) * cyclicChar (2 * J0 + 1) (j * (suffixMinRank e B : ZMod (2 * J0 + 1)))) *
            ∑ A ∈ sqfMonics K r, αj j A *
              ∑ h ∈ nonzeroDegLT K d, cH h * (fAh A h B : ℂ) := by
      have h1 :
          ∑ p ∈ ((validPrefixIdx e T r) ×ˢ (sqfMonics K (n + d - r))).filter
              (fun p => Squarefree (blockIdxOf e p.1 * p.2) ∧ prefixMaxRank p.1 < suffixMinRank e p.2),
            (((CP20.mobius (blockIdxOf e p.1 * p.2) : ℝ) *
              ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n (blockIdxOf e p.1 * p.2) : ℝ) - 1)) : ℂ) =
          ∑ B ∈ CP20.Divisor.monics K (n + d - r),
            ∑ I ∈ validPrefixIdx e T r,
              (if prefixMaxRank I < suffixMinRank e B then (1 : ℂ) else 0) *
                ((CP20.mobius (blockIdxOf e I) : ℂ) * (CP20.mobius B : ℂ) *
                  ∑ h ∈ nonzeroDegLT K d, cH h * (fAh (blockIdxOf e I) h B : ℂ)) := by
        rw [Finset.sum_filter, Finset.sum_product, Finset.sum_comm]
        unfold sqfMonics
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun B hB => ?_
        by_cases hBsq : Squarefree B
        · simp only [hBsq, ↓reduceIte]
          refine Finset.sum_congr rfl fun I hI => ?_
          by_cases hsqAB : Squarefree (blockIdxOf e I * B)
          · by_cases hxy : prefixMaxRank I < suffixMinRank e B
            · simp only [hsqAB, hxy, and_self, ↓reduceIte, one_mul]
              exact hterm_fourier hI hB hrle hsqAB
            · simp [hsqAB, hxy]
          · simp only [hsqAB, false_and, ↓reduceIte]
            have hz : ∑ h ∈ nonzeroDegLT K d, cH h * (fAh (blockIdxOf e I) h B : ℂ) = 0 := by
              refine Finset.sum_eq_zero fun h _ => ?_
              simp [fAh, hsqAB]
            rw [hz, mul_zero, mul_zero]
        · simp only [hBsq, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun I _ => ?_
          rw [CP20.mobius_of_not_squarefree hBsq]
          simp
      rw [h1]
      have h2 :
          ∑ B ∈ CP20.Divisor.monics K (n + d - r),
            ∑ I ∈ validPrefixIdx e T r,
              (if prefixMaxRank I < suffixMinRank e B then (1 : ℂ) else 0) *
                ((CP20.mobius (blockIdxOf e I) : ℂ) * (CP20.mobius B : ℂ) *
                  ∑ h ∈ nonzeroDegLT K d, cH h * (fAh (blockIdxOf e I) h B : ℂ)) =
          ∑ j : ZMod (2 * J0 + 1), fourierCoeff J0 j *
            ∑ B ∈ CP20.Divisor.monics K (n + d - r),
              ((CP20.mobius B : ℂ) * cyclicChar (2 * J0 + 1) (j * (suffixMinRank e B : ZMod (2 * J0 + 1)))) *
              ∑ I ∈ validPrefixIdx e T r,
                ((CP20.mobius (blockIdxOf e I) : ℂ) *
                  cyclicChar (2 * J0 + 1) (-(j * (prefixMaxRank I : ZMod (2 * J0 + 1))))) *
                ∑ h ∈ nonzeroDegLT K d, cH h * (fAh (blockIdxOf e I) h B : ℂ) := by
        have hsep : ∀ B I,
            (if prefixMaxRank I < suffixMinRank e B then (1 : ℂ) else 0) *
              ((CP20.mobius (blockIdxOf e I) : ℂ) * (CP20.mobius B : ℂ) *
                ∑ h ∈ nonzeroDegLT K d, cH h * (fAh (blockIdxOf e I) h B : ℂ)) =
            ∑ j : ZMod (2 * J0 + 1), fourierCoeff J0 j *
              (((CP20.mobius B : ℂ) * cyclicChar (2 * J0 + 1) (j * (suffixMinRank e B : ZMod (2 * J0 + 1)))) *
                (((CP20.mobius (blockIdxOf e I) : ℂ) *
                  cyclicChar (2 * J0 + 1) (-(j * (prefixMaxRank I : ZMod (2 * J0 + 1))))) *
                  ∑ h ∈ nonzeroDegLT K d, cH h * (fAh (blockIdxOf e I) h B : ℂ))) := by
          intro B I
          rw [lt_indicator_fourier_separation hJ0 (hx_bounds I).1 (hx_bounds I).2
            (hy_bounds B).1 (hy_bounds B).2, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hsep]
        have hswap2 : ∀ B ∈ CP20.Divisor.monics K (n + d - r),
            ∑ I ∈ validPrefixIdx e T r, ∑ j : ZMod (2 * J0 + 1),
              fourierCoeff J0 j *
                (((CP20.mobius B : ℂ) * cyclicChar (2 * J0 + 1) (j * (suffixMinRank e B : ZMod (2 * J0 + 1)))) *
                  (((CP20.mobius (blockIdxOf e I) : ℂ) *
                    cyclicChar (2 * J0 + 1) (-(j * (prefixMaxRank I : ZMod (2 * J0 + 1))))) *
                    ∑ h ∈ nonzeroDegLT K d, cH h * (fAh (blockIdxOf e I) h B : ℂ))) =
            ∑ j : ZMod (2 * J0 + 1), ∑ I ∈ validPrefixIdx e T r,
              fourierCoeff J0 j *
                (((CP20.mobius B : ℂ) * cyclicChar (2 * J0 + 1) (j * (suffixMinRank e B : ZMod (2 * J0 + 1)))) *
                  (((CP20.mobius (blockIdxOf e I) : ℂ) *
                    cyclicChar (2 * J0 + 1) (-(j * (prefixMaxRank I : ZMod (2 * J0 + 1))))) *
                    ∑ h ∈ nonzeroDegLT K d, cH h * (fAh (blockIdxOf e I) h B : ℂ))) :=
          fun B _ => Finset.sum_comm
        rw [Finset.sum_congr rfl hswap2, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun B _ => ?_
      congr 1
      rw [← Finset.sum_subset himg_sub]
      · rw [Finset.sum_image (fun I₁ _ I₂ _ h => hblock_inj h)]
        refine Finset.sum_congr rfl fun I hI => ?_
        have hmem : blockIdxOf e I ∈ (validPrefixIdx e T r).image (blockIdxOf e) :=
          Finset.mem_image_of_mem _ hI
        simp only [αj, hmem, ↓reduceIte, (blockIdxOf_props e I).2.2.2.2]
      · intro A _ hAnot
        simp only [αj, hAnot, ↓reduceIte, zero_mul]
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one,
      Complex.ofReal_natCast, Complex.ofReal_intCast]
    have hinner_eq' :
        ∑ p ∈ ((validPrefixIdx e (d + Kstar) r) ×ˢ (sqfMonics K (n + d - r))).filter
            (fun p => Squarefree (blockIdxOf e p.1 * p.2) ∧ prefixMaxRank p.1 < suffixMinRank e p.2),
          ((CP20.mobius (blockIdxOf e p.1 * p.2) : ℂ) *
            ((Fintype.card K : ℂ) ^ d * (indicatorI K γ n (blockIdxOf e p.1 * p.2) : ℂ) - 1)) =
        ∑ j : ZMod (2 * J0 + 1), fourierCoeff J0 j *
          ∑ B ∈ CP20.Divisor.monics K (n + d - r),
            ((CP20.mobius B : ℂ) * cyclicChar (2 * J0 + 1) (j * (suffixMinRank e B : ZMod (2 * J0 + 1)))) *
            ∑ A ∈ sqfMonics K r, αj j A *
              ∑ h ∈ nonzeroDegLT K d, cH h * (fAh A h B : ℂ) := by
      simpa only [Complex.ofReal_intCast, Complex.ofReal_natCast] using hinner_eq
    rw [hinner_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  -- Take norms and apply `separated_bilinear_bound` + `sum_norm_fourierCoeff_le`!
  have hnorm_lhs :
      |(1 / (Fintype.card K : ℝ) ^ (n + d)) *
        ∑ L ∈ prefixSqf K Z Kstar n d,
          (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1)| =
      ‖(((1 / (Fintype.card K : ℝ) ^ (n + d)) *
        ∑ L ∈ prefixSqf K Z Kstar n d,
          (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_lhs, hfull_complex]
  have hL1_fc : ∑ j : ZMod (2 * J0 + 1), ‖fourierCoeff J0 j‖ ≤
      3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2) := by
    have h1 := sum_norm_fourierCoeff_le J0
    have h2 := (harmonicSum_log_bounds J0).2
    have hJ0_le : ((J0 : ℝ) + 1) ≤ 2 * (Fintype.card K : ℝ) ^ Z + 2 := by
      have hcard := card_irreduciblesUpTo_le (K := K) Z
      have hnat : J0 + 1 ≤ 2 * Fintype.card K ^ Z + 2 := by
        change Np + 1 + 1 ≤ _
        rw [hNp_eq]
        exact Nat.add_le_add_right hcard 2
      exact_mod_cast hnat
    have hlog_mono : Real.log ((J0 : ℝ) + 1) ≤ Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2) :=
      Real.log_le_log (by positivity) hJ0_le
    change ∑ j : ZMod (2 * J0 + 1), ‖fourierCoeff J0 j‖ ≤ _
    unfold harmonicSum at h2
    linarith
  calc
    ‖∑ r ∈ Finset.Ico T (T + Z), ∑ j : ZMod (2 * J0 + 1), _‖
        ≤ ∑ r ∈ Finset.Ico T (T + Z),
            ‖∑ j : ZMod (2 * J0 + 1), _‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.Ico T (T + Z),
          (3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2)) *
            (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
              Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 200)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          obtain ⟨hrT, hrZ⟩ := Finset.mem_Ico.mp hr
          have hdr : d ≤ r := by omega
          have hrn : r ≤ n + d := by omega
          have hsep_r : ∀ j : ZMod (2 * J0 + 1),
              ‖(1 / ((Fintype.card K : ℂ) ^ (n + d))) *
                ∑ B ∈ CP20.Divisor.monics K (n + d - r),
                  ((CP20.mobius B : ℂ) * cyclicChar (2 * J0 + 1) (j * (suffixMinRank e B : ZMod (2 * J0 + 1)))) *
                  ∑ A ∈ sqfMonics K r,
                    (if A ∈ (validPrefixIdx e T r).image (blockIdxOf e) then
                      (CP20.mobius A : ℂ) *
                        cyclicChar (2 * J0 + 1) (-(j * (prefixMaxRank (smallIdxOf e A) : ZMod (2 * J0 + 1))))
                    else 0) *
                    ∑ h ∈ nonzeroDegLT K d, cH h * (fAh A h B : ℂ)‖ ≤
              Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
                Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 200) := by
            intro j
            have hb := separated_bilinear_bound hC₅ hd1 hdr hrn (hcorr r hrT hrZ)
              (fun A => if A ∈ (validPrefixIdx e T r).image (blockIdxOf e) then
                (CP20.mobius A : ℂ) *
                  cyclicChar (2 * J0 + 1) (-(j * (prefixMaxRank (smallIdxOf e A) : ZMod (2 * J0 + 1))))
                else 0)
              (fun B => (CP20.mobius B : ℂ) * cyclicChar (2 * J0 + 1) (j * (suffixMinRank e B : ZMod (2 * J0 + 1))))
              cH
              (fun A _ => by
                split_ifs
                · rw [norm_mul, norm_cyclicChar, mul_one, Complex.norm_intCast]
                  unfold CP20.mobius; split_ifs <;> simp
                · simp)
              (fun B _ => by
                rw [norm_mul, norm_cyclicChar, mul_one, Complex.norm_intCast]
                unfold CP20.mobius; split_ifs <;> simp)
              (fun h _ => hcH_norm h)
            refine hb.trans (add_le_add ?_ le_rfl)
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
            refine Real.rpow_le_rpow_of_exponent_le hq_ge1 ?_
            have hkr : (d : ℝ) + (Kstar : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrT
            linarith
          calc
            ‖∑ j : ZMod (2 * J0 + 1), _‖
                ≤ ∑ j : ZMod (2 * J0 + 1), ‖fourierCoeff J0 j‖ *
                    (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
                      Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 200)) := by
                  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
                  rw [norm_mul]
                  exact mul_le_mul_of_nonneg_left (hsep_r j) (norm_nonneg _)
            _ = (∑ j : ZMod (2 * J0 + 1), ‖fourierCoeff J0 j‖) *
                  (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
                    Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 200)) :=
                  (Finset.sum_mul _ _ _).symm
            _ ≤ (3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2)) *
                  (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
                    Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 200)) :=
                  mul_le_mul_of_nonneg_right hL1_fc (by positivity)
    _ = (3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2)) * (Z : ℝ) *
          (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
            Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 200)) := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]
          ring

/-- **Step C (`prefix_error_bound_eq17`)**:
Summing the weighted prefix contribution over `1 ≤ d ≤ 2 W` yields `O_q(1 / n)`
(in fact `O_q(n^{-18})`). -/
theorem prefix_error_bound_eq17 (hCorr : CorrelationHyp K) :
    ∃ C_pref : ℝ, 0 < C_pref ∧ ∃ N_pref : ℕ, ∀ n : ℕ, N_pref ≤ n →
      ∀ γ : K, γ ≠ 0 →
      |∑ d ∈ Finset.Icc 1 (2 * innerW n),
        g (innerW n : ℝ) (d : ℝ) *
          ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
            ∑ L ∈ prefixSqf K (innerZ n) (innerKstar K n) n d,
              (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1))| ≤
        C_pref / (n : ℝ) := by
  obtain ⟨C₅, hC₅, N₅, hcorr5⟩ := hCorr.corr_eq5
  obtain ⟨N₀, hparams⟩ := innerParams_eventually K
  have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (Fintype.card K : ℝ) := Real.log_pos (by linarith)
  refine ⟨4 * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅), by positivity,
    max N₅ N₀, fun n hn γ _ => ?_⟩
  have hn5 : N₅ ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hn36, hlog40, hW1, _, hK1, hKpow, _, hZ1, h4WKZ, h2WKZ, h2W3Z, _, _, _, h2Wn, _, hpow12, _⟩ :=
    hparams n hn0
  set W := innerW n
  set Z := innerZ n
  set Kstar := innerKstar K n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hZn : Z ≤ n := by unfold Z innerZ; exact Nat.div_le_self _ _
  have hlog_fc : 3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2) ≤
      (4 + Real.log (Fintype.card K : ℝ)) * (n : ℝ) := by
    have h4q : 2 * (Fintype.card K : ℝ) ^ Z + 2 ≤ 4 * (Fintype.card K : ℝ) ^ Z := by
      have : (1 : ℝ) ≤ (Fintype.card K : ℝ) ^ Z := one_le_pow₀ (by linarith)
      linarith
    have hlog1 : Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2) ≤ Real.log (4 * (Fintype.card K : ℝ) ^ Z) :=
      Real.log_le_log (by positivity) h4q
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog1
    have hlog4 : Real.log 4 ≤ 2 := by
      have : Real.log 4 ≤ 4 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      have h2 : Real.log (2 : ℝ) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have h42 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; norm_num
      linarith
    have hZn_r : (Z : ℝ) ≤ (n : ℝ) := by exact_mod_cast hZn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  have hK_neg : (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) ≤ ((n : ℝ) ^ (12 : ℕ))⁻¹ := by
    have h1 : (n : ℝ) ^ (24 : ℕ) ≤ (Fintype.card K : ℝ) ^ Kstar := by
      calc
        (n : ℝ) ^ (24 : ℕ) ≤ (n : ℝ) ^ (50 : ℕ) := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ n by omega)) (by decide)
        _ ≤ (Fintype.card K : ℝ) ^ Kstar := hKpow
    have hsqrt := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 24,
      ← Real.rpow_natCast (Fintype.card K : ℝ) Kstar, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_mul hq_pos.le] at hsqrt
    have h24 : ((24 : ℕ) : ℝ) * (1 / 2) = ((12 : ℕ) : ℝ) := by norm_num
    rw [h24, Real.rpow_natCast] at hsqrt
    have hneg_eq : (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) =
        ((Fintype.card K : ℝ) ^ ((Kstar : ℝ) * (1 / 2)))⁻¹ := by
      rw [← Real.rpow_neg hq_pos.le]
      congr 1; ring
    rw [hneg_eq]
    exact inv_anti₀ (by positivity) hsqrt
  have hterm : ∀ d ∈ Finset.Icc 1 (2 * W),
      |g (W : ℝ) (d : ℝ) *
        ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
          ∑ L ∈ prefixSqf K Z Kstar n d,
            (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1))| ≤
      (n : ℝ) ^ (4 : ℕ) * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) * ((n : ℝ) ^ (12 : ℕ))⁻¹ := by
    intro d hd
    obtain ⟨hd1, hd2W⟩ := Finset.mem_Icc.mp hd
    rw [abs_mul]
    have hg_le : |g (W : ℝ) (d : ℝ)| ≤ (n : ℝ) := by
      have h1 := abs_g_le hW_pos (d : ℝ)
      have h2 : 2 * (W : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2Wn
      linarith
    have hpref := prefix_sum_single_d_bound hC₅ (γ := γ) hd1 hK1 hZ1 (by omega)
      (fun r hrT hrZ A A' hA hA' h h' hh hh' h0 h0' hne =>
        hcorr5 n d r hn5 hd1 (by omega) (by omega) A A' hA hA' h h' hh hh' h0 h0' hne)
    have hsqrt_d : Real.sqrt (d : ℝ) ≤ (n : ℝ) := by
      have hd_le_n : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans hd2W h2Wn)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hsq : (d : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq hn_pos.le])
    have hq_exp : (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 200) ≤ ((n : ℝ) ^ (12 : ℕ))⁻¹ := by
      have hd_small : (d : ℝ) ≤ (n : ℝ) / 1000 := by
        have : d ≤ n / 1000 := by omega
        have : (d : ℝ) ≤ ((n / 1000 : ℕ) : ℝ) := by exact_mod_cast this
        have hdiv : ((n / 1000 : ℕ) : ℝ) ≤ (n : ℝ) / 1000 := by
          rw [le_div_iff₀ (by norm_num)]
          exact_mod_cast Nat.div_mul_le_self n 1000
        linarith
      have hexp_le : (d : ℝ) - (n : ℝ) / 200 ≤ -(n : ℝ) / 500 := by linarith
      calc
        (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 200)
            ≤ (Fintype.card K : ℝ) ^ (-(n : ℝ) / 500) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
        _ = ((Fintype.card K : ℝ) ^ ((n : ℝ) / 500))⁻¹ := by
              rw [← Real.rpow_neg hq_pos.le]; congr 1; ring
        _ ≤ ((n : ℝ) ^ (12 : ℕ))⁻¹ := inv_anti₀ (by positivity) hpow12
    have hbrack :
        Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
          Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 200) ≤
        (n : ℝ) * (1 + Real.sqrt C₅) * ((n : ℝ) ^ (12 : ℕ))⁻¹ := by
      have h1 : Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) ≤
          (n : ℝ) * ((n : ℝ) ^ (12 : ℕ))⁻¹ :=
        mul_le_mul hsqrt_d hK_neg (by positivity) hn_pos.le
      have h2 : Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 200) ≤
          (n : ℝ) * Real.sqrt C₅ * ((n : ℝ) ^ (12 : ℕ))⁻¹ := by
        have h3 := mul_le_mul_of_nonneg_left hq_exp (Real.sqrt_nonneg C₅)
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have h4 : Real.sqrt C₅ * ((n : ℝ) ^ (12 : ℕ))⁻¹ ≤ (n : ℝ) * (Real.sqrt C₅ * ((n : ℝ) ^ (12 : ℕ))⁻¹) :=
          le_mul_of_one_le_left (by positivity) hn1
        linarith
      linarith
    have hZ_r : (Z : ℝ) ≤ (n : ℝ) := by exact_mod_cast hZn
    have hpref2 :
        |(1 / (Fintype.card K : ℝ) ^ (n + d)) *
          ∑ L ∈ prefixSqf K Z Kstar n d,
            (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1)| ≤
        ((4 + Real.log (Fintype.card K : ℝ)) * (n : ℝ)) * (n : ℝ) *
          ((n : ℝ) * (1 + Real.sqrt C₅) * ((n : ℝ) ^ (12 : ℕ))⁻¹) := by
      refine hpref.trans ?_
      have hmul1 : (3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2)) * (Z : ℝ) ≤
          ((4 + Real.log (Fintype.card K : ℝ)) * (n : ℝ)) * (n : ℝ) :=
        mul_le_mul hlog_fc hZ_r (Nat.cast_nonneg Z) (by positivity)
      exact mul_le_mul hmul1 hbrack (by positivity) (by positivity)
    have hprod := mul_le_mul hg_le hpref2 (abs_nonneg _) hn_pos.le
    calc
      |g (W : ℝ) (d : ℝ)| *
          |(1 / (Fintype.card K : ℝ) ^ (n + d)) *
            ∑ L ∈ prefixSqf K Z Kstar n d,
              (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1)|
          ≤ (n : ℝ) * (((4 + Real.log (Fintype.card K : ℝ)) * (n : ℝ)) * (n : ℝ) *
              ((n : ℝ) * (1 + Real.sqrt C₅) * ((n : ℝ) ^ (12 : ℕ))⁻¹)) := hprod
      _ = (n : ℝ) ^ (4 : ℕ) * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) *
            ((n : ℝ) ^ (12 : ℕ))⁻¹ := by ring
  have hcard_le : ((Finset.Icc 1 (2 * W)).card : ℝ) ≤ (n : ℝ) := by
    rw [Nat.card_Icc]
    have : 2 * W + 1 - 1 ≤ n := by omega
    exact_mod_cast this
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hpow_le : (n : ℝ) ^ (5 : ℕ) * ((n : ℝ) ^ (12 : ℕ))⁻¹ ≤ 1 / (n : ℝ) := by
    have h6 : (n : ℝ) ^ (6 : ℕ) ≤ (n : ℝ) ^ (12 : ℕ) := pow_le_pow_right₀ hn_ge1 (by decide)
    have hpos12 : (0 : ℝ) < (n : ℝ) ^ (12 : ℕ) := by positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ hpos12 hn_pos]
    have : (n : ℝ) ^ (5 : ℕ) * (n : ℝ) = (n : ℝ) ^ (6 : ℕ) := by ring
    linarith
  calc
    |∑ d ∈ Finset.Icc 1 (2 * W),
        g (W : ℝ) (d : ℝ) *
          ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
            ∑ L ∈ prefixSqf K Z Kstar n d,
              (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1))|
        ≤ ∑ d ∈ Finset.Icc 1 (2 * W),
            |g (W : ℝ) (d : ℝ) *
              ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
                ∑ L ∈ prefixSqf K Z Kstar n d,
                  (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 (2 * W),
          (n : ℝ) ^ (4 : ℕ) * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) *
            ((n : ℝ) ^ (12 : ℕ))⁻¹ := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 (2 * W)).card : ℝ) *
          ((n : ℝ) ^ (4 : ℕ) * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) *
            ((n : ℝ) ^ (12 : ℕ))⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) *
          ((n : ℝ) ^ (4 : ℕ) * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) *
            ((n : ℝ) ^ (12 : ℕ))⁻¹) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) *
          ((n : ℝ) ^ (5 : ℕ) * ((n : ℝ) ^ (12 : ℕ))⁻¹) := by ring
    _ ≤ (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) * (1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ ≤ 4 * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) / (n : ℝ) := by
          have hpos_c : 0 ≤ (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) / (n : ℝ) := by positivity
          have h1 : (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) * (1 / (n : ℝ)) =
              (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) / (n : ℝ) := by ring
          have h4 : 4 * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) / (n : ℝ) =
              4 * ((4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) / (n : ℝ)) := by ring
          linarith

end StepC

/-! ### Section 4 (Step D): Two-Colour Upper Sieve & Equation (20) (`CP20-Q4 §7`) -/

section StepD

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
private lemma squarefree_mul_of_coprime {A B : K[X]}
    (hA : Squarefree A) (hB : Squarefree B) (hcop : IsCoprime A B) :
    Squarefree (A * B) := by
  intro d hd
  have h1 : d ∣ A * B := dvd_trans (dvd_mul_right d d) hd
  set g₁ := EuclideanDomain.gcd d A
  set g₂ := EuclideanDomain.gcd d B
  have hg₁A : g₁ ∣ A := EuclideanDomain.gcd_dvd_right d A
  have hg₁d : g₁ ∣ d := EuclideanDomain.gcd_dvd_left d A
  have hg₂B : g₂ ∣ B := EuclideanDomain.gcd_dvd_right d B
  have hg₂d : g₂ ∣ d := EuclideanDomain.gcd_dvd_left d B
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨qA, hqA⟩ := hg₁A
  obtain ⟨qB, hqB⟩ := hg₂B
  have hcop_g1B : IsCoprime g₁ B := ⟨u * qA, v, by rw [← huv, hqA]; ring⟩
  have hcop_g2A : IsCoprime g₂ A := ⟨v * qB, u, by rw [← huv, hqB]; ring⟩
  have hcop_g1sqB : IsCoprime (g₁ * g₁) B := hcop_g1B.mul_left hcop_g1B
  have hcop_g2sqA : IsCoprime (g₂ * g₂) A := hcop_g2A.mul_left hcop_g2A
  have hg₁sq : g₁ * g₁ ∣ A := hcop_g1sqB.dvd_of_dvd_mul_right (dvd_trans (mul_dvd_mul hg₁d hg₁d) hd)
  have hg₂sq : g₂ * g₂ ∣ B := hcop_g2sqA.dvd_of_dvd_mul_left (dvd_trans (mul_dvd_mul hg₂d hg₂d) hd)
  have hu₁ : IsUnit g₁ := hA g₁ hg₁sq
  have hu₂ : IsUnit g₂ := hB g₂ hg₂sq
  have hd_copA : IsCoprime d A := EuclideanDomain.gcd_isUnit_iff.mp hu₁
  have hd_copB : IsCoprime d B := EuclideanDomain.gcd_isUnit_iff.mp hu₂
  have hd_copAB : IsCoprime d (A * B) := hd_copA.mul_right hd_copB
  obtain ⟨u', v', huv'⟩ := hd_copAB
  have hd_dvd_one : d ∣ 1 := by
    rw [← huv']
    exact dvd_add (dvd_mul_left d u') (dvd_trans h1 (dvd_mul_left (A * B) v'))
  exact isUnit_of_dvd_one hd_dvd_one

omit [Fintype K] [CharP K 2] in
private lemma eq_of_monic_irred_dvd {P Q : K[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q)
    (hdvd : P ∣ Q) : P = Q := by
  obtain ⟨R, hR⟩ := hdvd
  rcases hQi.isUnit_or_isUnit hR with hPunit | hRunit
  · exact (hPi.not_isUnit hPunit).elim
  · exact eq_of_monic_of_associated hPm hQm ⟨hRunit.unit, by rw [hRunit.unit_spec, ← hR]⟩

/-- The positive divisor measure `ℳ_d(H) = 𝔼_{F ∈ polyBox K γ n} ∑_{L ∣ Y, deg L = n + d} H(L, Y / L)`
from `CP20-Q4 §7` (line 243), using the monic quotient `monicY γ F / L`. -/
def measureM (K : Type) [Field K] [Fintype K] [CharP K 2]
    (γ : K) (n d : ℕ) (H : K[X] → K[X] → ℝ) : ℝ :=
  (1 / (Fintype.card K : ℝ) ^ n) *
    ∑ F ∈ polyBox K γ n,
      ∑ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
        H L (monicY γ F / L)

lemma measureM_add (γ : K) (n d : ℕ) (H₁ H₂ : K[X] → K[X] → ℝ) :
    measureM K γ n d (fun L Q => H₁ L Q + H₂ L Q) =
      measureM K γ n d H₁ + measureM K γ n d H₂ := by
  unfold measureM
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun F _ => Finset.sum_add_distrib

lemma measureM_const_mul (γ : K) (n d : ℕ) (c : ℝ) (H : K[X] → K[X] → ℝ) :
    measureM K γ n d (fun L Q => c * H L Q) = c * measureM K γ n d H := by
  unfold measureM
  have h1 : ∀ F, ∑ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
      c * H L (monicY γ F / L) =
      c * ∑ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
        H L (monicY γ F / L) := fun F => (Finset.mul_sum _ _ _).symm
  simp_rw [h1, ← Finset.mul_sum]
  ring

lemma measureM_mono {γ : K} {n d : ℕ} {H₁ H₂ : K[X] → K[X] → ℝ}
    (h : ∀ F ∈ polyBox K γ n, ∀ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
      H₁ L (monicY γ F / L) ≤ H₂ L (monicY γ F / L)) :
    measureM K γ n d H₁ ≤ measureM K γ n d H₂ := by
  unfold measureM
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun F hF => Finset.sum_le_sum fun L hL => h F hF L hL

lemma measureM_congr {γ : K} {n d : ℕ} {H₁ H₂ : K[X] → K[X] → ℝ}
    (h : ∀ F ∈ polyBox K γ n, ∀ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
      H₁ L (monicY γ F / L) = H₂ L (monicY γ F / L)) :
    measureM K γ n d H₁ = measureM K γ n d H₂ := by
  unfold measureM
  congr 1
  refine Finset.sum_congr rfl fun F hF => Finset.sum_congr rfl fun L hL => h F hF L hL

/-- Exact divisor-switch identity for `measureM` (`CP20-Q4 §7`, line 250):
for coprime squarefree monic `A, B`,
`measureM K γ n d (1_{A ∣ L ∧ B ∣ Q}) = #{L' ∈ sqfMultiples K (A*B) (n+d+deg B) : sqrtMod L' ∈ polyBox K γ n} / q^n`. -/
theorem measureM_two_color_exact {γ : K} (hγ : γ ≠ 0) {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {A B : K[X]} (hAm : A.Monic) (hAsq : Squarefree A)
    (hBm : B.Monic) (hBsq : Squarefree B) (hcop : IsCoprime A B) :
    measureM K γ n d (fun L Q => if A ∣ L ∧ B ∣ Q then (1 : ℝ) else 0) =
      (((sqfMultiples K (A * B) (n + d + B.natDegree)).filter
        (fun L' => sqrtMod L' ∈ polyBox K γ n)).card : ℝ) / (Fintype.card K : ℝ) ^ n := by
  unfold measureM
  rw [one_div_mul_eq_div]
  congr 1
  -- For each `F ∈ polyBox K γ n`, switch `L ↦ L * B` via `two_color_divisor_switch_bijOn`.
  have hF_card : ∀ F ∈ polyBox K γ n,
      ((CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F ∧ A ∣ L ∧ B ∣ (monicY γ F / L))).card =
      ((sqfMultiples K (A * B) (n + d + B.natDegree)).filter (fun L' => L' ∣ (F ^ 2 + X))).card := by
    intro F hF
    obtain ⟨hYm, hYsq, _, hassoc⟩ := monicY_props hγ hn hF
    have hbij := two_color_divisor_switch_bijOn (n := n) (d := d) hYm hYsq hAm hAsq hBm hBsq hcop
    refine Finset.card_bij (fun L _ => L * B) ?_ ?_ ?_
    · intro L hL
      obtain ⟨hLmon, hLdvd, hAd, hBd⟩ := Finset.mem_filter.mp hL
      obtain ⟨hLm, hLdeg⟩ := CP20.Divisor.mem_monics.mp hLmon
      have hmemL : L ∈ TwoColorLeftSet (monicY γ F) A B n d := ⟨hLm, hLdvd, hLdeg, hAd, hBd⟩
      have hmemR := hbij.1 hmemL
      have hsqR : Squarefree (L * B) := hYsq.squarefree_of_dvd hmemR.2.1
      refine Finset.mem_filter.mpr ⟨mem_sqfMultiples.mpr ⟨hmemR.1, hmemR.2.2.1, hsqR, hmemR.2.2.2⟩,
        hassoc.dvd_iff_dvd_right.mp hmemR.2.1⟩
    · intro L₁ _ L₂ _ hEq
      exact mul_right_cancel₀ hBm.ne_zero hEq
    · intro L' hL'
      obtain ⟨hL'm, hL'dvd⟩ := Finset.mem_filter.mp hL'
      obtain ⟨hL'mon, hL'deg, _, hAB⟩ := mem_sqfMultiples.mp hL'm
      have hmemR : L' ∈ TwoColorRightSet (monicY γ F) A B n d :=
        ⟨hL'mon, hassoc.dvd_iff_dvd_right.mpr hL'dvd, hL'deg, hAB⟩
      obtain ⟨L, hmemL, hLB⟩ := hbij.2.2 hmemR
      refine ⟨L, Finset.mem_filter.mpr ⟨CP20.Divisor.mem_monics.mpr ⟨hmemL.1, hmemL.2.2.1⟩,
        hmemL.2.1, hmemL.2.2.2.1, hmemL.2.2.2.2⟩, hLB⟩
  have hsum_nat :
      (∑ F ∈ polyBox K γ n,
        ((CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F ∧ A ∣ L ∧ B ∣ (monicY γ F / L))).card) =
      ((sqfMultiples K (A * B) (n + d + B.natDegree)).filter
        (fun L' => sqrtMod L' ∈ polyBox K γ n)).card := by
    calc
      ∑ F ∈ polyBox K γ n,
          ((CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F ∧ A ∣ L ∧ B ∣ (monicY γ F / L))).card
          = ∑ F ∈ polyBox K γ n,
              ((sqfMultiples K (A * B) (n + d + B.natDegree)).filter (fun L' => L' ∣ (F ^ 2 + X))).card :=
            Finset.sum_congr rfl hF_card
      _ = ∑ F ∈ polyBox K γ n,
            ∑ L' ∈ sqfMultiples K (A * B) (n + d + B.natDegree),
              if L' ∣ (F ^ 2 + X) then 1 else 0 := by
            refine Finset.sum_congr rfl fun F _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ L' ∈ sqfMultiples K (A * B) (n + d + B.natDegree),
            ((polyBox K γ n).filter (fun F => L' ∣ (F ^ 2 + X))).card := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun L' _ => ?_
            rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ L' ∈ sqfMultiples K (A * B) (n + d + B.natDegree),
            if sqrtMod L' ∈ polyBox K γ n then 1 else 0 := by
            refine Finset.sum_congr rfl fun L' hL' => ?_
            obtain ⟨hL'm, hL'd, hL'sq, _⟩ := mem_sqfMultiples.mp hL'
            exact card_polyBox_large_divisor hγ (by omega : 1 ≤ d + B.natDegree) hL'm hL'sq
              (by rw [hL'd]; omega)
      _ = ((sqfMultiples K (A * B) (n + d + B.natDegree)).filter
            (fun L' => sqrtMod L' ∈ polyBox K γ n)).card := by
            rw [Finset.sum_boole, Nat.cast_id]
  rw [← hsum_nat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]

/-- **Equation (19) (`two_color_moment_eq19`)**:
for coprime squarefree monic `A, B` with `deg A + deg B ≤ 3 * Z` and `1 ≤ d ≤ 2 * W`,
`|measureM K γ n d (1_{A ∣ L ∧ B ∣ Q}) - sqfDensity K (A * B)| ≤
  C₈ * q^(2 W - n/100) + 3^(3 Z) * q^(-n/2)`. -/
theorem two_color_moment_eq19 {C₈ : ℝ} (hC₈ : 0 < C₈) {γ : K} (hγ : γ ≠ 0)
    {n d W Z : ℕ} (hn : 1 ≤ n) (hd1 : 1 ≤ d) (hd2W : d ≤ 2 * W)
    {A B : K[X]} (hAm : A.Monic) (hAsq : Squarefree A)
    (hBm : B.Monic) (hBsq : Squarefree B) (hcop : IsCoprime A B)
    (hdegAB : A.natDegree + B.natDegree ≤ 3 * Z)
    (hunif :
      |(((sqfMultiples K (A * B) (n + (d + B.natDegree))).filter
          (fun L' => sqrtMod L' ∈ polyBox K γ n)).card : ℝ) / (Fintype.card K : ℝ) ^ n -
        ((sqfMultiples K (A * B) (n + (d + B.natDegree))).card : ℝ) /
          (Fintype.card K : ℝ) ^ (n + (d + B.natDegree))| ≤
      C₈ * (Fintype.card K : ℝ) ^ (-((A * B).natDegree : ℝ) + ((d + B.natDegree : ℕ) : ℝ) - (n : ℝ) / 100)) :
    |measureM K γ n d (fun L Q => if A ∣ L ∧ B ∣ Q then (1 : ℝ) else 0) - sqfDensity K (A * B)| ≤
      C₈ * (Fintype.card K : ℝ) ^ (2 * (W : ℝ) - (n : ℝ) / 100) +
        (3 : ℝ) ^ (3 * Z) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 2) := by
  have hq1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.card_pos (α := K))
  have hABm : (A * B).Monic := hAm.mul hBm
  have hABsq : Squarefree (A * B) := squarefree_mul_of_coprime hAsq hBsq hcop
  have hABd : (A * B).natDegree = A.natDegree + B.natDegree :=
    natDegree_mul hAm.ne_zero hBm.ne_zero
  rw [measureM_two_color_exact hγ hn hd1 hAm hAsq hBm hBsq hcop]
  have hassoc_idx : n + d + B.natDegree = n + (d + B.natDegree) := by omega
  rw [hassoc_idx]
  have happrox := card_sqfMultiples_approx K hABm hABsq (n + (d + B.natDegree))
  change |((sqfMultiples K (A * B) (n + (d + B.natDegree))).card : ℝ) /
      (Fintype.card K : ℝ) ^ (n + (d + B.natDegree)) - sqfDensity K (A * B)| ≤ _ at happrox
  have htri := abs_sub_le
    ((((sqfMultiples K (A * B) (n + (d + B.natDegree))).filter
      (fun L' => sqrtMod L' ∈ polyBox K γ n)).card : ℝ) / (Fintype.card K : ℝ) ^ n)
    (((sqfMultiples K (A * B) (n + (d + B.natDegree))).card : ℝ) /
      (Fintype.card K : ℝ) ^ (n + (d + B.natDegree)))
    (sqfDensity K (A * B))
  have hterm1 :
      C₈ * (Fintype.card K : ℝ) ^ (-((A * B).natDegree : ℝ) + ((d + B.natDegree : ℕ) : ℝ) - (n : ℝ) / 100) ≤
      C₈ * (Fintype.card K : ℝ) ^ (2 * (W : ℝ) - (n : ℝ) / 100) := by
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_) hC₈.le
    rw [hABd]
    push_cast
    have hd2W_r : (d : ℝ) ≤ 2 * (W : ℝ) := by exact_mod_cast hd2W
    have hA_nn : (0 : ℝ) ≤ (A.natDegree : ℝ) := Nat.cast_nonneg _
    linarith
  have hterm2 :
      (3 : ℝ) ^ (A * B).natDegree * (Fintype.card K : ℝ) ^ (-((n + (d + B.natDegree) : ℕ) : ℝ) / 2) ≤
      (3 : ℝ) ^ (3 * Z) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 2) := by
    refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
      (Real.rpow_le_rpow_of_exponent_le hq1 ?_) (by positivity) (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) B.natDegree]
  linarith

omit [CharP K 2] in
lemma sqfDensity_mul_prime {R P : K[X]} (hRm : R.Monic) (hPm : P.Monic)
    (hPi : Irreducible P) (hndvd : ¬ P ∣ R) :
    sqfDensity K (R * P) = sqfDensity K R * (1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) := by
  have hcop : IsCoprime R P := (hPi.coprime_iff_not_dvd.mpr hndvd).symm
  have hpr : CP20.Divisor.primes (R * P) = insert P (CP20.Divisor.primes R) := by
    unfold CP20.Divisor.primes
    rw [normalizedFactors_mul hRm.ne_zero hPm.ne_zero, normalizedFactors_irreducible hPi,
      hPm.normalize_eq_self, Multiset.toFinset_add, Multiset.toFinset_singleton]
    ext Q; simp
  have hPnot : P ∉ CP20.Divisor.primes R := by
    intro hmem
    exact hndvd ((CP20.Divisor.mem_primes hRm.ne_zero).mp hmem).2.2
  unfold sqfDensity
  rw [hpr, Finset.prod_insert hPnot]
  ring

/-- Inductive product approximation lemma for the two-colour sieve:
for any finite set `U` of distinct monic irreducibles, any functions `α, β, γ' : K[X] → ℝ`
with `|α P| + |β P| + |γ' P| ≤ M`, and any coprime squarefree monic `(A₀, B₀)` disjoint from `U`,
replacing every local `(1_{P ∣ L}, 1_{P ∣ Q})` by its independent model probability `1 / (q^(deg P) + 1)`
incurs error at most `M ^ U.card * err`. -/
theorem two_color_product_approx {γ : K} {n d : ℕ}
    (U : Finset K[X]) (hU : ∀ P ∈ U, P.Monic ∧ Irreducible P)
    (α β γ' : K[X] → ℝ) {M err : ℝ} (hM : 0 ≤ M) (herr : 0 ≤ err)
    (hcoef : ∀ P ∈ U, |α P| + |β P| + |γ' P| ≤ M) :
    ∀ (A₀ B₀ : K[X]), A₀.Monic → Squarefree A₀ → B₀.Monic → Squarefree B₀ →
      IsCoprime A₀ B₀ → (∀ P ∈ U, ¬ P ∣ A₀ ∧ ¬ P ∣ B₀) →
      (∀ (SA SB : Finset K[X]), SA ⊆ U → SB ⊆ U → Disjoint SA SB →
        |measureM K γ n d (fun L Q =>
            if (A₀ * CP20.Divisor.block SA) ∣ L ∧ (B₀ * CP20.Divisor.block SB) ∣ Q then (1 : ℝ) else 0) -
          sqfDensity K ((A₀ * CP20.Divisor.block SA) * (B₀ * CP20.Divisor.block SB))| ≤ err) →
      |measureM K γ n d (fun L Q =>
          (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) *
            ∏ P ∈ U, (α P * (if P ∣ L then (1 : ℝ) else 0) +
              β P * (if P ∣ Q then (1 : ℝ) else 0) + γ' P)) -
        sqfDensity K (A₀ * B₀) *
          ∏ P ∈ U, ((α P + β P) / ((Fintype.card K : ℝ) ^ P.natDegree + 1) + γ' P)| ≤
      M ^ U.card * err := by
  induction U using Finset.induction_on with
  | empty =>
    intro A₀ B₀ _ _ _ _ _ _ hmom
    have h0 := hmom ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _)
    simp only [CP20.Divisor.block, Finset.prod_empty, mul_one, Finset.card_empty, pow_zero, one_mul] at h0 ⊢
    exact h0
  | @insert P U' hPnot ih =>
    intro A₀ B₀ hA₀m hA₀sq hB₀m hB₀sq hcop₀ hdisj₀ hmom
    have hU' : ∀ Q ∈ U', Q.Monic ∧ Irreducible Q := fun Q hQ => hU Q (Finset.mem_insert_of_mem hQ)
    have hcoef' : ∀ Q ∈ U', |α Q| + |β Q| + |γ' Q| ≤ M := fun Q hQ => hcoef Q (Finset.mem_insert_of_mem hQ)
    have hPm := (hU P (Finset.mem_insert_self P U')).1
    have hPi := (hU P (Finset.mem_insert_self P U')).2
    have hPndA := (hdisj₀ P (Finset.mem_insert_self P U')).1
    have hPndB := (hdisj₀ P (Finset.mem_insert_self P U')).2
    have hcopPA₀ : IsCoprime P A₀ := hPi.coprime_iff_not_dvd.mpr hPndA
    have hcopPB₀ : IsCoprime P B₀ := hPi.coprime_iff_not_dvd.mpr hPndB
    have hPnot_in_U' : ∀ Q ∈ U', ¬ Q ∣ P := by
      intro Q hQU' hQP
      have hEq : Q = P := eq_of_monic_irred_dvd (hU' Q hQU').1 (hU' Q hQU').2 hPm hPi hQP
      exact hPnot (hEq ▸ hQU')
    -- Pointwise split of the `P` factor using `IsCoprime A₀ P` and `IsCoprime B₀ P`
    have hsplit_M :
        measureM K γ n d (fun L Q =>
          (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) *
            ∏ R ∈ insert P U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
              β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R)) =
        α P * measureM K γ n d (fun L Q =>
          (if (A₀ * P) ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) *
            ∏ R ∈ U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
              β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R)) +
        β P * measureM K γ n d (fun L Q =>
          (if A₀ ∣ L ∧ (B₀ * P) ∣ Q then (1 : ℝ) else 0) *
            ∏ R ∈ U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
              β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R)) +
        γ' P * measureM K γ n d (fun L Q =>
          (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) *
            ∏ R ∈ U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
              β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R)) := by
      rw [← measureM_const_mul, ← measureM_const_mul, ← measureM_const_mul,
        ← measureM_add, ← measureM_add]
      refine measureM_congr fun F _ L _ => ?_
      rw [Finset.prod_insert hPnot]
      have hAP : (A₀ * P) ∣ L ↔ A₀ ∣ L ∧ P ∣ L := by
        constructor
        · intro h; exact ⟨dvd_trans (dvd_mul_right A₀ P) h, dvd_trans (dvd_mul_left P A₀) h⟩
        · rintro ⟨h1, h2⟩; exact hcopPA₀.symm.mul_dvd h1 h2
      have hBP : (B₀ * P) ∣ (monicY γ F / L) ↔ B₀ ∣ (monicY γ F / L) ∧ P ∣ (monicY γ F / L) := by
        constructor
        · intro h; exact ⟨dvd_trans (dvd_mul_right B₀ P) h, dvd_trans (dvd_mul_left P B₀) h⟩
        · rintro ⟨h1, h2⟩; exact hcopPB₀.symm.mul_dvd h1 h2
      rw [hAP, hBP]
      by_cases hA : A₀ ∣ L <;> by_cases hB : B₀ ∣ (monicY γ F / L) <;>
        by_cases hPL : P ∣ L <;> by_cases hPQ : P ∣ (monicY γ F / L) <;>
        simp [hA, hB, hPL, hPQ] <;> ring
    -- Apply IH to `(A₀ * P, B₀)`, `(A₀, B₀ * P)`, and `(A₀, B₀)`.
    have hPndAB : ¬ P ∣ A₀ * B₀ := fun h =>
      (hPi.prime.dvd_mul.mp h).elim hPndA hPndB
    have hihA := ih hU' hcoef' (A₀ * P) B₀ (hA₀m.mul hPm)
      (squarefree_mul_of_coprime hA₀sq hPi.squarefree hcopPA₀.symm)
      hB₀m hB₀sq (hcop₀.mul_left hcopPB₀)
      (fun Q hQU' => ⟨fun h => ((hU' Q hQU').2.prime.dvd_mul.mp h).elim
        (hdisj₀ Q (Finset.mem_insert_of_mem hQU')).1 (hPnot_in_U' Q hQU'),
        (hdisj₀ Q (Finset.mem_insert_of_mem hQU')).2⟩)
      (fun SA SB hSA hSB hdisj => by
        have hPnotSA : P ∉ SA := fun h => hPnot (hSA h)
        have hPnotSB : P ∉ SB := fun h => hPnot (hSB h)
        have hblk : A₀ * P * CP20.Divisor.block SA = A₀ * CP20.Divisor.block (insert P SA) := by
          unfold CP20.Divisor.block; rw [Finset.prod_insert hPnotSA]; ring
        rw [hblk]
        exact hmom (insert P SA) SB
          (Finset.insert_subset_insert P hSA) (hSB.trans (Finset.subset_insert P U'))
          (Finset.disjoint_insert_left.mpr ⟨hPnotSB, hdisj⟩))
    have hihB := ih hU' hcoef' A₀ (B₀ * P) hA₀m hA₀sq (hB₀m.mul hPm)
      (squarefree_mul_of_coprime hB₀sq hPi.squarefree hcopPB₀.symm)
      (hcop₀.mul_right hcopPA₀.symm)
      (fun Q hQU' => ⟨(hdisj₀ Q (Finset.mem_insert_of_mem hQU')).1,
        fun h => ((hU' Q hQU').2.prime.dvd_mul.mp h).elim
          (hdisj₀ Q (Finset.mem_insert_of_mem hQU')).2 (hPnot_in_U' Q hQU')⟩)
      (fun SA SB hSA hSB hdisj => by
        have hPnotSA : P ∉ SA := fun h => hPnot (hSA h)
        have hPnotSB : P ∉ SB := fun h => hPnot (hSB h)
        have hblk : B₀ * P * CP20.Divisor.block SB = B₀ * CP20.Divisor.block (insert P SB) := by
          unfold CP20.Divisor.block; rw [Finset.prod_insert hPnotSB]; ring
        rw [hblk]
        exact hmom SA (insert P SB)
          (hSA.trans (Finset.subset_insert P U')) (Finset.insert_subset_insert P hSB)
          (Finset.disjoint_insert_right.mpr ⟨hPnotSA, hdisj⟩))
    have hih0 := ih hU' hcoef' A₀ B₀ hA₀m hA₀sq hB₀m hB₀sq hcop₀
      (fun Q hQU' => hdisj₀ Q (Finset.mem_insert_of_mem hQU'))
      (fun SA SB hSA hSB hdisj => hmom SA SB
        (hSA.trans (Finset.subset_insert P U')) (hSB.trans (Finset.subset_insert P U')) hdisj)
    have hdensA : sqfDensity K (A₀ * P * B₀) =
        sqfDensity K (A₀ * B₀) * (1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) := by
      rw [show A₀ * P * B₀ = (A₀ * B₀) * P by ring]
      exact sqfDensity_mul_prime (hA₀m.mul hB₀m) hPm hPi hPndAB
    have hdensB : sqfDensity K (A₀ * (B₀ * P)) =
        sqfDensity K (A₀ * B₀) * (1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) := by
      rw [show A₀ * (B₀ * P) = (A₀ * B₀) * P by ring]
      exact sqfDensity_mul_prime (hA₀m.mul hB₀m) hPm hPi hPndAB
    have hsplit_mod :
        sqfDensity K (A₀ * B₀) *
          ∏ R ∈ insert P U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R) =
        α P * (sqfDensity K (A₀ * P * B₀) *
          ∏ R ∈ U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R)) +
        β P * (sqfDensity K (A₀ * (B₀ * P)) *
          ∏ R ∈ U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R)) +
        γ' P * (sqfDensity K (A₀ * B₀) *
          ∏ R ∈ U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R)) := by
      rw [Finset.prod_insert hPnot, hdensA, hdensB]
      ring
    rw [hsplit_M, hsplit_mod, Finset.card_insert_of_notMem hPnot, pow_succ']
    set MA := measureM K γ n d (fun L Q =>
      (if (A₀ * P) ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) *
        ∏ R ∈ U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
          β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R))
    set MB := measureM K γ n d (fun L Q =>
      (if A₀ ∣ L ∧ (B₀ * P) ∣ Q then (1 : ℝ) else 0) *
        ∏ R ∈ U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
          β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R))
    set M0 := measureM K γ n d (fun L Q =>
      (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) *
        ∏ R ∈ U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
          β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R))
    set DA := sqfDensity K (A₀ * P * B₀) *
      ∏ R ∈ U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R)
    set DB := sqfDensity K (A₀ * (B₀ * P)) *
      ∏ R ∈ U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R)
    set D0 := sqfDensity K (A₀ * B₀) *
      ∏ R ∈ U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R)
    have hrew : (α P * MA + β P * MB + γ' P * M0) - (α P * DA + β P * DB + γ' P * D0) =
        α P * (MA - DA) + β P * (MB - DB) + γ' P * (M0 - D0) := by ring
    rw [hrew]
    have htri1 := abs_add_le (α P * (MA - DA) + β P * (MB - DB)) (γ' P * (M0 - D0))
    have htri2 := abs_add_le (α P * (MA - DA)) (β P * (MB - DB))
    rw [abs_mul (γ' P)] at htri1
    rw [abs_mul (α P), abs_mul (β P)] at htri2
    have hbound1 : |α P| * |MA - DA| ≤ |α P| * (M ^ U'.card * err) :=
      mul_le_mul_of_nonneg_left hihA (abs_nonneg _)
    have hbound2 : |β P| * |MB - DB| ≤ |β P| * (M ^ U'.card * err) :=
      mul_le_mul_of_nonneg_left hihB (abs_nonneg _)
    have hbound3 : |γ' P| * |M0 - D0| ≤ |γ' P| * (M ^ U'.card * err) :=
      mul_le_mul_of_nonneg_left hih0 (abs_nonneg _)
    have hcoefP := hcoef P (Finset.mem_insert_self P U')
    have hfin : (|α P| + |β P| + |γ' P|) * (M ^ U'.card * err) ≤ M * (M ^ U'.card * err) :=
      mul_le_mul_of_nonneg_right hcoefP (mul_nonneg (pow_nonneg hM _) herr)
    linarith

/-- Unified two-colour upper sieve for a fixed atom `(A₀, B₀)`, low-band primes `I_low'`,
and upper-band primes `I_up` (disjoint from `I_low'` and from `A₀ * B₀`):
gives `measureM (1_{A₀ ∣ L ∧ B₀ ∣ Q} * 1_{no event in I_low' ∪ I_up}) ≤
  sqfDensity K (A₀ * B₀) / sieveB0 p D + (2 * q^Z)^2 * 3^(4 Z) * err`. -/
theorem two_color_sieve_fixed_atom {γ : K} (hγ : γ ≠ 0) {n d Z : ℕ} (hn : 1 ≤ n)
    (I_low' I_up : Finset K[X])
    (hI_low : ∀ P ∈ I_low', P.Monic ∧ Irreducible P)
    (hI_up : ∀ P ∈ I_up, P.Monic ∧ Irreducible P)
    (_hdisj_bands : Disjoint I_low' I_up)
    (A₀ B₀ : K[X]) (hA₀m : A₀.Monic) (hA₀sq : Squarefree A₀)
    (hB₀m : B₀.Monic) (hB₀sq : Squarefree B₀) (hcop₀ : IsCoprime A₀ B₀)
    (hdisj₀ : ∀ P ∈ I_low' ∪ I_up, ¬ P ∣ A₀ ∧ ¬ P ∣ B₀)
    {err : ℝ} (herr : 0 ≤ err)
    (hmom : ∀ (SA SB : Finset K[X]), SA ⊆ I_low' ∪ I_up → SB ⊆ I_low' ∪ I_up →
      Disjoint SA SB → CP20.Divisor.weight SA + CP20.Divisor.weight SB ≤ 2 * Z →
      |measureM K γ n d (fun L Q =>
          if (A₀ * CP20.Divisor.block SA) ∣ L ∧ (B₀ * CP20.Divisor.block SB) ∣ Q then (1 : ℝ) else 0) -
        sqfDensity K ((A₀ * CP20.Divisor.block SA) * (B₀ * CP20.Divisor.block SB))| ≤ err) :
    let I := I_low' ∪ I_up
    let X : K[X] → (K[X] × K[X]) → ℝ := fun P p =>
      if P ∈ I_low' then (if P ∣ p.1 then 1 else 0) + (if P ∣ p.2 then 1 else 0)
      else (if P ∣ p.1 then 1 else 0)
    let p : K[X] → ℝ := fun P =>
      if P ∈ I_low' then twoColorProb (Fintype.card K) P.natDegree
      else 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)
    let D : Finset (Finset K[X]) := I.powerset.filter (fun R => CP20.Divisor.weight R ≤ Z)
    measureM K γ n d (fun L Q =>
      (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) * (if ∀ P ∈ I, X P (L, Q) = 0 then (1 : ℝ) else 0)) ≤
      sqfDensity K (A₀ * B₀) / sieveB0 p D +
        (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err := by
  intro I X p D
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast (show 0 < Fintype.card K by omega)
  have hI_props : ∀ P ∈ I, P.Monic ∧ Irreducible P := by
    intro P hP
    rcases Finset.mem_union.mp hP with h1 | h2
    · exact hI_low P h1
    · exact hI_up P h2
  have hI_deg1 : ∀ P ∈ I, 1 ≤ P.natDegree := by
    intro P hP
    have ⟨hPm, hPi⟩ := hI_props P hP
    by_contra h0
    have hz : P.natDegree = 0 := by omega
    exact hPi.not_isUnit (by rw [hPm.natDegree_eq_zero.mp hz]; exact isUnit_one)
  have hp_bounds : ∀ P ∈ I, 0 < p P ∧ p P ≤ 2 / 3 := by
    intro P hP
    have hd1 := hI_deg1 P hP
    have htc := (two_color_prob_bounds hq hd1).1
    dsimp only [p]
    split_ifs
    · exact htc
    · unfold twoColorProb at htc
      have hhalf : 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1) ≤
          2 / ((Fintype.card K : ℝ) ^ P.natDegree + 1) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact ⟨by positivity, le_trans hhalf htc.2⟩
  have hp_open : ∀ P ∈ I, 0 < p P ∧ p P < 1 := fun P hP =>
    ⟨(hp_bounds P hP).1, lt_of_le_of_lt (hp_bounds P hP).2 (by norm_num)⟩
  have hD_sub : D ⊆ I.powerset := Finset.filter_subset _ _
  have hD_empty : ∅ ∈ D := Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset I, by simp [CP20.Divisor.weight]⟩
  have hD_ne : D.Nonempty := ⟨∅, hD_empty⟩
  have hB0_ge1 : 1 ≤ sieveB0 p D := by
    unfold sieveB0
    have hnonneg : ∀ R ∈ D, 0 ≤ (sieveB p R) ^ 2 / sieveV p R := fun R hR =>
      div_nonneg (sq_nonneg _) (sieveV_pos (Finset.mem_powerset.mp (hD_sub hR)) hp_open).le
    have hsingle := Finset.single_le_sum hnonneg hD_empty
    simpa [sieveB, sieveV] using hsingle
  have hB0_pos : 0 < sieveB0 p D := by linarith
  -- Step 1: Pointwise sieve upper bound `1_{∀ P ∈ I, X P = 0} ≤ sieveWeight X p D`
  have hstep1 :
      measureM K γ n d (fun L Q =>
        (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) * (if ∀ P ∈ I, X P (L, Q) = 0 then (1 : ℝ) else 0)) ≤
      measureM K γ n d (fun L Q =>
        (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) * sieveWeight X p D (L, Q)) := by
    refine measureM_mono fun F _ L _ => ?_
    refine mul_le_mul_of_nonneg_left (sieve_indicator_le_sq hD_sub hD_ne hp_open (L, monicY γ F / L)) ?_
    split_ifs <;> norm_num
  -- Step 2: Expand `sieveWeight X p D` into double sum over `R₁, R₂ ∈ D`
  have hexpand :
      measureM K γ n d (fun L Q =>
        (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) * sieveWeight X p D (L, Q)) =
      (1 / (sieveB0 p D) ^ 2) *
        ∑ R₁ ∈ D, ∑ R₂ ∈ D,
          (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
            measureM K γ n d (fun L Q =>
              (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) *
                (sieveZ X p R₁ (L, Q) * sieveZ X p R₂ (L, Q))) := by
    unfold measureM sieveWeight
    have hinner : ∀ F,
        ∑ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
          (if A₀ ∣ L ∧ B₀ ∣ (monicY γ F / L) then (1 : ℝ) else 0) *
            ((∑ R ∈ D, (sieveB p R / sieveV p R) * sieveZ X p R (L, monicY γ F / L)) / sieveB0 p D) ^ 2 =
        (1 / (sieveB0 p D) ^ 2) *
          ∑ R₁ ∈ D, ∑ R₂ ∈ D,
            (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
              ∑ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
                (if A₀ ∣ L ∧ B₀ ∣ (monicY γ F / L) then (1 : ℝ) else 0) *
                  (sieveZ X p R₁ (L, monicY γ F / L) * sieveZ X p R₂ (L, monicY γ F / L)) := by
      intro F
      have h1 : ∀ L,
          (if A₀ ∣ L ∧ B₀ ∣ (monicY γ F / L) then (1 : ℝ) else 0) *
            ((∑ R ∈ D, (sieveB p R / sieveV p R) * sieveZ X p R (L, monicY γ F / L)) / sieveB0 p D) ^ 2 =
          (1 / (sieveB0 p D) ^ 2) *
            ∑ R₁ ∈ D, ∑ R₂ ∈ D,
              (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
                ((if A₀ ∣ L ∧ B₀ ∣ (monicY γ F / L) then (1 : ℝ) else 0) *
                  (sieveZ X p R₁ (L, monicY γ F / L) * sieveZ X p R₂ (L, monicY γ F / L))) := by
        intro L
        rw [div_pow, sq (∑ R ∈ D, _)]
        calc
          (if A₀ ∣ L ∧ B₀ ∣ (monicY γ F / L) then (1 : ℝ) else 0) *
              ((∑ R ∈ D, sieveB p R / sieveV p R * sieveZ X p R (L, monicY γ F / L)) *
                (∑ R ∈ D, sieveB p R / sieveV p R * sieveZ X p R (L, monicY γ F / L)) /
                sieveB0 p D ^ 2)
              = (1 / sieveB0 p D ^ 2) *
                  ((if A₀ ∣ L ∧ B₀ ∣ (monicY γ F / L) then (1 : ℝ) else 0) *
                    ((∑ R ∈ D, sieveB p R / sieveV p R * sieveZ X p R (L, monicY γ F / L)) *
                      (∑ R ∈ D, sieveB p R / sieveV p R * sieveZ X p R (L, monicY γ F / L)))) := by ring
          _ = (1 / sieveB0 p D ^ 2) *
                ∑ R₁ ∈ D, ∑ R₂ ∈ D,
                  sieveB p R₁ / sieveV p R₁ * (sieveB p R₂ / sieveV p R₂) *
                    ((if A₀ ∣ L ∧ B₀ ∣ (monicY γ F / L) then (1 : ℝ) else 0) *
                      (sieveZ X p R₁ (L, monicY γ F / L) * sieveZ X p R₂ (L, monicY γ F / L))) := by
                congr 1
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun R₁ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun R₂ _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun R₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun R₂ _ => ?_
      rw [← Finset.mul_sum]
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hcomm2 :
        ∑ R₁ ∈ D, ∑ F ∈ polyBox K γ n, ∑ R₂ ∈ D,
          (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
            ∑ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
              (if A₀ ∣ L ∧ B₀ ∣ (monicY γ F / L) then (1 : ℝ) else 0) *
                (sieveZ X p R₁ (L, monicY γ F / L) * sieveZ X p R₂ (L, monicY γ F / L)) =
        ∑ R₁ ∈ D, ∑ R₂ ∈ D,
          (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
            ∑ F ∈ polyBox K γ n,
              ∑ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
                (if A₀ ∣ L ∧ B₀ ∣ (monicY γ F / L) then (1 : ℝ) else 0) *
                  (sieveZ X p R₁ (L, monicY γ F / L) * sieveZ X p R₂ (L, monicY γ F / L)) := by
      refine Finset.sum_congr rfl fun R₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun R₂ _ => (Finset.mul_sum _ _ _).symm
    rw [hcomm2]
    have hpull :
        (1 / (Fintype.card K : ℝ) ^ n) * ((1 / (sieveB0 p D) ^ 2) *
          ∑ R₁ ∈ D, ∑ R₂ ∈ D,
            (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
              ∑ F ∈ polyBox K γ n,
                ∑ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
                  (if A₀ ∣ L ∧ B₀ ∣ (monicY γ F / L) then (1 : ℝ) else 0) *
                    (sieveZ X p R₁ (L, monicY γ F / L) * sieveZ X p R₂ (L, monicY γ F / L))) =
        (1 / (sieveB0 p D) ^ 2) *
          ∑ R₁ ∈ D, ∑ R₂ ∈ D,
            (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
              ((1 / (Fintype.card K : ℝ) ^ n) *
                ∑ F ∈ polyBox K γ n,
                  ∑ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
                    (if A₀ ∣ L ∧ B₀ ∣ (monicY γ F / L) then (1 : ℝ) else 0) *
                      (sieveZ X p R₁ (L, monicY γ F / L) * sieveZ X p R₂ (L, monicY γ F / L))) := by
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun R₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun R₂ _ => by ring
    exact hpull
  -- Step 3: For each pair `(R₁, R₂) ∈ D × D`, approximate `measureM (1_{A₀,B₀} * Z_{R₁} * Z_{R₂})`
  have hpair_approx : ∀ R₁ ∈ D, ∀ R₂ ∈ D,
      |measureM K γ n d (fun L Q =>
          (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) *
            (sieveZ X p R₁ (L, Q) * sieveZ X p R₂ (L, Q))) -
        sqfDensity K (A₀ * B₀) * (if R₁ = R₂ then sieveV p R₁ else 0)| ≤
      (3 : ℝ) ^ (2 * Z) * err := by
    intro R₁ hR₁ R₂ hR₂
    have hR₁I : R₁ ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hR₁).1
    have hR₂I : R₂ ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hR₂).1
    have hwt₁ : CP20.Divisor.weight R₁ ≤ Z := (Finset.mem_filter.mp hR₁).2
    have hwt₂ : CP20.Divisor.weight R₂ ≤ Z := (Finset.mem_filter.mp hR₂).2
    set U := R₁ ∪ R₂
    have hUI : U ⊆ I := Finset.union_subset hR₁I hR₂I
    have hUwt : CP20.Divisor.weight U ≤ 2 * Z := by
      unfold U CP20.Divisor.weight at hwt₁ hwt₂ ⊢
      have h := Finset.sum_union_inter (s₁ := R₁) (s₂ := R₂) (f := Polynomial.natDegree)
      omega
    have hUcard : U.card ≤ 2 * Z := by
      have h1 : U.card ≤ CP20.Divisor.weight U := by
        unfold CP20.Divisor.weight
        calc
          U.card = ∑ _P ∈ U, 1 := by simp
          _ ≤ ∑ P ∈ U, P.natDegree := Finset.sum_le_sum fun P hP => hI_deg1 P (hUI hP)
      omega
    -- Define the linear-in-`(1_{P∣L}, 1_{P∣Q})` coefficients on `U`
    let α : K[X] → ℝ := fun P =>
      if P ∈ R₁ ∧ P ∈ R₂ then 1 - 2 * p P else 1
    let β : K[X] → ℝ := fun P =>
      if P ∈ I_low' then (if P ∈ R₁ ∧ P ∈ R₂ then 1 - 2 * p P else 1) else 0
    let γ' : K[X] → ℝ := fun P =>
      if P ∈ R₁ ∧ P ∈ R₂ then (p P) ^ 2 else -p P
    -- Verify pointwise equality on squarefree `L * Q = monicY γ F`
    have hM_eq :
        measureM K γ n d (fun L Q =>
          (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) *
            (sieveZ X p R₁ (L, Q) * sieveZ X p R₂ (L, Q))) =
        measureM K γ n d (fun L Q =>
          (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) *
            ∏ P ∈ U, (α P * (if P ∣ L then (1 : ℝ) else 0) +
              β P * (if P ∣ Q then (1 : ℝ) else 0) + γ' P)) := by
      refine measureM_congr fun F hF L hL => ?_
      congr 1
      obtain ⟨_, hYsq, _, _⟩ := monicY_props hγ hn hF
      obtain ⟨hLm, hLdvd⟩ := Finset.mem_filter.mp hL
      have hLmon : L.Monic := (CP20.Divisor.mem_monics.mp hLm).1
      have hmulLQ : L * (monicY γ F / L) = monicY γ F :=
        EuclideanDomain.mul_div_cancel' hLmon.ne_zero hLdvd
      have hdisj_PQ : ∀ P ∈ U, ¬ (P ∣ L ∧ P ∣ (monicY γ F / L)) := by
        intro P hPU ⟨hPL, hPQ⟩
        have hPi := (hI_props P (hUI hPU)).2
        have hsq : P * P ∣ monicY γ F := hmulLQ ▸ mul_dvd_mul hPL hPQ
        exact hPi.not_isUnit (hYsq P hsq)
      -- Rewrite `sieveZ X p R₁` and `sieveZ X p R₂` as products over `U`
      have hZ1 : sieveZ X p R₁ (L, monicY γ F / L) =
          ∏ P ∈ U, (if P ∈ R₁ then X P (L, monicY γ F / L) - p P else 1) := by
        unfold sieveZ
        rw [← Finset.prod_sdiff (Finset.subset_union_left (s₁ := R₁) (s₂ := R₂))]
        have h1 : ∏ P ∈ U \ R₁, (if P ∈ R₁ then X P (L, monicY γ F / L) - p P else 1) = 1 :=
          Finset.prod_eq_one fun P hP => by simp [(Finset.mem_sdiff.mp hP).2]
        rw [h1, one_mul]
        exact Finset.prod_congr rfl fun P hP => by simp [hP]
      have hZ2 : sieveZ X p R₂ (L, monicY γ F / L) =
          ∏ P ∈ U, (if P ∈ R₂ then X P (L, monicY γ F / L) - p P else 1) := by
        unfold sieveZ
        rw [← Finset.prod_sdiff (Finset.subset_union_right (s₁ := R₁) (s₂ := R₂))]
        have h1 : ∏ P ∈ U \ R₂, (if P ∈ R₂ then X P (L, monicY γ F / L) - p P else 1) = 1 :=
          Finset.prod_eq_one fun P hP => by simp [(Finset.mem_sdiff.mp hP).2]
        rw [h1, one_mul]
        exact Finset.prod_congr rfl fun P hP => by simp [hP]
      rw [hZ1, hZ2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun P hPU => ?_
      have hnotboth := hdisj_PQ P hPU
      have hmemU : P ∈ R₁ ∨ P ∈ R₂ := Finset.mem_union.mp hPU
      dsimp only [α, β, γ', X]
      by_cases h1 : P ∈ R₁ <;> by_cases h2 : P ∈ R₂ <;> by_cases hlow : P ∈ I_low' <;>
        by_cases hPL : P ∣ L <;> by_cases hPQ : P ∣ (monicY γ F / L)
      all_goals first | exact (hnotboth ⟨hPL, hPQ⟩).elim | (simp [h1, h2, hlow, hPL, hPQ] at hmemU ⊢; try ring)
    -- Verify the model product equals `if R₁ = R₂ then sieveV p R₁ else 0`
    have hmod_eq :
        ∏ P ∈ U, ((α P + β P) / ((Fintype.card K : ℝ) ^ P.natDegree + 1) + γ' P) =
          if R₁ = R₂ then sieveV p R₁ else 0 := by
      have hfactor_val : ∀ P ∈ U,
          (α P + β P) / ((Fintype.card K : ℝ) ^ P.natDegree + 1) + γ' P =
            if P ∈ R₁ ∧ P ∈ R₂ then p P * (1 - p P) else 0 := by
        intro P hPU
        dsimp only [α, β, γ', p, twoColorProb]
        by_cases hboth : P ∈ R₁ ∧ P ∈ R₂ <;> by_cases hlow : P ∈ I_low' <;>
          simp only [hboth, and_self, hlow, ↓reduceIte] <;> ring
      rw [Finset.prod_congr rfl hfactor_val]
      by_cases heq : R₁ = R₂
      · subst heq
        have hUeq : U = R₁ := Finset.union_idempotent R₁
        simp only [↓reduceIte, hUeq, sieveV]
        refine Finset.prod_congr rfl fun P hP => by simp [hP]
      · simp only [heq, ↓reduceIte]
        have hex : ∃ P ∈ U, ¬ (P ∈ R₁ ∧ P ∈ R₂) := by
          by_contra hall
          push Not at hall
          apply heq
          ext P
          exact ⟨fun h1 => (hall P (Finset.mem_union_left _ h1)).2,
            fun h2 => (hall P (Finset.mem_union_right _ h2)).1⟩
        obtain ⟨P, hPU, hnot⟩ := hex
        exact Finset.prod_eq_zero hPU (by simp [hnot])
    -- Verify `|α P| + |β P| + |γ' P| ≤ 3`
    have hcoef3 : ∀ P ∈ U, |α P| + |β P| + |γ' P| ≤ 3 := by
      intro P hPU
      have ⟨hp0, hp23⟩ := hp_bounds P (hUI hPU)
      dsimp only [α, β, γ']
      by_cases hboth : P ∈ R₁ ∧ P ∈ R₂ <;> by_cases hlow : P ∈ I_low'
      · simp only [hboth, and_self, hlow, ↓reduceIte]
        have h1 : |1 - 2 * p P| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have h2 : |(p P) ^ 2| ≤ 4 / 9 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
        linarith
      · simp only [hboth, and_self, hlow, ↓reduceIte, abs_zero, add_zero]
        have h1 : |1 - 2 * p P| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have h2 : |(p P) ^ 2| ≤ 4 / 9 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
        linarith
      · simp only [hboth, hlow, ↓reduceIte, abs_one, abs_neg, abs_of_pos hp0]
        linarith
      · simp only [hboth, hlow, ↓reduceIte, abs_one, abs_zero, abs_neg, add_zero, abs_of_pos hp0]
        linarith
    have happrox := two_color_product_approx (γ := γ) (n := n) (d := d) U
      (fun P hP => hI_props P (hUI hP)) α β γ' (M := 3) (err := err) (by norm_num) herr hcoef3
      A₀ B₀ hA₀m hA₀sq hB₀m hB₀sq hcop₀ (fun P hP => hdisj₀ P (hUI hP))
      (fun SA SB hSA hSB hdisj => hmom SA SB (hSA.trans hUI) (hSB.trans hUI) hdisj (by
        have h1 : CP20.Divisor.weight SA + CP20.Divisor.weight SB =
            CP20.Divisor.weight (SA ∪ SB) := (Finset.sum_union hdisj).symm
        have h2 : CP20.Divisor.weight (SA ∪ SB) ≤ CP20.Divisor.weight U :=
          Finset.sum_le_sum_of_subset (Finset.union_subset hSA hSB)
        omega))
    rw [hM_eq]
    rw [hmod_eq] at happrox
    refine happrox.trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hUcard) herr
  -- Step 4: Collapse the main term to `sqfDensity K (A₀ * B₀) / sieveB0 p D` and bound the error sum!
  have hmain_collapse :
      (1 / (sieveB0 p D) ^ 2) *
        ∑ R₁ ∈ D, ∑ R₂ ∈ D,
          (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
            (sqfDensity K (A₀ * B₀) * (if R₁ = R₂ then sieveV p R₁ else 0)) =
      sqfDensity K (A₀ * B₀) / sieveB0 p D := by
    have hsum :
        ∑ R₁ ∈ D, ∑ R₂ ∈ D,
          (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
            (sqfDensity K (A₀ * B₀) * (if R₁ = R₂ then sieveV p R₁ else 0)) =
        sqfDensity K (A₀ * B₀) * sieveB0 p D := by
      rw [sieveB0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun R₁ hR₁ => ?_
      have hv_ne : sieveV p R₁ ≠ 0 :=
        (sieveV_pos (Finset.mem_powerset.mp (hD_sub hR₁)) hp_open).ne'
      rw [Finset.sum_eq_single R₁]
      · simp only [↓reduceIte]; field_simp [hv_ne]
      · intro R₂ _ hne; simp [hne.symm]
      · intro hnot; exact absurd hR₁ hnot
    rw [hsum]
    field_simp [hB0_pos.ne']
  -- Bound `|sieveB p R / sieveV p R| ≤ 3 ^ Z` for all `R ∈ D`
  have hbv_le : ∀ R ∈ D, |sieveB p R / sieveV p R| ≤ (3 : ℝ) ^ Z := by
    intro R hR
    have hRI : R ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
    have hwtR : CP20.Divisor.weight R ≤ Z := (Finset.mem_filter.mp hR).2
    have hv_pos := sieveV_pos hRI hp_open
    have heq : |sieveB p R / sieveV p R| = ∏ P ∈ R, (1 / (1 - p P)) := by
      rw [abs_div, abs_of_pos hv_pos]
      unfold sieveB sieveV
      rw [Finset.abs_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun P hP => ?_
      have ⟨hp0, hp1⟩ := hp_open P (hRI hP)
      rw [abs_neg, abs_of_pos hp0]
      field_simp [hp0.ne', (sub_pos.mpr hp1).ne']
    rw [heq]
    calc
      ∏ P ∈ R, (1 / (1 - p P))
          ≤ ∏ P ∈ R, (3 : ℝ) ^ P.natDegree := by
            refine Finset.prod_le_prod₀ (fun P hP => by
              have h1 := (hp_open P (hRI hP)).2; positivity) fun P hP => ?_
            have hd1 := hI_deg1 P (hRI hP)
            have hp23 := (hp_bounds P (hRI hP)).2
            have h1 : 1 / (1 - p P) ≤ 3 := by
              rw [div_le_iff₀ (sub_pos.mpr (hp_open P (hRI hP)).2)]; linarith
            calc
              1 / (1 - p P) ≤ (3 : ℝ) ^ 1 := by simpa using h1
              _ ≤ (3 : ℝ) ^ P.natDegree := pow_le_pow_right₀ (by norm_num) hd1
      _ = (3 : ℝ) ^ (CP20.Divisor.weight R) := Finset.prod_pow_eq_pow_sum R (fun P => P.natDegree) 3
      _ ≤ (3 : ℝ) ^ Z := pow_le_pow_right₀ (by norm_num) hwtR
  -- Bound `D.card ≤ 2 * q ^ Z` via injection `R ↦ block R` into `⋃_{m ≤ Z} monics K m`
  have hD_card : (D.card : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ Z := by
    have hinj : Set.InjOn CP20.Divisor.block (D : Set (Finset K[X])) := by
      intro R₁ hR₁ R₂ hR₂ hEq
      have h1 : ∀ P ∈ R₁, P.Monic ∧ Irreducible P := fun P hP => hI_props P (Finset.mem_powerset.mp (hD_sub hR₁) hP)
      have h2 : ∀ P ∈ R₂, P.Monic ∧ Irreducible P := fun P hP => hI_props P (Finset.mem_powerset.mp (hD_sub hR₂) hP)
      have hpr1 : CP20.Divisor.primes (CP20.Divisor.block R₁) = R₁ := by
        have hb : CP20.Divisor.block R₁ = R₁.val.prod := by rw [CP20.Divisor.block, Finset.prod_val]; rfl
        have hnf : normalizedFactors (CP20.Divisor.block R₁) = R₁.val := by
          rw [hb, normalizedFactors_prod_eq R₁.val (fun P hP => (h1 P hP).2)]
          exact (Multiset.map_congr rfl (g := id) (fun P hP => (h1 P hP).1.normalize_eq_self)).trans (Multiset.map_id _)
        unfold CP20.Divisor.primes; rw [hnf]; ext P; simp
      have hpr2 : CP20.Divisor.primes (CP20.Divisor.block R₂) = R₂ := by
        have hb : CP20.Divisor.block R₂ = R₂.val.prod := by rw [CP20.Divisor.block, Finset.prod_val]; rfl
        have hnf : normalizedFactors (CP20.Divisor.block R₂) = R₂.val := by
          rw [hb, normalizedFactors_prod_eq R₂.val (fun P hP => (h2 P hP).2)]
          exact (Multiset.map_congr rfl (g := id) (fun P hP => (h2 P hP).1.normalize_eq_self)).trans (Multiset.map_id _)
        unfold CP20.Divisor.primes; rw [hnf]; ext P; simp
      rw [← hpr1, ← hpr2, hEq]
    have hsub : D.image CP20.Divisor.block ⊆ (Finset.range (Z + 1)).biUnion (CP20.Divisor.monics K) := by
      intro M hM
      obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hM
      have hRI : R ⊆ I := Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1
      have hwtR : CP20.Divisor.weight R ≤ Z := (Finset.mem_filter.mp hR).2
      have hRm : (CP20.Divisor.block R).Monic :=
        monic_prod_of_monic R id (fun P hP => (hI_props P (hRI hP)).1)
      have hRd : (CP20.Divisor.block R).natDegree = CP20.Divisor.weight R :=
        natDegree_prod_of_monic R id (fun P hP => (hI_props P (hRI hP)).1)
      exact Finset.mem_biUnion.mpr ⟨CP20.Divisor.weight R, Finset.mem_range.mpr (by omega),
        CP20.Divisor.mem_monics.mpr ⟨hRm, hRd⟩⟩
    have hnat : D.card ≤ 2 * Fintype.card K ^ Z := by
      calc
        D.card = (D.image CP20.Divisor.block).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.range (Z + 1)).biUnion (CP20.Divisor.monics K)).card := Finset.card_le_card hsub
        _ ≤ ∑ m ∈ Finset.range (Z + 1), (CP20.Divisor.monics K m).card := Finset.card_biUnion_le
        _ = ∑ m ∈ Finset.range (Z + 1), Fintype.card K ^ m :=
              Finset.sum_congr rfl fun m _ => CP20.Divisor.card_monics K m
        _ ≤ 2 * Fintype.card K ^ Z := sum_pow_range_le_two_mul hq Z
    exact_mod_cast hnat
  -- Combine main term + transfer error
  have hdiff_bound :
      measureM K γ n d (fun L Q =>
        (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) * sieveWeight X p D (L, Q)) -
      sqfDensity K (A₀ * B₀) / sieveB0 p D ≤
      (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err := by
    rw [hexpand, ← hmain_collapse, ← mul_sub]
    have hinv_le1 : 1 / (sieveB0 p D) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    have hsub_sum :
        (∑ R₁ ∈ D, ∑ R₂ ∈ D,
          (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
            measureM K γ n d (fun L Q =>
              (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) *
                (sieveZ X p R₁ (L, Q) * sieveZ X p R₂ (L, Q)))) -
        (∑ R₁ ∈ D, ∑ R₂ ∈ D,
          (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
            (sqfDensity K (A₀ * B₀) * (if R₁ = R₂ then sieveV p R₁ else 0))) ≤
        (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err := by
      rw [← Finset.sum_sub_distrib]
      calc
        ∑ R₁ ∈ D,
            ((∑ R₂ ∈ D, (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
                measureM K γ n d (fun L Q =>
                  (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) *
                    (sieveZ X p R₁ (L, Q) * sieveZ X p R₂ (L, Q)))) -
              (∑ R₂ ∈ D, (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
                (sqfDensity K (A₀ * B₀) * (if R₁ = R₂ then sieveV p R₁ else 0))))
            = ∑ R₁ ∈ D, ∑ R₂ ∈ D,
                (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
                  (measureM K γ n d (fun L Q =>
                    (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) *
                      (sieveZ X p R₁ (L, Q) * sieveZ X p R₂ (L, Q))) -
                    sqfDensity K (A₀ * B₀) * (if R₁ = R₂ then sieveV p R₁ else 0)) := by
              refine Finset.sum_congr rfl fun R₁ _ => ?_
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun R₂ _ => by ring
        _ ≤ ∑ R₁ ∈ D, ∑ R₂ ∈ D, ((3 : ℝ) ^ (4 * Z) * err) := by
              refine Finset.sum_le_sum fun R₁ hR₁ => Finset.sum_le_sum fun R₂ hR₂ => ?_
              have hle := le_abs_self
                ((sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
                  (measureM K γ n d (fun L Q =>
                    (if A₀ ∣ L ∧ B₀ ∣ Q then (1 : ℝ) else 0) *
                      (sieveZ X p R₁ (L, Q) * sieveZ X p R₂ (L, Q))) -
                    sqfDensity K (A₀ * B₀) * (if R₁ = R₂ then sieveV p R₁ else 0)))
              refine hle.trans ?_
              rw [abs_mul, abs_mul]
              have h1 := hbv_le R₁ hR₁
              have h2 := hbv_le R₂ hR₂
              have h3 := hpair_approx R₁ hR₁ R₂ hR₂
              have h12 : |sieveB p R₁ / sieveV p R₁| * |sieveB p R₂ / sieveV p R₂| ≤
                  (3 : ℝ) ^ Z * (3 : ℝ) ^ Z :=
                mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              have h123 := mul_le_mul h12 h3 (abs_nonneg _) (by positivity)
              have hpow : (3 : ℝ) ^ Z * (3 : ℝ) ^ Z * ((3 : ℝ) ^ (2 * Z) * err) =
                  (3 : ℝ) ^ (4 * Z) * err := by
                rw [← mul_assoc, ← pow_add, ← pow_add]
                congr 2; omega
              linarith
        _ = (D.card : ℝ) ^ 2 * ((3 : ℝ) ^ (4 * Z) * err) := by
              simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
        _ ≤ (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * ((3 : ℝ) ^ (4 * Z) * err) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hD_card 2) (by positivity)
        _ = (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err := by ring
    have hrhs_nn : 0 ≤ (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err := by positivity
    calc
      (1 / (sieveB0 p D) ^ 2) * _
          ≤ (1 / (sieveB0 p D) ^ 2) * ((2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err) :=
            mul_le_mul_of_nonneg_left hsub_sum (by positivity)
      _ ≤ 1 * ((2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err) :=
            mul_le_mul_of_nonneg_right hinv_le1 hrhs_nn
      _ = (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err := one_mul _
  linarith

/-- Upper-band prime set `I_up(W, R_0') = {P monic irreducible : 3 * W < deg P ≤ R_0'}`. -/
def upperBandPrimes (K : Type) [Field K] [Fintype K] (W R0 : ℕ) : Finset K[X] :=
  (irreduciblesUpTo K R0).filter (fun P => 3 * W < P.natDegree)

omit [CharP K 2] in
/-- Euler product upper bound on `I_low(j)` and `I_up(W, R_0')` via `mertens_two_color_log_bound`. -/
lemma euler_prod_two_color_bands {j W R0 : ℕ} (h3W : 3 * W ≤ R0) :
    (∏ P ∈ irreduciblesUpTo K j, (1 - twoColorProb (Fintype.card K) P.natDegree)) ≤
      Real.exp 12 / ((j : ℝ) + 1) ^ 2 ∧
    (∏ P ∈ upperBandPrimes K W R0, (1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1))) ≤
      Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1)) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  -- Low band: `∏ (1 - p_P) ≤ exp(- ∑ p_P) ≤ exp(12 - 2 log(j + 1)) = exp(12) / (j + 1)^2`
  have hlow : ∏ P ∈ irreduciblesUpTo K j, (1 - twoColorProb (Fintype.card K) P.natDegree) ≤
      Real.exp 12 / ((j : ℝ) + 1) ^ 2 := by
    have hprod_le :
        ∏ P ∈ irreduciblesUpTo K j, (1 - twoColorProb (Fintype.card K) P.natDegree) ≤
          Real.exp (- ∑ P ∈ irreduciblesUpTo K j, twoColorProb (Fintype.card K) P.natDegree) := by
      calc
        ∏ P ∈ irreduciblesUpTo K j, (1 - twoColorProb (Fintype.card K) P.natDegree)
            ≤ ∏ P ∈ irreduciblesUpTo K j, Real.exp (-twoColorProb (Fintype.card K) P.natDegree) := by
              refine Finset.prod_le_prod₀ (fun P hP => ?_) (fun P _ => ?_)
              · have hle := (two_color_prob_bounds hq (mem_irreduciblesUpTo.mp hP).2.2.1).1.2; linarith
              · have := Real.add_one_le_exp (-twoColorProb (Fintype.card K) P.natDegree); linarith
        _ = Real.exp (- ∑ P ∈ irreduciblesUpTo K j, twoColorProb (Fintype.card K) P.natDegree) := by
              rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have hsum_eq :
        ∑ P ∈ irreduciblesUpTo K j, twoColorProb (Fintype.card K) P.natDegree =
          ∑ h ∈ Finset.Icc 1 j, (primePolyCount K h : ℝ) * twoColorProb (Fintype.card K) h :=
      sum_irreduciblesUpTo_by_deg K j (fun h => twoColorProb (Fintype.card K) h)
    have hmert := (abs_le.mp (mertens_two_color_log_bound K j)).1
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    calc
      ∏ P ∈ irreduciblesUpTo K j, (1 - twoColorProb (Fintype.card K) P.natDegree)
          ≤ Real.exp (- ∑ P ∈ irreduciblesUpTo K j, twoColorProb (Fintype.card K) P.natDegree) := hprod_le
      _ ≤ Real.exp (12 - 2 * Real.log ((j : ℝ) + 1)) := by
            apply Real.exp_le_exp.mpr; rw [hsum_eq]; linarith
      _ = Real.exp 12 / Real.exp (((2 : ℕ) : ℝ) * Real.log ((j : ℝ) + 1)) := by
            rw [Real.exp_sub]; norm_num
      _ = Real.exp 12 / ((j : ℝ) + 1) ^ 2 := by
            rw [← Real.log_pow, Real.exp_log (by positivity)]
  -- Upper band: `∑_{3W < h ≤ R0} π_q(h) / (q^h + 1) = (1/2) * (S(R0) - S(3W)) ≥ log((R0+1)/(3W+1)) - 12`
  have hup : ∏ P ∈ upperBandPrimes K W R0, (1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) ≤
      Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1)) := by
    have hprod_le :
        ∏ P ∈ upperBandPrimes K W R0, (1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) ≤
          Real.exp (- ∑ P ∈ upperBandPrimes K W R0, 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) := by
      calc
        ∏ P ∈ upperBandPrimes K W R0, (1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1))
            ≤ ∏ P ∈ upperBandPrimes K W R0, Real.exp (-(1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1))) := by
              refine Finset.prod_le_prod₀ (fun P hP => ?_) (fun P _ => ?_)
              · have h1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) ^ P.natDegree + 1 := by
                  have : (0 : ℝ) ≤ (Fintype.card K : ℝ) ^ P.natDegree := by positivity
                  linarith
                have hle : 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1) ≤ 1 :=
                  div_le_one_of_le₀ h1 (by positivity)
                linarith
              · have := Real.add_one_le_exp (-(1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1))); linarith
        _ = Real.exp (- ∑ P ∈ upperBandPrimes K W R0, 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) := by
              rw [← Real.exp_sum, Finset.sum_neg_distrib]
    have hsdiff : upperBandPrimes K W R0 = irreduciblesUpTo K R0 \ irreduciblesUpTo K (3 * W) := by
      ext P
      simp only [upperBandPrimes, Finset.mem_filter, Finset.mem_sdiff, mem_irreduciblesUpTo]
      constructor
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        exact ⟨⟨h1, h2, h3, h4⟩, fun h => by omega⟩
      · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
        refine ⟨⟨h1, h2, h3, h4⟩, ?_⟩
        by_contra hle
        exact h5 ⟨h1, h2, h3, by omega⟩
    have hsub : irreduciblesUpTo K (3 * W) ⊆ irreduciblesUpTo K R0 := by
      intro P hP
      obtain ⟨h1, h2, h3, h4⟩ := mem_irreduciblesUpTo.mp hP
      exact mem_irreduciblesUpTo.mpr ⟨h1, h2, h3, le_trans h4 h3W⟩
    have hsum_diff :
        2 * ∑ P ∈ upperBandPrimes K W R0, 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1) =
          (∑ h ∈ Finset.Icc 1 R0, (primePolyCount K h : ℝ) * twoColorProb (Fintype.card K) h) -
          (∑ h ∈ Finset.Icc 1 (3 * W), (primePolyCount K h : ℝ) * twoColorProb (Fintype.card K) h) := by
      rw [hsdiff, Finset.mul_sum]
      have hterm : ∀ P : K[X], 2 * (1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) =
          twoColorProb (Fintype.card K) P.natDegree := fun P => by unfold twoColorProb; ring
      simp_rw [hterm]
      rw [Finset.sum_sdiff_eq_sub hsub, sum_irreduciblesUpTo_by_deg, sum_irreduciblesUpTo_by_deg]
    have hm1 := (abs_le.mp (mertens_two_color_log_bound K R0)).1
    have hm2 := (abs_le.mp (mertens_two_color_log_bound K (3 * W))).2
    have h3W_cast : ((3 * W : ℕ) : ℝ) + 1 = 3 * (W : ℝ) + 1 := by push_cast; ring
    rw [h3W_cast] at hm2
    have hR0_pos : (0 : ℝ) < (R0 : ℝ) + 1 := by positivity
    have h3W_pos : (0 : ℝ) < 3 * (W : ℝ) + 1 := by positivity
    calc
      ∏ P ∈ upperBandPrimes K W R0, (1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1))
          ≤ Real.exp (- ∑ P ∈ upperBandPrimes K W R0, 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) := hprod_le
      _ ≤ Real.exp (12 + Real.log (3 * (W : ℝ) + 1) - Real.log ((R0 : ℝ) + 1)) := by
            apply Real.exp_le_exp.mpr; linarith
      _ = Real.exp 12 * (Real.exp (Real.log (3 * (W : ℝ) + 1)) / Real.exp (Real.log ((R0 : ℝ) + 1))) := by
            rw [Real.exp_sub, Real.exp_add, mul_div_assoc]
      _ = Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1)) := by
            rw [Real.exp_log h3W_pos, Real.exp_log hR0_pos]
  exact ⟨hlow, hup⟩

omit [CharP K 2] in
/-- Purely arithmetic bound on the Step D transfer error `(1 + 2 * |I_low|) * err_atom`. -/
private lemma two_color_sieve_transfer_err_le {C₈ : ℝ} (hC₈ : 0 < C₈) {n W Z j : ℕ}
    (hW1 : 1 ≤ W) (hjW : j ≤ W) (h2Wn : 2 * W ≤ n)
    (hZ_def : Z = n / 10 ^ 7) (h2W3Z : 2 * W + 3 * Z ≤ n / 10 ^ 6)
    (hpow12 : (n : ℝ) ^ (12 : ℕ) ≤ (Fintype.card K : ℝ) ^ ((n : ℝ) / 500)) :
    let err19 : ℝ := C₈ * (Fintype.card K : ℝ) ^ (2 * (W : ℝ) - (n : ℝ) / 100) +
      (3 : ℝ) ^ (3 * Z) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 2)
    let err_atom : ℝ := (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err19
    (1 + 2 * ((irreduciblesUpTo K j).card : ℝ)) * err_atom ≤
      20 * (C₈ + 1) * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 := by
  intro err19 err_atom
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have herr19_nn : 0 ≤ err19 := by positivity
  have hIlow_card : ((irreduciblesUpTo K j).card : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ W := by
    have h1 := card_irreduciblesUpTo_le (K := K) j
    have h2 : Fintype.card K ^ j ≤ Fintype.card K ^ W := Nat.pow_le_pow_right (by omega) hjW
    have h3 : (irreduciblesUpTo K j).card ≤ 2 * Fintype.card K ^ W := by omega
    exact_mod_cast h3
  have h12_le : 1 + 2 * ((irreduciblesUpTo K j).card : ℝ) ≤ 5 * (Fintype.card K : ℝ) ^ W := by
    have hqW : (1 : ℝ) ≤ (Fintype.card K : ℝ) ^ W := one_le_pow₀ (by linarith)
    linarith
  have h3_le_q2 : (3 : ℝ) ≤ (Fintype.card K : ℝ) ^ 2 := by nlinarith
  have h3_4Z : (3 : ℝ) ^ (4 * Z) ≤ (Fintype.card K : ℝ) ^ (8 * Z) := by
    calc
      (3 : ℝ) ^ (4 * Z) ≤ ((Fintype.card K : ℝ) ^ 2) ^ (4 * Z) :=
        pow_le_pow_left₀ (by norm_num) h3_le_q2 (4 * Z)
      _ = (Fintype.card K : ℝ) ^ (8 * Z) := by rw [← pow_mul]; congr 1; omega
  have h3_3Z : (3 : ℝ) ^ (3 * Z) ≤ (Fintype.card K : ℝ) ^ (6 * Z) := by
    calc
      (3 : ℝ) ^ (3 * Z) ≤ ((Fintype.card K : ℝ) ^ 2) ^ (3 * Z) :=
        pow_le_pow_left₀ (by norm_num) h3_le_q2 (3 * Z)
      _ = (Fintype.card K : ℝ) ^ (6 * Z) := by rw [← pow_mul]; congr 1; omega
  have herr19_le : err19 ≤ (C₈ + 1) * (Fintype.card K : ℝ) ^ ((6 * (Z : ℝ) + 2 * (W : ℝ)) - (n : ℝ) / 100) := by
    dsimp only [err19]
    have h1 : (Fintype.card K : ℝ) ^ (2 * (W : ℝ) - (n : ℝ) / 100) ≤
        (Fintype.card K : ℝ) ^ ((6 * (Z : ℝ) + 2 * (W : ℝ)) - (n : ℝ) / 100) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) Z])
    have h2 : (3 : ℝ) ^ (3 * Z) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 2) ≤
        (Fintype.card K : ℝ) ^ ((6 * (Z : ℝ) + 2 * (W : ℝ)) - (n : ℝ) / 100) := by
      calc
        (3 : ℝ) ^ (3 * Z) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 2)
            ≤ (Fintype.card K : ℝ) ^ (6 * Z) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right h3_3Z (by positivity)
        _ = (Fintype.card K : ℝ) ^ (((6 * Z : ℕ) : ℝ) + -(n : ℝ) / 2) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hq_pos]
        _ ≤ (Fintype.card K : ℝ) ^ ((6 * (Z : ℝ) + 2 * (W : ℝ)) - (n : ℝ) / 100) := by
              refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
              push_cast; linarith [Nat.cast_nonneg (α := ℝ) W]
    have h1m := mul_le_mul_of_nonneg_left h1 hC₈.le
    linarith
  have hprod_err : (1 + 2 * ((irreduciblesUpTo K j).card : ℝ)) * err_atom ≤
      20 * (C₈ + 1) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 500) := by
    have hexp_le : (W : ℝ) + (2 * (Z : ℝ) + 8 * (Z : ℝ)) + ((6 * (Z : ℝ) + 2 * (W : ℝ)) - (n : ℝ) / 100) ≤
        -(n : ℝ) / 500 := by
      have hZW_nat : 1000 * (3 * W + 16 * Z) ≤ 8 * n := by
        have hZ_n : 10 ^ 7 * Z ≤ n := by rw [hZ_def]; exact Nat.mul_div_le n (10 ^ 7)
        have h2W3Z' : 10 ^ 6 * (2 * W + 3 * Z) ≤ n :=
          le_trans (Nat.mul_le_mul_left (10 ^ 6) h2W3Z) (Nat.mul_div_le n (10 ^ 6))
        omega
      have hZW_r : 1000 * (3 * (W : ℝ) + 16 * (Z : ℝ)) ≤ 8 * (n : ℝ) := by exact_mod_cast hZW_nat
      linarith
    set E := (Fintype.card K : ℝ) ^ ((2 * (Z : ℝ) + 8 * (Z : ℝ)) + ((6 * (Z : ℝ) + 2 * (W : ℝ)) - (n : ℝ) / 100))
    have hstep : err_atom ≤ 4 * (C₈ + 1) * E := by
      dsimp only [err_atom, E]
      have hsq2 : (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 = 4 * (Fintype.card K : ℝ) ^ (2 * Z) := by
        rw [mul_pow, ← pow_mul, mul_comm Z 2]; norm_num
      rw [hsq2]
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left h3_4Z
        (show 0 ≤ 4 * (Fintype.card K : ℝ) ^ (2 * Z) by positivity)) herr19_le herr19_nn (by positivity)
      have h2 : 4 * (Fintype.card K : ℝ) ^ (2 * Z) * (Fintype.card K : ℝ) ^ (8 * Z) *
          ((C₈ + 1) * (Fintype.card K : ℝ) ^ ((6 * (Z : ℝ) + 2 * (W : ℝ)) - (n : ℝ) / 100)) =
          4 * (C₈ + 1) * (Fintype.card K : ℝ) ^
            ((2 * (Z : ℝ) + 8 * (Z : ℝ)) + ((6 * (Z : ℝ) + 2 * (W : ℝ)) - (n : ℝ) / 100)) := by
        rw [← Real.rpow_natCast (Fintype.card K : ℝ) (2 * Z),
          ← Real.rpow_natCast (Fintype.card K : ℝ) (8 * Z)]
        have hmul_r : (Fintype.card K : ℝ) ^ ((2 * Z : ℕ) : ℝ) * (Fintype.card K : ℝ) ^ ((8 * Z : ℕ) : ℝ) *
            (Fintype.card K : ℝ) ^ ((6 * (Z : ℝ) + 2 * (W : ℝ)) - (n : ℝ) / 100) =
            (Fintype.card K : ℝ) ^ ((2 * (Z : ℝ) + 8 * (Z : ℝ)) + ((6 * (Z : ℝ) + 2 * (W : ℝ)) - (n : ℝ) / 100)) := by
          rw [← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]
          congr 1; push_cast; ring
        calc
          4 * (Fintype.card K : ℝ) ^ ((2 * Z : ℕ) : ℝ) * (Fintype.card K : ℝ) ^ ((8 * Z : ℕ) : ℝ) *
              ((C₈ + 1) * (Fintype.card K : ℝ) ^ ((6 * (Z : ℝ) + 2 * (W : ℝ)) - (n : ℝ) / 100))
              = 4 * (C₈ + 1) * ((Fintype.card K : ℝ) ^ ((2 * Z : ℕ) : ℝ) * (Fintype.card K : ℝ) ^ ((8 * Z : ℕ) : ℝ) *
                  (Fintype.card K : ℝ) ^ ((6 * (Z : ℝ) + 2 * (W : ℝ)) - (n : ℝ) / 100)) := by ring
          _ = _ := by rw [hmul_r]
      linarith
    calc
      (1 + 2 * ((irreduciblesUpTo K j).card : ℝ)) * err_atom
          ≤ (5 * (Fintype.card K : ℝ) ^ W) * (4 * (C₈ + 1) * E) :=
            mul_le_mul h12_le hstep (by positivity) (by positivity)
      _ = 20 * (C₈ + 1) * (Fintype.card K : ℝ) ^
            ((W : ℝ) + (2 * (Z : ℝ) + 8 * (Z : ℝ)) + ((6 * (Z : ℝ) + 2 * (W : ℝ)) - (n : ℝ) / 100)) := by
            rw [← Real.rpow_natCast (Fintype.card K : ℝ) W]
            have hmul : (Fintype.card K : ℝ) ^ (W : ℝ) * E =
                (Fintype.card K : ℝ) ^ ((W : ℝ) + (2 * (Z : ℝ) + 8 * (Z : ℝ)) + ((6 * (Z : ℝ) + 2 * (W : ℝ)) - (n : ℝ) / 100)) := by
              dsimp only [E]; rw [← Real.rpow_add hq_pos]; congr 1; ring
            calc
              5 * (Fintype.card K : ℝ) ^ (W : ℝ) * (4 * (C₈ + 1) * E)
                  = 20 * (C₈ + 1) * ((Fintype.card K : ℝ) ^ (W : ℝ) * E) := by ring
              _ = _ := by rw [hmul]
      _ ≤ 20 * (C₈ + 1) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 500) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le) (by positivity)
  have hq_inv : (Fintype.card K : ℝ) ^ (-(n : ℝ) / 500) ≤
      ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 := by
    have h1 : (Fintype.card K : ℝ) ^ (-(n : ℝ) / 500) ≤ ((n : ℝ) ^ (12 : ℕ))⁻¹ := by
      have heq : (Fintype.card K : ℝ) ^ (-(n : ℝ) / 500) = ((Fintype.card K : ℝ) ^ ((n : ℝ) / 500))⁻¹ := by
        rw [← Real.rpow_neg hq_pos.le]; congr 1; ring
      rw [heq]; exact inv_anti₀ (by positivity) hpow12
    have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.log ((j : ℝ) + 1) := by
      have : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
      linarith
    have hj1_le_n : ((j : ℝ) + 1) ≤ (n : ℝ) := by
      have : j + 1 ≤ n := by omega
      exact_mod_cast this
    have hW_ge1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
    have h2 : ((n : ℝ) ^ (12 : ℕ))⁻¹ ≤ ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 := by
      have hn3 : (n : ℝ) * ((j : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ (12 : ℕ) := by
        have hsq : ((j : ℝ) + 1) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hj1_le_n 2
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have h3_12 : (n : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) ^ (12 : ℕ) := pow_le_pow_right₀ hn1 (by decide)
        have : (n : ℝ) * ((j : ℝ) + 1) ^ 2 ≤ (n : ℝ) * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hn_pos.le
        have h3eq : (n : ℝ) * (n : ℝ) ^ 2 = (n : ℝ) ^ (3 : ℕ) := by ring
        linarith
      have hinv_le : ((n : ℝ) ^ (12 : ℕ))⁻¹ ≤ 1 / ((n : ℝ) * ((j : ℝ) + 1) ^ 2) := by
        rw [one_div]; exact inv_anti₀ (by positivity) hn3
      have hnum_ge1 : (1 : ℝ) ≤ (W : ℝ) * (1 + Real.log ((j : ℝ) + 1)) := by nlinarith
      calc
        ((n : ℝ) ^ (12 : ℕ))⁻¹ ≤ 1 / ((n : ℝ) * ((j : ℝ) + 1) ^ 2) := hinv_le
        _ ≤ ((W : ℝ) * (1 + Real.log ((j : ℝ) + 1))) / ((n : ℝ) * ((j : ℝ) + 1) ^ 2) :=
              div_le_div_of_nonneg_right hnum_ge1 (by positivity)
        _ = ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 := by
              have hj1_ne : ((j : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hn_pos.ne', hj1_ne]
    exact h1.trans h2
  calc
    (1 + 2 * ((irreduciblesUpTo K j).card : ℝ)) * err_atom
        ≤ 20 * (C₈ + 1) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 500) := hprod_err
    _ ≤ 20 * (C₈ + 1) * (((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hq_inv (by positivity)
    _ = 20 * (C₈ + 1) * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 := by ring

omit [CharP K 2] in
private lemma two_color_sieve_B0_inv_le {j W R0 Z : ℕ}
    (hj3W : j ≤ 3 * W) (h3WR0 : 3 * W ≤ R0) (h4j : 4 * j + 2 * R0 < Z)
    {I_low' : Finset K[X]} (hI_low'_sub : I_low' ⊆ irreduciblesUpTo K j) :
    let I := I_low' ∪ upperBandPrimes K W R0
    let p : K[X] → ℝ := fun P =>
      if P ∈ I_low' then twoColorProb (Fintype.card K) P.natDegree
      else 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)
    let D : Finset (Finset K[X]) := I.powerset.filter (fun R => CP20.Divisor.weight R ≤ Z)
    0 ≤ 1 / sieveB0 p D ∧
    1 / sieveB0 p D ≤ 2 * (∏ P ∈ I_low', (1 - twoColorProb (Fintype.card K) P.natDegree)) *
      (Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1))) := by
  intro I p D
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hdisj_bands : Disjoint (irreduciblesUpTo K j) (upperBandPrimes K W R0) := by
    rw [Finset.disjoint_left]
    intro P hPl hPu
    have h1 := (mem_irreduciblesUpTo.mp hPl).2.2.2
    have h2 := (Finset.mem_filter.mp hPu).2
    omega
  have hdisj' : Disjoint I_low' (upperBandPrimes K W R0) := Disjoint.mono_left hI_low'_sub hdisj_bands
  have hp_open : ∀ P ∈ I, 0 < p P ∧ p P < 1 := by
    intro P hP
    have hd1 : 1 ≤ P.natDegree := by
      rcases Finset.mem_union.mp hP with h1 | h2
      · exact (mem_irreduciblesUpTo.mp (hI_low'_sub h1)).2.2.1
      · exact (mem_irreduciblesUpTo.mp (Finset.mem_filter.mp h2).1).2.2.1
    have htc := (two_color_prob_bounds hq hd1).1
    dsimp only [p]
    split_ifs
    · exact ⟨htc.1, lt_of_le_of_lt htc.2 (by norm_num)⟩
    · unfold twoColorProb at htc
      have hhalf : 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1) ≤
          2 / ((Fintype.card K : ℝ) ^ P.natDegree + 1) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact ⟨by positivity, by linarith⟩
  have hB0_nn : 0 ≤ 1 / sieveB0 p D := by
    refine one_div_nonneg.mpr ?_
    unfold sieveB0
    refine Finset.sum_nonneg fun R hR => div_nonneg (sq_nonneg _) ?_
    exact (sieveV_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hR).1) hp_open).le
  have hexp_deg : ∑ P ∈ I, (P.natDegree : ℝ) * p P < (Z : ℝ) / 2 := by
    rw [Finset.sum_union hdisj']
    have hsum1 : ∑ P ∈ I_low', (P.natDegree : ℝ) * p P ≤ 2 * (j : ℝ) := by
      calc
        ∑ P ∈ I_low', (P.natDegree : ℝ) * p P
            = ∑ P ∈ I_low', (P.natDegree : ℝ) * twoColorProb (Fintype.card K) P.natDegree :=
              Finset.sum_congr rfl fun P hP => by simp [p, hP]
        _ ≤ ∑ P ∈ irreduciblesUpTo K j, (P.natDegree : ℝ) * twoColorProb (Fintype.card K) P.natDegree :=
              Finset.sum_le_sum_of_subset_of_nonneg hI_low'_sub (fun P _ _ => by unfold twoColorProb; positivity)
        _ = ∑ h ∈ Finset.Icc 1 j, (h : ℝ) * (primePolyCount K h : ℝ) * twoColorProb (Fintype.card K) h := by
              rw [sum_irreduciblesUpTo_by_deg K j (fun h => (h : ℝ) * twoColorProb (Fintype.card K) h)]
              refine Finset.sum_congr rfl fun h _ => by ring
        _ ≤ 2 * (j : ℝ) := expected_degree_two_color_le K j
    have hsum2 : ∑ P ∈ upperBandPrimes K W R0, (P.natDegree : ℝ) * p P ≤ (R0 : ℝ) := by
      calc
        ∑ P ∈ upperBandPrimes K W R0, (P.natDegree : ℝ) * p P
            = ∑ P ∈ upperBandPrimes K W R0, (P.natDegree : ℝ) * (1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) := by
              refine Finset.sum_congr rfl fun P hP => ?_
              have hnot : P ∉ I_low' := Finset.disjoint_right.mp hdisj' hP
              simp [p, hnot]
        _ ≤ ∑ P ∈ irreduciblesUpTo K R0, (P.natDegree : ℝ) * (1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun P _ _ => by positivity)
        _ = (1 / 2) * ∑ h ∈ Finset.Icc 1 R0,
              (h : ℝ) * (primePolyCount K h : ℝ) * twoColorProb (Fintype.card K) h := by
              rw [sum_irreduciblesUpTo_by_deg K R0 (fun h => (h : ℝ) * (1 / ((Fintype.card K : ℝ) ^ h + 1))),
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => by unfold twoColorProb; ring
        _ ≤ (1 / 2) * (2 * (R0 : ℝ)) :=
              mul_le_mul_of_nonneg_left (expected_degree_two_color_le K R0) (by norm_num)
        _ = (R0 : ℝ) := by ring
    have hZ_r : 4 * (j : ℝ) + 2 * (R0 : ℝ) < (Z : ℝ) := by exact_mod_cast h4j
    linarith
  have hD_eq : D = I.powerset.filter (fun R => ∑ P ∈ R, (P.natDegree : ℝ) ≤ (Z : ℝ)) := by
    ext R
    change R ∈ I.powerset.filter (fun R => CP20.Divisor.weight R ≤ Z) ↔
      R ∈ I.powerset.filter (fun R => ∑ P ∈ R, (P.natDegree : ℝ) ≤ (Z : ℝ))
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    unfold CP20.Divisor.weight
    rw [← Nat.cast_sum]
    exact_mod_cast Iff.rfl
  have hmark := (sieveB0_markov_truncation_half (I := I) (p := p)
    (deg := fun P => (P.natDegree : ℝ)) (Z := (Z : ℝ)) hp_open
    (fun _ _ => Nat.cast_nonneg _) hexp_deg).2
  rw [← hD_eq] at hmark
  have hprod_split : ∏ P ∈ I, (1 - p P) =
      (∏ P ∈ I_low', (1 - twoColorProb (Fintype.card K) P.natDegree)) *
      (∏ P ∈ upperBandPrimes K W R0, (1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1))) := by
    rw [Finset.prod_union hdisj']
    congr 1
    · exact Finset.prod_congr rfl fun P hP => by simp [p, hP]
    · exact Finset.prod_congr rfl fun P hP => by
        have hnot : P ∉ I_low' := Finset.disjoint_right.mp hdisj' hP
        simp [p, hnot]
  have hlow_nn : 0 ≤ ∏ P ∈ I_low', (1 - twoColorProb (Fintype.card K) P.natDegree) :=
    Finset.prod_nonneg fun P hP => by
      have := (two_color_prob_bounds hq (mem_irreduciblesUpTo.mp (hI_low'_sub hP)).2.2.1).1.2
      linarith
  have hup_bd := (euler_prod_two_color_bands (K := K) (j := j) (W := W) (R0 := R0) h3WR0).2
  refine ⟨hB0_nn, ?_⟩
  calc
    1 / sieveB0 p D ≤ 2 * ∏ P ∈ I, (1 - p P) := hmark
    _ = 2 * (∏ P ∈ I_low', (1 - twoColorProb (Fintype.card K) P.natDegree)) *
          (∏ P ∈ upperBandPrimes K W R0, (1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1))) := by
          rw [hprod_split]; ring
    _ ≤ 2 * (∏ P ∈ I_low', (1 - twoColorProb (Fintype.card K) P.natDegree)) *
          (Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hup_bd (by positivity)

/-- **Step D (`two_color_sieve_bound_eq20`)**:
For all sufficiently large `n`, every `γ ≠ 0`, every `1 ≤ d ≤ 2 W`, and every `0 ≤ j ≤ W`,
`ℳ_d(no upper-band event and at most one low event of degree ≤ j) ≤
  C₂₀ * (W / n) * (1 + log(j + 1)) / (j + 1)^2`. -/
theorem two_color_sieve_bound_eq20 (hCorr : CorrelationHyp K) :
    ∃ C₂₀ : ℝ, 0 < C₂₀ ∧ ∃ N₂₀ : ℕ, ∀ n : ℕ, N₂₀ ≤ n →
      ∀ γ : K, γ ≠ 0 → ∀ d : ℕ, 1 ≤ d → d ≤ 2 * innerW n →
      ∀ j : ℕ, j ≤ innerW n →
      measureM K γ n d (fun L Q =>
        if (∀ P ∈ upperBandPrimes K (innerW n) (innerR0 n), ¬ P ∣ L) ∧
            ((irreduciblesUpTo K j).filter (fun P => P ∣ L ∨ P ∣ Q)).card ≤ 1
        then (1 : ℝ) else 0) ≤
        C₂₀ * ((innerW n : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 := by
  obtain ⟨C₈, hC₈, N₈, hunif8⟩ := hCorr.unif_eq8
  obtain ⟨N₀, hparams⟩ := innerParams_eventually K
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by linarith
  -- Explicit constant `C₂₀`
  let C_main : ℝ := 14 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ))
  let C₂₀ : ℝ := C_main + 20 * (C₈ + 1)
  refine ⟨C₂₀, by positivity, max N₈ N₀, fun n hn γ hγ d hd1 hd2W j hjW => ?_⟩
  have hn8 : N₈ ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hn36, _, hW1, _, _, _, _, hZ1, h4WKZ, _, h2W3Z, h3Z1000, h3WR0, _, h2Wn, hR0_real, hpow12, _⟩ :=
    hparams n hn0
  set W := innerW n
  set Z := innerZ n
  set R0 := innerR0 n
  set I_low := irreduciblesUpTo K j
  set I_up := upperBandPrimes K W R0
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hR0_le_Z20 : R0 ≤ Z / 20 := le_rfl
  have hdisj_bands : Disjoint I_low I_up := by
    rw [Finset.disjoint_left]
    intro P hPl hPu
    have h1 := (mem_irreduciblesUpTo.mp hPl).2.2.2
    have h2 := (Finset.mem_filter.mp hPu).2
    omega
  have hI_low_props : ∀ P ∈ I_low, P.Monic ∧ Irreducible P := fun P hP =>
    ⟨(mem_irreduciblesUpTo.mp hP).1, (mem_irreduciblesUpTo.mp hP).2.1⟩
  have hI_up_props : ∀ P ∈ I_up, P.Monic ∧ Irreducible P := fun P hP =>
    let hm := mem_irreduciblesUpTo.mp (Finset.mem_filter.mp hP).1
    ⟨hm.1, hm.2.1⟩
  -- Common eq. (19) error bound
  let err19 : ℝ := C₈ * (Fintype.card K : ℝ) ^ (2 * (W : ℝ) - (n : ℝ) / 100) +
    (3 : ℝ) ^ (3 * Z) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 2)
  have herr19_nn : 0 ≤ err19 := by positivity
  -- Helper to verify `hmom` for any `(A₀, B₀)` with `deg A₀ + deg B₀ ≤ Z`
  have hmom_gen : ∀ (A₀ B₀ : K[X]), A₀.Monic → Squarefree A₀ → B₀.Monic → Squarefree B₀ →
      IsCoprime A₀ B₀ → A₀.natDegree + B₀.natDegree ≤ Z →
      ∀ (I_low' : Finset K[X]), I_low' ⊆ I_low →
      (∀ P ∈ I_low' ∪ I_up, ¬ P ∣ A₀ ∧ ¬ P ∣ B₀) →
      ∀ (SA SB : Finset K[X]), SA ⊆ I_low' ∪ I_up → SB ⊆ I_low' ∪ I_up →
      Disjoint SA SB → CP20.Divisor.weight SA + CP20.Divisor.weight SB ≤ 2 * Z →
      |measureM K γ n d (fun L Q =>
          if (A₀ * CP20.Divisor.block SA) ∣ L ∧ (B₀ * CP20.Divisor.block SB) ∣ Q then (1 : ℝ) else 0) -
        sqfDensity K ((A₀ * CP20.Divisor.block SA) * (B₀ * CP20.Divisor.block SB))| ≤ err19 := by
    intro A₀ B₀ hA₀m hA₀sq hB₀m hB₀sq hcop₀ hdeg₀ I_low' hI_low'_sub hdisj₀ SA SB hSA hSB hdisjAB hwtAB
    have hI'_props : ∀ P ∈ I_low' ∪ I_up, P.Monic ∧ Irreducible P := fun P hP =>
      (Finset.mem_union.mp hP).elim (fun h => hI_low_props P (hI_low'_sub h)) (hI_up_props P)
    have hSAm : (CP20.Divisor.block SA).Monic :=
      monic_prod_of_monic SA id (fun P hP => (hI'_props P (hSA hP)).1)
    have hSBm : (CP20.Divisor.block SB).Monic :=
      monic_prod_of_monic SB id (fun P hP => (hI'_props P (hSB hP)).1)
    have hSAd : (CP20.Divisor.block SA).natDegree = CP20.Divisor.weight SA :=
      natDegree_prod_of_monic SA id (fun P hP => (hI'_props P (hSA hP)).1)
    have hSBd : (CP20.Divisor.block SB).natDegree = CP20.Divisor.weight SB :=
      natDegree_prod_of_monic SB id (fun P hP => (hI'_props P (hSB hP)).1)
    have hnf_blk : ∀ S : Finset K[X], (∀ P ∈ S, P.Monic ∧ Irreducible P) →
        Squarefree (CP20.Divisor.block S) ∧ CP20.Divisor.primes (CP20.Divisor.block S) = S := by
      intro S hS
      have hSm : (CP20.Divisor.block S).Monic := monic_prod_of_monic S id (fun P hP => (hS P hP).1)
      have hb : CP20.Divisor.block S = S.val.prod := by rw [CP20.Divisor.block, Finset.prod_val]; rfl
      have hnf : normalizedFactors (CP20.Divisor.block S) = S.val := by
        rw [hb, normalizedFactors_prod_eq S.val (fun P hP => (hS P hP).2)]
        exact (Multiset.map_congr rfl (g := id) (fun P hP => (hS P hP).1.normalize_eq_self)).trans (Multiset.map_id _)
      refine ⟨(squarefree_iff_nodup_normalizedFactors hSm.ne_zero).mpr (hnf.symm ▸ S.nodup), ?_⟩
      unfold CP20.Divisor.primes; rw [hnf]; ext P; simp
    have hSAsq := (hnf_blk SA (fun P hP => hI'_props P (hSA hP))).1
    have hSBsq := (hnf_blk SB (fun P hP => hI'_props P (hSB hP))).1
    have hcop_block : ∀ (R : K[X]) (S : Finset K[X]), (∀ P ∈ S, Irreducible P ∧ ¬ P ∣ R) →
        IsCoprime R (CP20.Divisor.block S) := by
      intro R S hRS
      unfold CP20.Divisor.block
      exact IsCoprime.prod_right fun P hP => ((hRS P hP).1.coprime_iff_not_dvd.mpr (hRS P hP).2).symm
    have hcopA₀SA : IsCoprime A₀ (CP20.Divisor.block SA) :=
      hcop_block A₀ SA (fun P hP => ⟨(hI'_props P (hSA hP)).2, (hdisj₀ P (hSA hP)).1⟩)
    have hcopA₀SB : IsCoprime A₀ (CP20.Divisor.block SB) :=
      hcop_block A₀ SB (fun P hP => ⟨(hI'_props P (hSB hP)).2, (hdisj₀ P (hSB hP)).1⟩)
    have hcopB₀SA : IsCoprime B₀ (CP20.Divisor.block SA) :=
      hcop_block B₀ SA (fun P hP => ⟨(hI'_props P (hSA hP)).2, (hdisj₀ P (hSA hP)).2⟩)
    have hcopB₀SB : IsCoprime B₀ (CP20.Divisor.block SB) :=
      hcop_block B₀ SB (fun P hP => ⟨(hI'_props P (hSB hP)).2, (hdisj₀ P (hSB hP)).2⟩)
    have hcopSASB : IsCoprime (CP20.Divisor.block SA) (CP20.Divisor.block SB) := by
      unfold CP20.Divisor.block
      refine IsCoprime.prod_left fun P hPA => IsCoprime.prod_right fun Q hQB => ?_
      have hPi := (hI'_props P (hSA hPA)).2
      have hPm := (hI'_props P (hSA hPA)).1
      have hQi := (hI'_props Q (hSB hQB)).2
      have hQm := (hI'_props Q (hSB hQB)).1
      refine hPi.coprime_iff_not_dvd.mpr fun hPQ => ?_
      have hEq : P = Q := eq_of_monic_irred_dvd hPm hPi hQm hQi hPQ
      exact Finset.disjoint_left.mp hdisjAB hPA (hEq ▸ hQB)
    set A := A₀ * CP20.Divisor.block SA
    set B := B₀ * CP20.Divisor.block SB
    have hAm : A.Monic := hA₀m.mul hSAm
    have hBm : B.Monic := hB₀m.mul hSBm
    have hAsq : Squarefree A := squarefree_mul_of_coprime hA₀sq hSAsq hcopA₀SA
    have hBsq : Squarefree B := squarefree_mul_of_coprime hB₀sq hSBsq hcopB₀SB
    have hcopAB : IsCoprime A B := (hcop₀.mul_right hcopA₀SB).mul_left (hcopB₀SA.symm.mul_right hcopSASB)
    have hdegA : A.natDegree = A₀.natDegree + CP20.Divisor.weight SA := by
      rw [natDegree_mul hA₀m.ne_zero hSAm.ne_zero, hSAd]
    have hdegB : B.natDegree = B₀.natDegree + CP20.Divisor.weight SB := by
      rw [natDegree_mul hB₀m.ne_zero hSBm.ne_zero, hSBd]
    have hdegAB : A.natDegree + B.natDegree ≤ 3 * Z := by omega
    have hAB_deg : (A * B).natDegree ≤ n / 1000 := by
      rw [natDegree_mul hAm.ne_zero hBm.ne_zero]; omega
    exact two_color_moment_eq19 hC₈ hγ (by omega) hd1 hd2W hAm hAsq hBm hBsq hcopAB hdegAB
      (hunif8 n (d + B.natDegree) hn8 (by omega) (by omega) γ hγ (A * B)
        (hAm.mul hBm) (squarefree_mul_of_coprime hAsq hBsq hcopAB) hAB_deg)
  -- Helper: Markov truncation + Euler bound for any `I_low' ⊆ I_low`
  have h4j : 4 * j + 2 * R0 < Z := by omega
  -- Pointwise decomposition: "no upper-band and ≤ 1 low event" ≤ (0 low events) + ∑_{P₀ ∈ I_low} (P₀ ∣ L or P₀ ∣ Q and no other events)
  let evAll : K[X] → K[X] → ℝ := fun L Q =>
    if (∀ P ∈ I_up, ¬ P ∣ L) ∧ ((I_low).filter (fun P => P ∣ L ∨ P ∣ Q)).card ≤ 1 then 1 else 0
  let ev0 : K[X] → K[X] → ℝ := fun L Q =>
    (if (1 : K[X]) ∣ L ∧ (1 : K[X]) ∣ Q then (1 : ℝ) else 0) *
      (if ∀ P ∈ I_low ∪ I_up,
        (if P ∈ I_low then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
         else (if P ∣ L then 1 else 0)) = 0 then (1 : ℝ) else 0)
  let ev1L : K[X] → K[X] → K[X] → ℝ := fun P₀ L Q =>
    (if P₀ ∣ L ∧ (1 : K[X]) ∣ Q then (1 : ℝ) else 0) *
      (if ∀ P ∈ I_low.erase P₀ ∪ I_up,
        (if P ∈ I_low.erase P₀ then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
         else (if P ∣ L then 1 else 0)) = 0 then (1 : ℝ) else 0)
  let ev1Q : K[X] → K[X] → K[X] → ℝ := fun P₀ L Q =>
    (if (1 : K[X]) ∣ L ∧ P₀ ∣ Q then (1 : ℝ) else 0) *
      (if ∀ P ∈ I_low.erase P₀ ∪ I_up,
        (if P ∈ I_low.erase P₀ then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
         else (if P ∣ L then 1 else 0)) = 0 then (1 : ℝ) else 0)
  have hpt_decomp : ∀ L Q : K[X],
      evAll L Q ≤ ev0 L Q + ∑ P₀ ∈ I_low, (ev1L P₀ L Q + ev1Q P₀ L Q) := by
    intro L Q
    have hnn0 : 0 ≤ ev0 L Q := by dsimp only [ev0]; split_ifs <;> norm_num
    have hnn1 : ∀ P₀, 0 ≤ ev1L P₀ L Q + ev1Q P₀ L Q := fun P₀ => by
      dsimp only [ev1L, ev1Q]; split_ifs <;> norm_num
    dsimp only [evAll]
    split_ifs with hall
    · rcases hall with ⟨hno_up, hcard_le1⟩
      by_cases h0 : (I_low.filter (fun P => P ∣ L ∨ P ∣ Q)).card = 0
      · have hemp : ∀ P ∈ I_low, ¬ P ∣ L ∧ ¬ P ∣ Q := by
          intro P hP
          have hnot : P ∉ I_low.filter (fun P => P ∣ L ∨ P ∣ Q) := by
            rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty P
          simp only [Finset.mem_filter, hP, true_and, not_or] at hnot
          exact hnot
        have hev0_1 : ev0 L Q = 1 := by
          dsimp only [ev0]
          simp only [one_dvd, and_self, ↓reduceIte, one_mul]
          rw [ite_eq_left]
          intro P hP
          rcases Finset.mem_union.mp hP with hPl | hPu
          · have ⟨h1, h2⟩ := hemp P hPl; simp [hPl, h1, h2]
          · have hnot : P ∉ I_low := Finset.disjoint_right.mp hdisj_bands hPu
            simp [hnot, hno_up P hPu]
        have hsum_nn : 0 ≤ ∑ P₀ ∈ I_low, (ev1L P₀ L Q + ev1Q P₀ L Q) :=
          Finset.sum_nonneg fun P₀ _ => hnn1 P₀
        linarith
      · have hcard1 : (I_low.filter (fun P => P ∣ L ∨ P ∣ Q)).card = 1 := by omega
        obtain ⟨P₀, hP₀_eq⟩ := Finset.card_eq_one.mp hcard1
        have hP₀_mem : P₀ ∈ I_low.filter (fun P => P ∣ L ∨ P ∣ Q) := by rw [hP₀_eq]; simp
        obtain ⟨hP₀_low, hP₀_dvd⟩ := Finset.mem_filter.mp hP₀_mem
        have hother : ∀ P ∈ I_low.erase P₀ ∪ I_up,
            (if P ∈ I_low.erase P₀ then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
             else (if P ∣ L then 1 else 0)) = 0 := by
          intro P hP
          rcases Finset.mem_union.mp hP with hPl | hPu
          · obtain ⟨hne, hPl'⟩ := Finset.mem_erase.mp hPl
            have hnot : P ∉ I_low.filter (fun P => P ∣ L ∨ P ∣ Q) := by
              rw [hP₀_eq, Finset.mem_singleton]; exact hne
            simp only [Finset.mem_filter, hPl', true_and, not_or] at hnot
            simp [hPl, hnot.1, hnot.2]
          · have hnot : P ∉ I_low.erase P₀ := fun h =>
              Finset.disjoint_right.mp hdisj_bands hPu (Finset.mem_of_mem_erase h)
            simp [hnot, hno_up P hPu]
        have hP₀_ge1 : 1 ≤ ev1L P₀ L Q + ev1Q P₀ L Q := by
          dsimp only [ev1L, ev1Q]
          rcases hP₀_dvd with hPL | hPQ
          · have h1 : (if P₀ ∣ L ∧ (1 : K[X]) ∣ Q then (1 : ℝ) else 0) *
                (if ∀ P ∈ I_low.erase P₀ ∪ I_up,
                  (if P ∈ I_low.erase P₀ then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
                   else (if P ∣ L then 1 else 0)) = 0 then (1 : ℝ) else 0) = 1 := by
              rw [ite_eq_left ⟨hPL, one_dvd Q⟩, ite_eq_left hother, one_mul]
            have h2 : 0 ≤ (if (1 : K[X]) ∣ L ∧ P₀ ∣ Q then (1 : ℝ) else 0) *
                (if ∀ P ∈ I_low.erase P₀ ∪ I_up,
                  (if P ∈ I_low.erase P₀ then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
                   else (if P ∣ L then 1 else 0)) = 0 then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            linarith
          · have h2 : (if (1 : K[X]) ∣ L ∧ P₀ ∣ Q then (1 : ℝ) else 0) *
                (if ∀ P ∈ I_low.erase P₀ ∪ I_up,
                  (if P ∈ I_low.erase P₀ then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
                   else (if P ∣ L then 1 else 0)) = 0 then (1 : ℝ) else 0) = 1 := by
              rw [ite_eq_left ⟨one_dvd L, hPQ⟩, ite_eq_left hother, one_mul]
            have h1 : 0 ≤ (if P₀ ∣ L ∧ (1 : K[X]) ∣ Q then (1 : ℝ) else 0) *
                (if ∀ P ∈ I_low.erase P₀ ∪ I_up,
                  (if P ∈ I_low.erase P₀ then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
                   else (if P ∣ L then 1 else 0)) = 0 then (1 : ℝ) else 0) := by
              split_ifs <;> norm_num
            linarith
        have hsingle := Finset.single_le_sum (fun P₀ _ => hnn1 P₀) hP₀_low
        linarith
    · linarith [Finset.sum_nonneg (s := I_low) fun P₀ _ => hnn1 P₀]
  -- Apply `measureM` monotonicity and linearity
  have hM_decomp :
      measureM K γ n d evAll ≤
        measureM K γ n d ev0 +
        ∑ P₀ ∈ I_low, (measureM K γ n d (ev1L P₀) + measureM K γ n d (ev1Q P₀)) := by
    have h1 := measureM_mono (γ := γ) (n := n) (d := d)
      (H₁ := evAll) (H₂ := fun L Q => ev0 L Q + ∑ P₀ ∈ I_low, (ev1L P₀ L Q + ev1Q P₀ L Q))
      fun F _ L _ => hpt_decomp L (monicY γ F / L)
    have hsum_M : ∀ S : Finset K[X],
        measureM K γ n d (fun L Q => ∑ P₀ ∈ S, (ev1L P₀ L Q + ev1Q P₀ L Q)) =
          ∑ P₀ ∈ S, (measureM K γ n d (ev1L P₀) + measureM K γ n d (ev1Q P₀)) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp [measureM]
      | @insert a s ha ih =>
        have hfun : (fun L Q => ∑ P₀ ∈ insert a s, (ev1L P₀ L Q + ev1Q P₀ L Q)) =
            (fun L Q => (ev1L a L Q + ev1Q a L Q) + ∑ P₀ ∈ s, (ev1L P₀ L Q + ev1Q P₀ L Q)) := by
          ext L Q; rw [Finset.sum_insert ha]
        rw [hfun, measureM_add, measureM_add, ih, Finset.sum_insert ha]
    rw [measureM_add, hsum_M] at h1
    exact h1
  -- Common upper factor `U_fac := (3W + 1) / (R0 + 1) ≤ 4 * (3 * 10^8) * W / n`
  have hU_fac : (3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1) ≤ 4 * (3 * 10 ^ 8 : ℝ) * ((W : ℝ) / (n : ℝ)) := by
    have h3W1 : 3 * (W : ℝ) + 1 ≤ 4 * (W : ℝ) := by
      have : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
      linarith
    have hR0_pos : (0 : ℝ) < (R0 : ℝ) + 1 := by positivity
    calc
      (3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1)
          ≤ (4 * (W : ℝ)) / ((R0 : ℝ) + 1) := div_le_div_of_nonneg_right h3W1 hR0_pos.le
      _ ≤ (4 * (W : ℝ)) / ((n : ℝ) / (3 * 10 ^ 8 : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hR0_real
      _ = 4 * (3 * 10 ^ 8 : ℝ) * ((W : ℝ) / (n : ℝ)) := by field_simp [hn_pos.ne']
  -- Common Euler low-band factor
  have hlow_euler := (euler_prod_two_color_bands (K := K) (j := j) (W := W) (R0 := R0) (by omega)).1
  -- Transfer error bound: `err_atom := (2 * q^Z)^2 * 3^(4Z) * err19`
  let err_atom : ℝ := (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err19
  -- Bound `measureM ev0`
  have hM0 : measureM K γ n d ev0 ≤
      2 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2 + err_atom := by
    have hs0 := two_color_sieve_fixed_atom hγ (by omega) I_low I_up hI_low_props hI_up_props
      hdisj_bands 1 1 monic_one squarefree_one monic_one squarefree_one isCoprime_one_left
      (fun P hP => by
        have ⟨hPm, hPi⟩ := (Finset.mem_union.mp hP).elim (hI_low_props P) (hI_up_props P)
        exact ⟨fun h => hPi.not_isUnit (isUnit_of_dvd_one h), fun h => hPi.not_isUnit (isUnit_of_dvd_one h)⟩)
      herr19_nn (hmom_gen 1 1 monic_one squarefree_one monic_one squarefree_one isCoprime_one_left
        (by simp) I_low (Finset.Subset.refl _) (fun P hP => by
          have ⟨_, hPi⟩ := (Finset.mem_union.mp hP).elim (hI_low_props P) (hI_up_props P)
          exact ⟨fun h => hPi.not_isUnit (isUnit_of_dvd_one h), fun h => hPi.not_isUnit (isUnit_of_dvd_one h)⟩))
    obtain ⟨hB0_pos, hB0⟩ := two_color_sieve_B0_inv_le (K := K) (W := W) (R0 := R0) (Z := Z)
      (by omega) (by omega) h4j (Finset.Subset.refl I_low)
    have hdens1 : sqfDensity K (1 * 1) ≤ 1 := (sqfDensity_bounds K _).2
    have hmain0 : sqfDensity K (1 * 1) / sieveB0 (fun P =>
        if P ∈ I_low then twoColorProb (Fintype.card K) P.natDegree
        else 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1))
        ((I_low ∪ I_up).powerset.filter (fun R => CP20.Divisor.weight R ≤ Z)) ≤
        2 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2 := by
      calc
        sqfDensity K (1 * 1) / _ = sqfDensity K (1 * 1) * (1 / _) := by rw [div_eq_mul_inv, one_div]
        _ ≤ 1 * (1 / _) := mul_le_mul_of_nonneg_right hdens1 hB0_pos
        _ = 1 / _ := one_mul _
        _ ≤ 2 * (∏ P ∈ I_low, (1 - twoColorProb (Fintype.card K) P.natDegree)) *
              (Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1))) := hB0
        _ ≤ 2 * (Real.exp 12 / ((j : ℝ) + 1) ^ 2) *
              (Real.exp 12 * (4 * (3 * 10 ^ 8 : ℝ) * ((W : ℝ) / (n : ℝ)))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hlow_euler (by norm_num))
                (mul_le_mul_of_nonneg_left hU_fac (by positivity))
                (by positivity) (by positivity)
        _ = 2 * (Real.exp 12 * Real.exp 12) * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2 := by ring
        _ = 2 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2 := by
              rw [← Real.exp_add]; norm_num
    exact hs0.trans (add_le_add hmain0 le_rfl)
  -- Bound each `measureM (ev1L P₀) + measureM (ev1Q P₀)` for `P₀ ∈ I_low`
  have hM1_each : ∀ P₀ ∈ I_low,
      measureM K γ n d (ev1L P₀) + measureM K γ n d (ev1Q P₀) ≤
        twoColorProb (Fintype.card K) P₀.natDegree *
          (6 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2) +
        2 * err_atom := by
    intro P₀ hP₀
    have hP₀m := (mem_irreduciblesUpTo.mp hP₀).1
    have hP₀i := (mem_irreduciblesUpTo.mp hP₀).2.1
    have hP₀d1 := (mem_irreduciblesUpTo.mp hP₀).2.2.1
    have hP₀dj := (mem_irreduciblesUpTo.mp hP₀).2.2.2
    have hP₀dZ : P₀.natDegree ≤ Z := by omega
    have hI_er_sub : I_low.erase P₀ ⊆ I_low := Finset.erase_subset _ _
    have hdisj_er : Disjoint (I_low.erase P₀) I_up := Disjoint.mono_left hI_er_sub hdisj_bands
    have hP_ndvd : ∀ P ∈ I_low.erase P₀ ∪ I_up, ¬ P ∣ P₀ ∧ ¬ P ∣ (1 : K[X]) := by
      intro P hP
      have ⟨hPm, hPi⟩ := (Finset.mem_union.mp hP).elim
        (fun h => hI_low_props P (hI_er_sub h)) (hI_up_props P)
      refine ⟨fun hPP₀ => ?_, fun h => hPi.not_isUnit (isUnit_of_dvd_one h)⟩
      have hEq : P = P₀ := eq_of_monic_irred_dvd hPm hPi hP₀m hP₀i hPP₀
      rcases Finset.mem_union.mp hP with hPl | hPu
      · exact (Finset.mem_erase.mp hPl).1 hEq
      · exact Finset.disjoint_left.mp hdisj_bands hP₀ (hEq ▸ hPu)
    have hsL := two_color_sieve_fixed_atom hγ (by omega) (I_low.erase P₀) I_up
      (fun P hP => hI_low_props P (hI_er_sub hP)) hI_up_props hdisj_er
      P₀ 1 hP₀m hP₀i.squarefree monic_one squarefree_one isCoprime_one_right hP_ndvd herr19_nn
      (hmom_gen P₀ 1 hP₀m hP₀i.squarefree monic_one squarefree_one isCoprime_one_right
        (by simpa using hP₀dZ) (I_low.erase P₀) hI_er_sub hP_ndvd)
    have hsQ := two_color_sieve_fixed_atom hγ (by omega) (I_low.erase P₀) I_up
      (fun P hP => hI_low_props P (hI_er_sub hP)) hI_up_props hdisj_er
      1 P₀ monic_one squarefree_one hP₀m hP₀i.squarefree isCoprime_one_left
      (fun P hP => ⟨(hP_ndvd P hP).2, (hP_ndvd P hP).1⟩) herr19_nn
      (hmom_gen 1 P₀ monic_one squarefree_one hP₀m hP₀i.squarefree isCoprime_one_left
        (by simpa using hP₀dZ) (I_low.erase P₀) hI_er_sub (fun P hP => ⟨(hP_ndvd P hP).2, (hP_ndvd P hP).1⟩))
    obtain ⟨hB0_nn, hB0_er⟩ := two_color_sieve_B0_inv_le (K := K) (W := W) (R0 := R0) (Z := Z)
      (by omega) (by omega) h4j hI_er_sub
    have hprod_er : ∏ P ∈ I_low.erase P₀, (1 - twoColorProb (Fintype.card K) P.natDegree) ≤
        3 * (Real.exp 12 / ((j : ℝ) + 1) ^ 2) := by
      have hfac := Finset.mul_prod_erase I_low (fun P => 1 - twoColorProb (Fintype.card K) P.natDegree) hP₀
      have hp23 := (two_color_prob_bounds hq hP₀d1).1.2
      have hpos1 : 0 < 1 - twoColorProb (Fintype.card K) P₀.natDegree := by linarith
      have hinv3 : 1 / (1 - twoColorProb (Fintype.card K) P₀.natDegree) ≤ 3 :=
        (two_color_prob_bounds hq hP₀d1).2.1.1
      have heq : ∏ P ∈ I_low.erase P₀, (1 - twoColorProb (Fintype.card K) P.natDegree) =
          (1 / (1 - twoColorProb (Fintype.card K) P₀.natDegree)) *
            ∏ P ∈ I_low, (1 - twoColorProb (Fintype.card K) P.natDegree) := by
        rw [← hfac]; field_simp [hpos1.ne']
      rw [heq]
      exact mul_le_mul hinv3 hlow_euler (Finset.prod_nonneg fun P hP => by
        have := (two_color_prob_bounds hq (mem_irreduciblesUpTo.mp hP).2.2.1).1.2; linarith) (by norm_num)
    have hdens_P₀ : sqfDensity K P₀ ≤ 1 / ((Fintype.card K : ℝ) ^ P₀.natDegree + 1) := by
      have h1 : sqfDensity K (1 * P₀) = sqfDensity K 1 * (1 / ((Fintype.card K : ℝ) ^ P₀.natDegree + 1)) :=
        sqfDensity_mul_prime monic_one hP₀m hP₀i (fun h => hP₀i.not_isUnit (isUnit_of_dvd_one h))
      rw [one_mul] at h1
      rw [h1]
      exact mul_le_of_le_one_left (by positivity) (sqfDensity_bounds K 1).2
    have hmain_er :
        (sqfDensity K (P₀ * 1) + sqfDensity K (1 * P₀)) /
          sieveB0 (fun P =>
            if P ∈ I_low.erase P₀ then twoColorProb (Fintype.card K) P.natDegree
            else 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1))
            ((I_low.erase P₀ ∪ I_up).powerset.filter (fun R => CP20.Divisor.weight R ≤ Z)) ≤
        twoColorProb (Fintype.card K) P₀.natDegree *
          (6 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2) := by
      rw [mul_one, one_mul]
      have hsum_d : sqfDensity K P₀ + sqfDensity K P₀ ≤ twoColorProb (Fintype.card K) P₀.natDegree := by
        unfold twoColorProb
        have h2eq : 2 / ((Fintype.card K : ℝ) ^ P₀.natDegree + 1) =
            1 / ((Fintype.card K : ℝ) ^ P₀.natDegree + 1) + 1 / ((Fintype.card K : ℝ) ^ P₀.natDegree + 1) := by ring
        linarith
      have hB0_er_le : 1 / sieveB0 (fun P =>
            if P ∈ I_low.erase P₀ then twoColorProb (Fintype.card K) P.natDegree
            else 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1))
            ((I_low.erase P₀ ∪ I_up).powerset.filter (fun R => CP20.Divisor.weight R ≤ Z)) ≤
          6 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2 := by
        calc
          1 / _ ≤ 2 * (∏ P ∈ I_low.erase P₀, (1 - twoColorProb (Fintype.card K) P.natDegree)) *
                (Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1))) := hB0_er
          _ ≤ 2 * (3 * (Real.exp 12 / ((j : ℝ) + 1) ^ 2)) *
                (Real.exp 12 * (4 * (3 * 10 ^ 8 : ℝ) * ((W : ℝ) / (n : ℝ)))) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hprod_er (by norm_num))
                  (mul_le_mul_of_nonneg_left hU_fac (by positivity))
                  (by positivity) (by positivity)
          _ = 6 * (Real.exp 12 * Real.exp 12) * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2 := by ring
          _ = 6 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2 := by
                rw [← Real.exp_add]; norm_num
      rw [div_eq_mul_inv, ← one_div]
      exact mul_le_mul hsum_d hB0_er_le hB0_nn (by unfold twoColorProb; positivity)
    have hsum_er : measureM K γ n d (ev1L P₀) + measureM K γ n d (ev1Q P₀) ≤
        (sqfDensity K (P₀ * 1) + sqfDensity K (1 * P₀)) /
          sieveB0 (fun P =>
            if P ∈ I_low.erase P₀ then twoColorProb (Fintype.card K) P.natDegree
            else 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1))
            ((I_low.erase P₀ ∪ I_up).powerset.filter (fun R => CP20.Divisor.weight R ≤ Z)) +
        2 * err_atom := by
      have hadd := add_le_add hsL hsQ
      rw [add_div]
      linarith
    linarith
  -- Sum over `P₀ ∈ I_low` using `∑_{P₀ ∈ I_low} twoColorProb ≤ 2 * (1 + log(j + 1))`
  have hsum_p : ∑ P₀ ∈ I_low, twoColorProb (Fintype.card K) P₀.natDegree ≤
      2 * (1 + Real.log ((j : ℝ) + 1)) := by
    rw [sum_irreduciblesUpTo_by_deg]
    linarith [(mertens_two_color_sum K j).2, (harmonicSum_log_bounds j).2]
  have hM1_tot : ∑ P₀ ∈ I_low, (measureM K γ n d (ev1L P₀) + measureM K γ n d (ev1Q P₀)) ≤
      2 * (1 + Real.log ((j : ℝ) + 1)) *
        (6 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2) +
      2 * (I_low.card : ℝ) * err_atom := by
    calc
      ∑ P₀ ∈ I_low, (measureM K γ n d (ev1L P₀) + measureM K γ n d (ev1Q P₀))
          ≤ ∑ P₀ ∈ I_low,
              (twoColorProb (Fintype.card K) P₀.natDegree *
                (6 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2) +
              2 * err_atom) := Finset.sum_le_sum hM1_each
      _ = (∑ P₀ ∈ I_low, twoColorProb (Fintype.card K) P₀.natDegree) *
            (6 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2) +
          2 * (I_low.card : ℝ) * err_atom := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 2 * (1 + Real.log ((j : ℝ) + 1)) *
            (6 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2) +
          2 * (I_low.card : ℝ) * err_atom := by
            gcongr
  -- Show the total transfer error `(1 + 2 * I_low.card) * err_atom` is `≤ 20 * (C₈ + 1) * (W / n) / (j + 1)^2`
  have herr_tot : (1 + 2 * (I_low.card : ℝ)) * err_atom ≤
      20 * (C₈ + 1) * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 :=
    two_color_sieve_transfer_err_le hC₈ hW1 hjW h2Wn rfl h2W3Z hpow12
  -- Final assembly of Step D!
  have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.log ((j : ℝ) + 1) := by
    have : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
    linarith
  set Qfac : ℝ := ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2
  set Efac : ℝ := Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ))
  have h0_mul : 2 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2 ≤
      2 * Efac * Qfac := by
    have hnn : 0 ≤ 2 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2 := by positivity
    have h1 := le_mul_of_one_le_right hnn hlog_ge1
    have heq : 2 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2 *
        (1 + Real.log ((j : ℝ) + 1)) = 2 * Efac * Qfac := by
      dsimp only [Efac, Qfac]; ring
    linarith
  have h1_rew :
      2 * (1 + Real.log ((j : ℝ) + 1)) *
        (6 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2) =
      12 * Efac * Qfac := by
    dsimp only [Efac, Qfac]; ring
  have herr_rew : (1 + 2 * (I_low.card : ℝ)) * err_atom ≤ 20 * (C₈ + 1) * Qfac := by
    have : 20 * (C₈ + 1) * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 =
        20 * (C₈ + 1) * Qfac := by dsimp only [Qfac]; ring
    linarith
  have hgoal_rew : C₂₀ * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 =
      (2 * Efac + 12 * Efac + 20 * (C₈ + 1)) * Qfac := by
    dsimp only [C₂₀, C_main, Efac, Qfac]; ring
  change measureM K γ n d evAll ≤ _
  rw [hgoal_rew]
  have hsum_err : err_atom + 2 * (I_low.card : ℝ) * err_atom = (1 + 2 * (I_low.card : ℝ)) * err_atom := by ring
  linarith [hM_decomp, hM0, hM1_tot, h0_mul, h1_rew, herr_rew]

end StepD

/-! ### Section 5 (Step E): Uniform Term `O_q(W/n)` and Nonpositive `d ≤ 0` Extension `O_q(K_*^3/n)` (`CP20-Q4 §8`) -/

section StepE

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- `Z`-rough Möbius average `bRough K Z m = q^(-m) * ∑_{V ∈ roughMonics K Z m} μ(V)` (`CP20-Q4 §8`). -/
def bRough (K : Type) [Field K] [Fintype K] (Z m : ℕ) : ℝ :=
  (1 / (Fintype.card K : ℝ) ^ m) * ∑ V ∈ roughMonics K Z m, (CP20.mobius V : ℝ)

omit [CharP K 2] in
lemma sum_roughMonics_mobius_eq_roughSqfMonics (Z m : ℕ) :
    ∑ V ∈ roughMonics K Z m, (CP20.mobius V : ℝ) =
      ∑ V ∈ roughSqfMonics K Z m, (CP20.mobius V : ℝ) := by
  have hfilt : roughSqfMonics K Z m = (roughMonics K Z m).filter Squarefree := by
    ext V; simp only [roughSqfMonics, roughMonics, sqfMonics, Finset.mem_filter]; tauto
  rw [hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun V _ => ?_
  by_cases hsq : Squarefree V
  · simp [hsq]
  · simp [hsq, CP20.mobius_of_not_squarefree hsq]

omit [CharP K 2] in
/-- Abel summation by parts on `Icc 1 M`:
`∑_{d=1}^M w(d) * (b(n + d) - b(n + d - 1)) = w(M) * b(n + M) - w(0) * b(n) - ∑_{d=0}^{M-1} (w(d+1) - w(d)) * b(n + d)`. -/
lemma abel_sum_diff (n M : ℕ) (w b : ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 1 M, w d * (b (n + d) - b (n + d - 1)) =
      w M * b (n + M) - w 0 * b n - ∑ d ∈ Finset.range M, (w (d + 1) - w d) * b (n + d) := by
  induction M with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot, ih, Finset.sum_range_succ,
      show n + (k + 1) - 1 = n + k by omega]
    ring

omit [CharP K 2] in
/-- For `U ∈ sqfMonics K s` with `s < Z` and `V ∈ roughSqfMonics K Z m`,
`U` and `V` are coprime, `U * V` is squarefree, `smallPart Z (U * V) = U`, and `largePart Z (U * V) = V`. -/
lemma smooth_rough_coprime_decomp {Z s m : ℕ} (hsZ : s < Z)
    {U V : K[X]} (hU : U ∈ sqfMonics K s) (hV : V ∈ roughSqfMonics K Z m) :
    IsCoprime U V ∧ Squarefree (U * V) ∧
    smallPart Z (U * V) = U ∧ largePart Z (U * V) = V := by
  obtain ⟨hUm, hUd, hUsq⟩ := mem_sqfMonics.mp hU
  obtain ⟨hVsqf, hVrough⟩ := Finset.mem_filter.mp hV
  obtain ⟨hVm, _, hVsq⟩ := mem_sqfMonics.mp hVsqf
  have hU_small : ∀ P ∈ CP20.Divisor.primes U, P.natDegree ≤ Z := by
    intro P hP
    obtain ⟨_, _, hPU⟩ := (CP20.Divisor.mem_primes hUm.ne_zero).mp hP
    have hle := natDegree_le_of_dvd hPU hUm.ne_zero
    omega
  have hV_large : ∀ P ∈ CP20.Divisor.primes V, Z < P.natDegree := by
    intro P hP
    obtain ⟨hPi, hPm, hPV⟩ := (CP20.Divisor.mem_primes hVm.ne_zero).mp hP
    by_contra hle
    exact hVrough P hPm hPi (by omega) hPV
  have hcop : IsCoprime U V := by
    rw [← CP20.Divisor.squarefree_block hUm hUsq]
    unfold CP20.Divisor.block
    refine IsCoprime.prod_left fun P hP => ?_
    obtain ⟨hPi, hPm, _⟩ := (CP20.Divisor.mem_primes hUm.ne_zero).mp hP
    exact hPi.coprime_iff_not_dvd.mpr (hVrough P hPm hPi (hU_small P hP))
  have hsq : Squarefree (U * V) := squarefree_mul_of_coprime hUsq hVsq hcop
  have hpr_uv := (primes_mul_of_squarefree hUm hVm hsq).2
  have hsm_eq : smallPrimes Z (U * V) = CP20.Divisor.primes U := by
    ext P
    simp only [smallPrimes, Finset.mem_filter, hpr_uv, Finset.mem_union]
    constructor
    · rintro ⟨hPU | hPV, hdeg⟩
      · exact hPU
      · have := hV_large P hPV; omega
    · intro hPU; exact ⟨Or.inl hPU, hU_small P hPU⟩
  have hlg_eq : largePrimes Z (U * V) = CP20.Divisor.primes V := by
    ext P
    simp only [largePrimes, Finset.mem_filter, hpr_uv, Finset.mem_union]
    constructor
    · rintro ⟨hPU | hPV, hdeg⟩
      · have := hU_small P hPU; omega
      · exact hPV
    · intro hPV; exact ⟨Or.inr hPV, hV_large P hPV⟩
  refine ⟨hcop, hsq, ?_, ?_⟩
  · unfold smallPart; rw [hsm_eq]; exact CP20.Divisor.squarefree_block hUm hUsq
  · unfold largePart; rw [hlg_eq]; exact CP20.Divisor.squarefree_block hVm hVsq

omit [CharP K 2] in
/-- Exact identity for the uniform term on `remSqf K Z Kstar n d` (`CP20-Q4 §8`, line 297):
when `1 ≤ d`, `1 ≤ Kstar`, and `d + Kstar ≤ Z`,
`q^(-(n+d)) * ∑_{L ∈ remSqf K Z Kstar n d} μ(L) = bRough K Z (n + d) - bRough K Z (n + d - 1)`. -/
theorem remSqf_uniform_single_d_eq {Z Kstar n d : ℕ}
    (hd1 : 1 ≤ d) (hK1 : 1 ≤ Kstar) (hT_le_Z : d + Kstar ≤ Z) (hT_le_nd : d + Kstar ≤ n + d) :
    (1 / (Fintype.card K : ℝ) ^ (n + d)) *
      ∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ) =
      bRough K Z (n + d) - bRough K Z (n + d - 1) := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  set T := d + Kstar
  -- Bijection `remSqf K Z Kstar n d ≃ Σ s ∈ range T, sqfMonics K s ×ˢ roughSqfMonics K Z (n + d - s)`
  let tFam : ℕ → Finset (K[X] × K[X]) := fun s => sqfMonics K s ×ˢ roughSqfMonics K Z (n + d - s)
  have hbij :
      ∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ) =
        ∑ s ∈ Finset.range T,
          (∑ U ∈ sqfMonics K s, (CP20.mobius U : ℝ)) *
          (∑ V ∈ roughSqfMonics K Z (n + d - s), (CP20.mobius V : ℝ)) := by
    have h1 :
        ∑ s ∈ Finset.range T,
          (∑ U ∈ sqfMonics K s, (CP20.mobius U : ℝ)) *
          (∑ V ∈ roughSqfMonics K Z (n + d - s), (CP20.mobius V : ℝ)) =
        ∑ t ∈ (Finset.range T).sigma tFam, (CP20.mobius (t.2.1 * t.2.2) : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsZ : s < Z := lt_of_lt_of_le (Finset.mem_range.mp hs) hT_le_Z
      dsimp only [tFam]
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun V hV => ?_
      have hsq := (smooth_rough_coprime_decomp hsZ hU hV).2.1
      rw [CP20.mobius_mul hsq, Int.cast_mul]
    rw [h1]
    symm
    refine Finset.sum_bij (fun t _ => t.2.1 * t.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨s, ⟨U, V⟩⟩ ht
      rcases Finset.mem_sigma.mp ht with ⟨hs, hp⟩
      dsimp only [tFam] at hs hp
      rcases Finset.mem_product.mp hp with ⟨hU, hV⟩
      have hsT : s < T := Finset.mem_range.mp hs
      have hsZ : s < Z := lt_of_lt_of_le hsT hT_le_Z
      obtain ⟨_, hsq, hsm, _⟩ := smooth_rough_coprime_decomp hsZ hU hV
      obtain ⟨hUm, hUd, _⟩ := mem_sqfMonics.mp hU
      obtain ⟨hVm, hVd, _⟩ := mem_sqfMonics.mp (Finset.mem_filter.mp hV).1
      refine Finset.mem_filter.mpr ⟨mem_sqfMonics.mpr ⟨hUm.mul hVm, ?_, hsq⟩, ?_⟩
      · rw [natDegree_mul hUm.ne_zero hVm.ne_zero, hUd, hVd]; omega
      · rw [hsm, hUd]; exact hsT
    · rintro ⟨s₁, ⟨U₁, V₁⟩⟩ ht₁ ⟨s₂, ⟨U₂, V₂⟩⟩ ht₂ hEq
      dsimp only at hEq
      rcases Finset.mem_sigma.mp ht₁ with ⟨hs₁, hp₁⟩
      dsimp only [tFam] at hs₁ hp₁
      rcases Finset.mem_product.mp hp₁ with ⟨hU₁, hV₁⟩
      rcases Finset.mem_sigma.mp ht₂ with ⟨hs₂, hp₂⟩
      dsimp only [tFam] at hs₂ hp₂
      rcases Finset.mem_product.mp hp₂ with ⟨hU₂, hV₂⟩
      dsimp only at hU₁ hV₁ hU₂ hV₂
      have hs₁Z : s₁ < Z := lt_of_lt_of_le (Finset.mem_range.mp hs₁) hT_le_Z
      have hs₂Z : s₂ < Z := lt_of_lt_of_le (Finset.mem_range.mp hs₂) hT_le_Z
      obtain ⟨_, _, hsm₁, hlg₁⟩ := smooth_rough_coprime_decomp hs₁Z hU₁ hV₁
      obtain ⟨_, _, hsm₂, hlg₂⟩ := smooth_rough_coprime_decomp hs₂Z hU₂ hV₂
      have hUeq : U₁ = U₂ := by rw [← hsm₁, ← hsm₂, hEq]
      have hVeq : V₁ = V₂ := by rw [← hlg₁, ← hlg₂, hEq]
      have hseq : s₁ = s₂ := by
        rw [← (mem_sqfMonics.mp hU₁).2.1, ← (mem_sqfMonics.mp hU₂).2.1, hUeq]
      subst hseq; subst hUeq; subst hVeq; rfl
    · intro L hL
      obtain ⟨hLsqf, hLlt⟩ := Finset.mem_filter.mp hL
      obtain ⟨hLm, hLd, hLsq⟩ := mem_sqfMonics.mp hLsqf
      obtain ⟨hUm, hUsq, hVm, hVsq, _, _, hdeg_sum⟩ := smallPart_largePart_props (Z := Z) hLm hLsq
      set U := smallPart Z L
      set V := largePart Z L
      set s := U.natDegree
      have hU_mem : U ∈ sqfMonics K s := mem_sqfMonics.mpr ⟨hUm, rfl, hUsq⟩
      have hV_rough : V ∈ roughSqfMonics K Z (n + d - s) := by
        refine Finset.mem_filter.mpr ⟨mem_sqfMonics.mpr ⟨hVm, by omega, hVsq⟩, ?_⟩
        intro P hPm hPi hPdeg hPV
        have hPpr : P ∈ CP20.Divisor.primes V := (CP20.Divisor.mem_primes hVm.ne_zero).mpr ⟨hPi, hPm, hPV⟩
        have hVpr : CP20.Divisor.primes V = largePrimes Z L := by
          have hbp := CP20.Divisor.block_props hLm (Finset.filter_subset _ _ : largePrimes Z L ⊆ CP20.Divisor.primes L)
          change (normalizedFactors (CP20.Divisor.block (largePrimes Z L))).toFinset = largePrimes Z L
          unfold largePrimes
          rw [hbp.2.2.1]; ext Q; simp
        rw [hVpr] at hPpr
        have hgt := (Finset.mem_filter.mp hPpr).2
        omega
      refine ⟨⟨s, (U, V)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hLlt,
        Finset.mem_product.mpr ⟨hU_mem, hV_rough⟩⟩, smallPart_mul_largePart hLm hLsq⟩
  rw [hbij]
  have hmu_eval : ∀ s, (∑ U ∈ sqfMonics K s, (CP20.mobius U : ℝ)) = (CP20.Divisor.muSum K s : ℝ) := by
    intro s
    have h := sum_sqfMonics_mobius_eq_muSum (K := K) s
    exact_mod_cast h
  simp_rw [hmu_eval]
  -- Only `s = 0` (`muSum = 1`) and `s = 1` (`muSum = -q`) survive since `2 ≤ T`.
  have hT2 : 2 ≤ T := by omega
  have h0_mem : 0 ∈ Finset.range T := Finset.mem_range.mpr (by omega)
  have h1_mem : 1 ∈ (Finset.range T).erase 0 := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h1_mem]
  have hrest : ∑ s ∈ ((Finset.range T).erase 0).erase 1,
      (CP20.Divisor.muSum K s : ℝ) * ∑ V ∈ roughSqfMonics K Z (n + d - s), (CP20.mobius V : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    have hne1 := (Finset.mem_erase.mp hs).1
    have hne0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
    have hs2 : 2 ≤ s := by omega
    rw [CP20.Divisor.complete_cancellation K hs2, Int.cast_zero, zero_mul]
  rw [hrest, add_zero, Nat.sub_zero, CP20.Divisor.muSum_zero, CP20.Divisor.muSum_one]
  simp only [Int.cast_one, one_mul, Int.cast_neg, Int.cast_natCast, neg_mul]
  rw [← sum_roughMonics_mobius_eq_roughSqfMonics, ← sum_roughMonics_mobius_eq_roughSqfMonics]
  unfold bRough
  have hpow : (Fintype.card K : ℝ) ^ (n + d) =
      (Fintype.card K : ℝ) * (Fintype.card K : ℝ) ^ (n + d - 1) := by
    rw [← pow_succ', show n + d - 1 + 1 = n + d by omega]
  rw [mul_add, mul_neg, ← sub_eq_add_neg]
  congr 1
  rw [hpow]
  have hq_ne : (Fintype.card K : ℝ) ≠ 0 := hq_pos.ne'
  have hq1_ne : (Fintype.card K : ℝ) ^ (n + d - 1) ≠ 0 := (pow_pos hq_pos _).ne'
  field_simp [hq_ne, hq1_ne]

omit [CharP K 2] in
/-- **Step E1 (`uniform_term_bound`)**:
The weighted uniform term on `remSqf` over `1 ≤ d ≤ 2 W` is `≤ 32 * exp(4) * W / (Z + 1)`. -/
theorem uniform_term_bound {W Z Kstar n : ℕ}
    (hW1 : 1 ≤ W) (hK1 : 1 ≤ Kstar) (h2WKZ : 2 * W + Kstar ≤ Z) (h2Zn : 2 * Z ≤ n) :
    |∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) *
      ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
        ∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ))| ≤
      32 * Real.exp 4 * (W : ℝ) / ((Z : ℝ) + 1) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hrew :
      ∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) *
        ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
          ∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ)) =
      ∑ d ∈ Finset.Icc 1 (2 * W),
        g (W : ℝ) (d : ℝ) * (bRough K Z (n + d) - bRough K Z (n + d - 1)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, hd2W⟩ := Finset.mem_Icc.mp hd
    rw [remSqf_uniform_single_d_eq hd1 hK1 (by omega) (by omega)]
  rw [hrew, abel_sum_diff n (2 * W) (fun d => g (W : ℝ) (d : ℝ)) (bRough K Z)]
  have hg0 : g (W : ℝ) ((0 : ℕ) : ℝ) = 0 := by
    rw [Nat.cast_zero, g_eq_self hW_pos (by simp [hW_pos.le])]
  have hg2W : g (W : ℝ) ((2 * W : ℕ) : ℝ) = 0 := by
    apply g_eq_zero hW_pos
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    push_cast; linarith
  rw [hg0, hg2W, zero_mul, zero_mul, sub_zero, zero_sub, abs_neg]
  calc
    |∑ d ∈ Finset.range (2 * W), (g (W : ℝ) ((d + 1 : ℕ) : ℝ) - g (W : ℝ) (d : ℝ)) * bRough K Z (n + d)|
        ≤ ∑ d ∈ Finset.range (2 * W),
            |(g (W : ℝ) ((d + 1 : ℕ) : ℝ) - g (W : ℝ) (d : ℝ)) * bRough K Z (n + d)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.range (2 * W), (2 * (8 * Real.exp 4 / ((Z : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [abs_mul]
          have hlip : |g (W : ℝ) ((d + 1 : ℕ) : ℝ) - g (W : ℝ) (d : ℝ)| ≤ 2 := by
            have h1 := g_lipschitz hW_pos ((d + 1 : ℕ) : ℝ) (d : ℝ)
            have h2 : |((d + 1 : ℕ) : ℝ) - (d : ℝ)| = 1 := by push_cast; norm_num
            linarith
          have hb : |bRough K Z (n + d)| ≤ 8 * Real.exp 4 / ((Z : ℝ) + 1) :=
            rough_mobius_mean_bound K (by omega : 2 * Z ≤ n + d)
          exact mul_le_mul hlip hb (abs_nonneg _) (by norm_num)
    _ = ((2 * W : ℕ) : ℝ) * (2 * (8 * Real.exp 4 / ((Z : ℝ) + 1))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 32 * Real.exp 4 * (W : ℝ) / ((Z : ℝ) + 1) := by push_cast; ring

/-- The nonpositive-degree absolute divisor sum on `Y = monicY γ F` (`CP20-Q4 §8`, line 305):
sum of `|g W (deg(U*V) - n)|` over all `V_set ⊆ largePrimes Z Y₀` (`weight V_set > n - Kstar`)
and `U_set ⊆ smallPrimes Z Y₀` with `weight V_set + weight U_set ≤ n`. -/
def nonposAbsSum (γ : K) (Z Kstar W n : ℕ) (F : K[X]) : ℝ :=
  ∑ V_set ∈ (largePrimes Z (monicY γ F)).powerset.filter (fun S => n - Kstar < CP20.Divisor.weight S),
    ∑ U_set ∈ (smallPrimes Z (monicY γ F)).powerset.filter
        (fun T => CP20.Divisor.weight V_set + CP20.Divisor.weight T ≤ n),
      |g (W : ℝ) (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (n : ℝ))|

/-- **Step E2 (`nonpos_extension_bound`)**:
The average of `nonposAbsSum` over `polyBox K γ n` is `≤ 16 * exp(4) * K_*^3 / (Z + 1)`. -/
theorem nonpos_extension_bound {γ : K} (hγ : γ ≠ 0) {W Z Kstar n : ℕ}
    (hn1 : 1 ≤ n) (hW1 : 1 ≤ W) (hKn : Kstar ≤ n) (h2Z : 2 * Z ≤ n - 2 * Kstar) (hKZ : Kstar ≤ Z) :
    finAvg (polyBox K γ n) (nonposAbsSum γ Z Kstar W n) ≤
      16 * Real.exp 4 * (Kstar : ℝ) ^ 3 / ((Z : ℝ) + 1) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  -- For each `F ∈ polyBox K γ n`, bound `nonposAbsSum F` by summing over `(m, s, U, V)` with `U*V ∣ F^2+X`
  let dom : Finset (ℕ × ℕ) := (Finset.Ioc (n - Kstar) n) ×ˢ (Finset.range Kstar)
  have hpt_le : ∀ F ∈ polyBox K γ n,
      nonposAbsSum γ Z Kstar W n F ≤
        ∑ ms ∈ dom, (2 * (Kstar : ℝ)) *
          ∑ U ∈ sqfMonics K ms.2,
            ∑ V ∈ roughSqfMonics K Z (ms.1 - ms.2),
              if (U * V) ∣ (F ^ 2 + X) then (1 : ℝ) else 0 := by
    intro F hF
    obtain ⟨hYm, hYsq, _, hassoc⟩ := monicY_props hγ hn1 hF
    unfold nonposAbsSum
    -- Bound each `|g W (deg - n)| ≤ 2 * Kstar` via `g_lipschitz`
    have hstep1 :
        ∑ V_set ∈ (largePrimes Z (monicY γ F)).powerset.filter (fun S => n - Kstar < CP20.Divisor.weight S),
          ∑ U_set ∈ (smallPrimes Z (monicY γ F)).powerset.filter
              (fun T => CP20.Divisor.weight V_set + CP20.Divisor.weight T ≤ n),
            |g (W : ℝ) (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (n : ℝ))| ≤
        ∑ V_set ∈ (largePrimes Z (monicY γ F)).powerset.filter (fun S => n - Kstar < CP20.Divisor.weight S),
          ∑ U_set ∈ (smallPrimes Z (monicY γ F)).powerset.filter
              (fun T => CP20.Divisor.weight V_set + CP20.Divisor.weight T ≤ n),
            (2 * (Kstar : ℝ)) := by
      refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun T hT => ?_
      have hSgt : n - Kstar < CP20.Divisor.weight S := (Finset.mem_filter.mp hS).2
      have hSTle : CP20.Divisor.weight S + CP20.Divisor.weight T ≤ n := (Finset.mem_filter.mp hT).2
      have hg0 : g (W : ℝ) 0 = 0 := g_eq_self hW_pos (by simp [hW_pos.le])
      have hlip := g_lipschitz hW_pos (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ)) 0
      rw [hg0, sub_zero, sub_zero] at hlip
      have habs : |(((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ))| ≤ (Kstar : ℝ) := by
        rw [abs_le]
        have h1 : (n : ℝ) - (Kstar : ℝ) ≤ ((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) := by
          have : n - Kstar ≤ CP20.Divisor.weight S + CP20.Divisor.weight T := by omega
          have hcast : ((n - Kstar : ℕ) : ℝ) ≤ ((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) := by
            exact_mod_cast this
          rw [Nat.cast_sub hKn] at hcast; exact hcast
        have h2 : ((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast hSTle
        constructor <;> linarith
      linarith
    refine hstep1.trans ?_
    -- Map `(S, T)` injectively into `Σ ms ∈ dom, (sqfMonics K ms.2 ×ˢ roughSqfMonics K Z (ms.1 - ms.2)).filter (U*V ∣ F^2+X)`
    let lhsSet : Finset (Finset K[X] × Finset K[X]) :=
      ((largePrimes Z (monicY γ F)).powerset.filter (fun S => n - Kstar < CP20.Divisor.weight S) ×ˢ
        (smallPrimes Z (monicY γ F)).powerset).filter
        (fun p => CP20.Divisor.weight p.1 + CP20.Divisor.weight p.2 ≤ n)
    let rhsFam : (ℕ × ℕ) → Finset (K[X] × K[X]) := fun ms =>
      (sqfMonics K ms.2 ×ˢ roughSqfMonics K Z (ms.1 - ms.2)).filter (fun uv => (uv.1 * uv.2) ∣ (F ^ 2 + X))
    let rhsSet : Finset (Σ ms : ℕ × ℕ, K[X] × K[X]) := dom.sigma rhsFam
    have hlhs_eq :
        ∑ V_set ∈ (largePrimes Z (monicY γ F)).powerset.filter (fun S => n - Kstar < CP20.Divisor.weight S),
          ∑ U_set ∈ (smallPrimes Z (monicY γ F)).powerset.filter
              (fun T => CP20.Divisor.weight V_set + CP20.Divisor.weight T ≤ n),
            (2 * (Kstar : ℝ)) =
        (lhsSet.card : ℝ) * (2 * (Kstar : ℝ)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      symm
      dsimp only [lhsSet]
      rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun S _ => (Finset.sum_filter _ _).symm
    have hrhs_eq :
        ∑ ms ∈ dom, (2 * (Kstar : ℝ)) *
          ∑ U ∈ sqfMonics K ms.2,
            ∑ V ∈ roughSqfMonics K Z (ms.1 - ms.2),
              (if (U * V) ∣ (F ^ 2 + X) then (1 : ℝ) else 0) =
        (rhsSet.card : ℝ) * (2 * (Kstar : ℝ)) := by
      have hcard : (rhsSet.card : ℝ) =
          ∑ ms ∈ dom, ∑ U ∈ sqfMonics K ms.2, ∑ V ∈ roughSqfMonics K Z (ms.1 - ms.2),
            if (U * V) ∣ (F ^ 2 + X) then (1 : ℝ) else 0 := by
        dsimp only [rhsSet, rhsFam]
        rw [Finset.card_sigma, Nat.cast_sum]
        refine Finset.sum_congr rfl fun ms _ => ?_
        rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ms _ => by ring
    rw [hlhs_eq, hrhs_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    suffices hcard_le : lhsSet.card ≤ rhsSet.card by exact_mod_cast hcard_le
    let φ : Finset K[X] × Finset K[X] → Σ ms : ℕ × ℕ, K[X] × K[X] := fun p =>
      ⟨(CP20.Divisor.weight p.1 + CP20.Divisor.weight p.2, CP20.Divisor.weight p.2),
        (CP20.Divisor.block p.2, CP20.Divisor.block p.1)⟩
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · rintro ⟨S, T⟩ hp
      rw [Finset.mem_coe] at hp ⊢
      obtain ⟨hprod, hSTle⟩ := Finset.mem_filter.mp hp
      dsimp only at hprod hSTle
      obtain ⟨hS, hT⟩ := Finset.mem_product.mp hprod
      dsimp only at hS hT
      obtain ⟨hSpow, hSgt⟩ := Finset.mem_filter.mp hS
      have hSsub : S ⊆ CP20.Divisor.primes (monicY γ F) :=
        (Finset.mem_powerset.mp hSpow).trans (Finset.filter_subset _ _)
      have hTsub : T ⊆ CP20.Divisor.primes (monicY γ F) :=
        (Finset.mem_powerset.mp hT).trans (Finset.filter_subset _ _)
      have hSbp := CP20.Divisor.block_props hYm hSsub
      have hTbp := CP20.Divisor.block_props hYm hTsub
      have hSsq : Squarefree (CP20.Divisor.block S) := hYsq.squarefree_of_dvd hSbp.2.1
      have hTsq : Squarefree (CP20.Divisor.block T) := hYsq.squarefree_of_dvd hTbp.2.1
      have hST_disj : Disjoint S T :=
        Disjoint.mono (Finset.mem_powerset.mp hSpow) (Finset.mem_powerset.mp hT)
          (smallPrimes_disjoint_largePrimes Z (monicY γ F)).symm
      have hprod_dvd : CP20.Divisor.block T * CP20.Divisor.block S ∣ (F ^ 2 + X) := by
        have hunion : CP20.Divisor.block T * CP20.Divisor.block S = CP20.Divisor.block (T ∪ S) := by
          unfold CP20.Divisor.block; exact (Finset.prod_union hST_disj.symm).symm
        rw [hunion]
        have hbpU := CP20.Divisor.block_props hYm (Finset.union_subset hTsub hSsub)
        exact hassoc.dvd_iff_dvd_right.mp hbpU.2.1
      have hS_rough : CP20.Divisor.block S ∈ roughSqfMonics K Z (CP20.Divisor.weight S) := by
        refine Finset.mem_filter.mpr ⟨mem_sqfMonics.mpr ⟨hSbp.1, hSbp.2.2.2.1, hSsq⟩, ?_⟩
        intro P hPm hPi hPdeg hPS
        have hPpr : P ∈ CP20.Divisor.primes (CP20.Divisor.block S) :=
          (CP20.Divisor.mem_primes hSbp.1.ne_zero).mpr ⟨hPi, hPm, hPS⟩
        have hSpr : CP20.Divisor.primes (CP20.Divisor.block S) = S := by
          unfold CP20.Divisor.primes; rw [hSbp.2.2.1]; ext Q; simp
        rw [hSpr] at hPpr
        have hgt := (Finset.mem_filter.mp (Finset.mem_powerset.mp hSpow hPpr)).2
        omega
      have hsub_eq : CP20.Divisor.weight S + CP20.Divisor.weight T - CP20.Divisor.weight T =
          CP20.Divisor.weight S := by omega
      dsimp only [φ, rhsSet, rhsFam, dom]
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · dsimp only
        exact Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hSTle⟩,
          Finset.mem_range.mpr (by omega)⟩
      · dsimp only
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨mem_sqfMonics.mpr ⟨hTbp.1, hTbp.2.2.2.1, hTsq⟩, hsub_eq.symm ▸ hS_rough⟩, hprod_dvd⟩
    · rintro ⟨S₁, T₁⟩ hp₁ ⟨S₂, T₂⟩ hp₂ hEq
      rw [Finset.mem_coe] at hp₁ hp₂
      have hpr_eq : ∀ {A : Finset K[X]}, A ⊆ CP20.Divisor.primes (monicY γ F) →
          CP20.Divisor.primes (CP20.Divisor.block A) = A := by
        intro A hA
        have hbp := CP20.Divisor.block_props hYm hA
        unfold CP20.Divisor.primes; rw [hbp.2.2.1]; ext Q; simp
      have hS₁ : S₁ ⊆ CP20.Divisor.primes (monicY γ F) :=
        (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1).trans
          (Finset.filter_subset _ _)
      have hT₁ : T₁ ⊆ CP20.Divisor.primes (monicY γ F) :=
        (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2).trans
          (Finset.filter_subset _ _)
      have hS₂ : S₂ ⊆ CP20.Divisor.primes (monicY γ F) :=
        (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1).1).trans
          (Finset.filter_subset _ _)
      have hT₂ : T₂ ⊆ CP20.Divisor.primes (monicY γ F) :=
        (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2).trans
          (Finset.filter_subset _ _)
      have hpair : (CP20.Divisor.block T₁, CP20.Divisor.block S₁) =
          (CP20.Divisor.block T₂, CP20.Divisor.block S₂) := congrArg Sigma.snd hEq
      obtain ⟨hTblk, hSblk⟩ := Prod.mk.inj hpair
      have hTeq : T₁ = T₂ := by
        rw [← hpr_eq hT₁, ← hpr_eq hT₂, hTblk]
      have hSeq : S₁ = S₂ := by
        rw [← hpr_eq hS₁, ← hpr_eq hS₂, hSblk]
      exact Prod.ext hSeq hTeq
  -- Average over `F ∈ polyBox K γ n` and swap summation order!
  have havg_le : finAvg (polyBox K γ n) (nonposAbsSum γ Z Kstar W n) ≤
      (1 / (Fintype.card K : ℝ) ^ n) *
        ∑ ms ∈ dom, (2 * (Kstar : ℝ)) *
          ∑ U ∈ sqfMonics K ms.2,
            ∑ V ∈ roughSqfMonics K Z (ms.1 - ms.2),
              (((polyBox K γ n).filter (fun F => (U * V) ∣ (F ^ 2 + X))).card : ℝ) := by
    unfold finAvg
    rw [card_polyBox, Nat.cast_pow, div_eq_mul_inv, mul_comm, ← one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ∑ F ∈ polyBox K γ n, nonposAbsSum γ Z Kstar W n F
          ≤ ∑ F ∈ polyBox K γ n, ∑ ms ∈ dom, (2 * (Kstar : ℝ)) *
              ∑ U ∈ sqfMonics K ms.2, ∑ V ∈ roughSqfMonics K Z (ms.1 - ms.2),
                if (U * V) ∣ (F ^ 2 + X) then (1 : ℝ) else 0 := Finset.sum_le_sum hpt_le
      _ = ∑ ms ∈ dom, (2 * (Kstar : ℝ)) *
            ∑ U ∈ sqfMonics K ms.2, ∑ V ∈ roughSqfMonics K Z (ms.1 - ms.2),
              (((polyBox K γ n).filter (fun F => (U * V) ∣ (F ^ 2 + X))).card : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ms _ => ?_
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun U _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun V _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine havg_le.trans ?_
  rw [Finset.mul_sum]
  have hms_bound : ∀ ms ∈ dom,
      (1 / (Fintype.card K : ℝ) ^ n) *
        ((2 * (Kstar : ℝ)) *
          ∑ U ∈ sqfMonics K ms.2,
            ∑ V ∈ roughSqfMonics K Z (ms.1 - ms.2),
              (((polyBox K γ n).filter (fun F => (U * V) ∣ (F ^ 2 + X))).card : ℝ)) ≤
      16 * Real.exp 4 * (Kstar : ℝ) / ((Z : ℝ) + 1) := by
    rintro ⟨m, s⟩ hms
    obtain ⟨hm, hs⟩ := Finset.mem_product.mp hms
    obtain ⟨hm_gt, hm_le⟩ := Finset.mem_Ioc.mp hm
    have hs_lt : s < Kstar := Finset.mem_range.mp hs
    have hsZ : s < Z := lt_of_lt_of_le hs_lt hKZ
    have hsm : s ≤ m := by omega
    have h2Z_ms : 2 * Z ≤ m - s := by omega
    have hinner :
        ∑ U ∈ sqfMonics K s,
          ∑ V ∈ roughSqfMonics K Z (m - s),
            (((polyBox K γ n).filter (fun F => (U * V) ∣ (F ^ 2 + X))).card : ℝ) =
        ((sqfMonics K s).card : ℝ) * ((roughSqfMonics K Z (m - s)).card : ℝ) *
          (Fintype.card K : ℝ) ^ (n - m) := by
      have hconst : ∀ U ∈ sqfMonics K s, ∀ V ∈ roughSqfMonics K Z (m - s),
          (((polyBox K γ n).filter (fun F => (U * V) ∣ (F ^ 2 + X))).card : ℝ) =
            (Fintype.card K : ℝ) ^ (n - m) := by
        intro U hU V hV
        obtain ⟨hUm, hUd, _⟩ := mem_sqfMonics.mp hU
        obtain ⟨hVm, hVd, _⟩ := mem_sqfMonics.mp (Finset.mem_filter.mp hV).1
        have hsqUV := (smooth_rough_coprime_decomp hsZ hU hV).2.1
        have hdegUV : (U * V).natDegree = m := by
          rw [natDegree_mul hUm.ne_zero hVm.ne_zero, hUd, hVd]; omega
        rw [card_polyBox_dvd_sq_add_X hγ (hUm.mul hVm) hsqUV (hdegUV ▸ hm_le), hdegUV, Nat.cast_pow]
      calc
        ∑ U ∈ sqfMonics K s, ∑ V ∈ roughSqfMonics K Z (m - s),
            (((polyBox K γ n).filter (fun F => (U * V) ∣ (F ^ 2 + X))).card : ℝ)
            = ∑ U ∈ sqfMonics K s, ∑ _V ∈ roughSqfMonics K Z (m - s), (Fintype.card K : ℝ) ^ (n - m) :=
              Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun V hV => hconst U hU V hV
        _ = ((sqfMonics K s).card : ℝ) * ((roughSqfMonics K Z (m - s)).card : ℝ) *
              (Fintype.card K : ℝ) ^ (n - m) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    dsimp only
    rw [hinner]
    have hU_card : ((sqfMonics K s).card : ℝ) ≤ (Fintype.card K : ℝ) ^ s := by
      have h1 : (sqfMonics K s).card ≤ (CP20.Divisor.monics K s).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [CP20.Divisor.card_monics] at h1
      exact_mod_cast h1
    have hV_card : ((roughSqfMonics K Z (m - s)).card : ℝ) ≤
        (Fintype.card K : ℝ) ^ (m - s) * (8 * Real.exp 4 / ((Z : ℝ) + 1)) := by
      have hdens := rough_sqfMonics_density_le K h2Z_ms
      have hpos : (0 : ℝ) < (Fintype.card K : ℝ) ^ (m - s) := pow_pos hq_pos _
      have h1 := (div_le_iff₀ hpos).mp hdens
      linarith
    have hpow_tot : (Fintype.card K : ℝ) ^ s * (Fintype.card K : ℝ) ^ (m - s) * (Fintype.card K : ℝ) ^ (n - m) =
        (Fintype.card K : ℝ) ^ n := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have hprod_le :
        ((sqfMonics K s).card : ℝ) * ((roughSqfMonics K Z (m - s)).card : ℝ) * (Fintype.card K : ℝ) ^ (n - m) ≤
        (Fintype.card K : ℝ) ^ n * (8 * Real.exp 4 / ((Z : ℝ) + 1)) := by
      calc
        ((sqfMonics K s).card : ℝ) * ((roughSqfMonics K Z (m - s)).card : ℝ) * (Fintype.card K : ℝ) ^ (n - m)
            ≤ (Fintype.card K : ℝ) ^ s * ((Fintype.card K : ℝ) ^ (m - s) * (8 * Real.exp 4 / ((Z : ℝ) + 1))) *
                (Fintype.card K : ℝ) ^ (n - m) := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul hU_card hV_card (Nat.cast_nonneg _) (by positivity))
                (by positivity)
        _ = ((Fintype.card K : ℝ) ^ s * (Fintype.card K : ℝ) ^ (m - s) * (Fintype.card K : ℝ) ^ (n - m)) *
              (8 * Real.exp 4 / ((Z : ℝ) + 1)) := by ring
        _ = (Fintype.card K : ℝ) ^ n * (8 * Real.exp 4 / ((Z : ℝ) + 1)) := by rw [hpow_tot]
    calc
      (1 / (Fintype.card K : ℝ) ^ n) *
          ((2 * (Kstar : ℝ)) *
            (((sqfMonics K s).card : ℝ) * ((roughSqfMonics K Z (m - s)).card : ℝ) * (Fintype.card K : ℝ) ^ (n - m)))
          ≤ (1 / (Fintype.card K : ℝ) ^ n) *
              ((2 * (Kstar : ℝ)) * ((Fintype.card K : ℝ) ^ n * (8 * Real.exp 4 / ((Z : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_le (by positivity)) (by positivity)
      _ = 16 * Real.exp 4 * (Kstar : ℝ) / ((Z : ℝ) + 1) := by
            field_simp [(pow_pos hq_pos n).ne']
            ring
  have hdom_card : (dom.card : ℝ) = (Kstar : ℝ) ^ 2 := by
    dsimp only [dom]
    rw [Finset.card_product, Nat.card_Ioc, Finset.card_range, show n - (n - Kstar) = Kstar by omega,
      Nat.cast_mul, sq]
  calc
    ∑ ms ∈ dom, (1 / (Fintype.card K : ℝ) ^ n) *
        ((2 * (Kstar : ℝ)) *
          ∑ U ∈ sqfMonics K ms.2,
            ∑ V ∈ roughSqfMonics K Z (ms.1 - ms.2),
              (((polyBox K γ n).filter (fun F => (U * V) ∣ (F ^ 2 + X))).card : ℝ))
        ≤ ∑ _ms ∈ dom, (16 * Real.exp 4 * (Kstar : ℝ) / ((Z : ℝ) + 1)) := Finset.sum_le_sum hms_bound
    _ = (dom.card : ℝ) * (16 * Real.exp 4 * (Kstar : ℝ) / ((Z : ℝ) + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = 16 * Real.exp 4 * (Kstar : ℝ) ^ 3 / ((Z : ℝ) + 1) := by rw [hdom_card]; ring

/-- The extended physical sum `Phi(F)` on `Y₀ = monicY γ F` (`CP20-Q4 §§8–9`):
runs over all `V_set ⊆ largePrimes Z Y₀` with `weight V_set > n - Kstar` and ALL `U_set ⊆ smallPrimes Z Y₀`. -/
def extendedPhysSum (γ : K) (Z Kstar W n : ℕ) (F : K[X]) : ℝ :=
  ∑ V_set ∈ (largePrimes Z (monicY γ F)).powerset.filter (fun S => n - Kstar < CP20.Divisor.weight S),
    ∑ U_set ∈ (smallPrimes Z (monicY γ F)).powerset,
      (CP20.mobius (CP20.Divisor.block V_set) : ℝ) * ((-1 : ℝ) ^ U_set.card) *
        g (W : ℝ) (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (n : ℝ))

/-- **Step E3 (`remSqf_to_extendedPhysSum_diff`)**:
Connecting the remainder sum on `remSqf` (from eq. (16)) to `extendedPhysSum` minus the uniform term
and the nonpositive `d ≤ 0` boundary!
Uses `Reciprocal.prefix_independent_equiv_eq18_nat` and `SmoothWeight.g_eq_zero`. -/
theorem remSqf_to_extendedPhysSum_diff {γ : K} (hγ : γ ≠ 0) {W Z Kstar n : ℕ}
    (hW1 : 1 ≤ W) (h2Wn : 2 * W ≤ n) (hKn : Kstar ≤ n) :
    |(∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) *
        ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
          ∑ L ∈ remSqf K Z Kstar n d,
            (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1))) +
      (∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) *
        ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
          ∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ))) -
      finAvg (polyBox K γ n) (extendedPhysSum γ Z Kstar W n)| ≤
    finAvg (polyBox K γ n) (nonposAbsSum γ Z Kstar W n) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hn1 : 1 ≤ n := by omega
  -- Step 1: Cancel the `-1` uniform term algebraically so the first two sums equal the `I(L)` physical sum.
  have hcancel :
      (∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) *
        ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
          ∑ L ∈ remSqf K Z Kstar n d,
            (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1))) +
      (∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) *
        ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
          ∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ))) =
      (1 / (Fintype.card K : ℝ) ^ n) *
        ∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) *
          ∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ) * (indicatorI K γ n L : ℝ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hsum_add :
        (∑ L ∈ remSqf K Z Kstar n d,
          (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1)) +
        (∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ)) =
        (Fintype.card K : ℝ) ^ d *
          ∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ) * (indicatorI K γ n L : ℝ) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun L _ => by ring
    have hpow : (Fintype.card K : ℝ) ^ (n + d) =
        (Fintype.card K : ℝ) ^ n * (Fintype.card K : ℝ) ^ d := pow_add _ _ _
    have hqd_ne : (Fintype.card K : ℝ) ^ d ≠ 0 := (pow_pos hq_pos d).ne'
    have hqn_ne : (Fintype.card K : ℝ) ^ n ≠ 0 := (pow_pos hq_pos n).ne'
    calc
      g (W : ℝ) (d : ℝ) * ((1 / (Fintype.card K : ℝ) ^ (n + d)) * _) +
          g (W : ℝ) (d : ℝ) * ((1 / (Fintype.card K : ℝ) ^ (n + d)) * _)
          = g (W : ℝ) (d : ℝ) * ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
              ((∑ L ∈ remSqf K Z Kstar n d,
                (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1)) +
              (∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ)))) := by ring
      _ = g (W : ℝ) (d : ℝ) * ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
              ((Fintype.card K : ℝ) ^ d *
                ∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ) * (indicatorI K γ n L : ℝ))) := by
            rw [hsum_add]
      _ = (1 / (Fintype.card K : ℝ) ^ n) * (g (W : ℝ) (d : ℝ) *
            ∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ) * (indicatorI K γ n L : ℝ)) := by
            rw [hpow]; field_simp [hqd_ne, hqn_ne]
  rw [hcancel]
  -- Step 2: Transpose the `I(L)` sum to a sum over `F ∈ polyBox K γ n` and apply eq. (18)!
  have hphys_eq :
      (1 / (Fintype.card K : ℝ) ^ n) *
        ∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) *
          ∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ) * (indicatorI K γ n L : ℝ) =
      finAvg (polyBox K γ n) (fun F =>
        ∑ V_set ∈ (largePrimes Z (monicY γ F)).powerset.filter (fun S => n - Kstar < CP20.Divisor.weight S),
          ∑ U_set ∈ (smallPrimes Z (monicY γ F)).powerset.filter
              (fun T => n < CP20.Divisor.weight V_set + CP20.Divisor.weight T),
            (CP20.mobius (CP20.Divisor.block V_set) : ℝ) * ((-1 : ℝ) ^ U_set.card) *
              g (W : ℝ) (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (n : ℝ))) := by
    unfold finAvg
    rw [card_polyBox, Nat.cast_pow, one_div_mul_eq_div]
    congr 1
    -- Transpose `∑ d, g W d * ∑ L ∈ remSqf, μ(L) * I(L)` to `∑ F ∈ polyBox, ∑ d, ∑ L | Y`
    have htrans :
        ∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) *
          ∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ) * (indicatorI K γ n L : ℝ) =
        ∑ F ∈ polyBox K γ n,
          ∑ d ∈ Finset.Icc 1 (2 * W),
            ∑ L ∈ (remSqf K Z Kstar n d).filter (fun L => L ∣ monicY γ F),
              (CP20.mobius L : ℝ) * g (W : ℝ) (d : ℝ) := by
      have h1 : ∀ d ∈ Finset.Icc 1 (2 * W),
          g (W : ℝ) (d : ℝ) * ∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ) * (indicatorI K γ n L : ℝ) =
          ∑ F ∈ polyBox K γ n, ∑ L ∈ (remSqf K Z Kstar n d).filter (fun L => L ∣ monicY γ F),
            (CP20.mobius L : ℝ) * g (W : ℝ) (d : ℝ) := by
        intro d hd
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        rw [Finset.mul_sum]
        have hL_term : ∀ L ∈ remSqf K Z Kstar n d,
            g (W : ℝ) (d : ℝ) * ((CP20.mobius L : ℝ) * (indicatorI K γ n L : ℝ)) =
            ∑ F ∈ polyBox K γ n, if L ∣ monicY γ F then (CP20.mobius L : ℝ) * g (W : ℝ) (d : ℝ) else 0 := by
          intro L hL
          obtain ⟨hLm, hLd, hLsq⟩ := mem_sqfMonics.mp (Finset.mem_filter.mp hL).1
          have hcard := card_polyBox_large_divisor_int hγ hd1 hLm hLsq hLd
          have hcard_r : (((polyBox K γ n).filter (fun F => L ∣ (F ^ 2 + X))).card : ℝ) =
              (indicatorI K γ n L : ℝ) := by exact_mod_cast hcard
          have hfilt_eq : (polyBox K γ n).filter (fun F => L ∣ monicY γ F) =
              (polyBox K γ n).filter (fun F => L ∣ (F ^ 2 + X)) := by
            ext F
            simp only [Finset.mem_filter]
            refine and_congr_right fun hF => ?_
            exact (monicY_props hγ hn1 hF).2.2.2.dvd_iff_dvd_right
          rw [← Finset.sum_filter, hfilt_eq, Finset.sum_const, nsmul_eq_mul, hcard_r]; ring
        rw [Finset.sum_congr rfl hL_term, Finset.sum_comm]
        refine Finset.sum_congr rfl fun F _ => (Finset.sum_filter _ _).symm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    rw [htrans]
    refine Finset.sum_congr rfl fun F hF => ?_
    obtain ⟨hYm, hYsq, _, _⟩ := monicY_props hγ hn1 hF
    -- On each `F`, drop `deg > n + 2W` using `g W x = 0`, then biject `(V_set, U_set)` with `(d, L)` via eq. (18)!
    have hdrop :
        ∑ V_set ∈ (largePrimes Z (monicY γ F)).powerset.filter (fun S => n - Kstar < CP20.Divisor.weight S),
          ∑ U_set ∈ (smallPrimes Z (monicY γ F)).powerset.filter
              (fun T => n < CP20.Divisor.weight V_set + CP20.Divisor.weight T),
            (CP20.mobius (CP20.Divisor.block V_set) : ℝ) * ((-1 : ℝ) ^ U_set.card) *
              g (W : ℝ) (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (n : ℝ)) =
        ∑ V_set ∈ (largePrimes Z (monicY γ F)).powerset.filter (fun S => n - Kstar < CP20.Divisor.weight S),
          ∑ U_set ∈ (smallPrimes Z (monicY γ F)).powerset.filter
              (fun T => n < CP20.Divisor.weight V_set + CP20.Divisor.weight T ∧
                CP20.Divisor.weight V_set + CP20.Divisor.weight T ≤ n + 2 * W),
            (CP20.mobius (CP20.Divisor.block V_set) : ℝ) * ((-1 : ℝ) ^ U_set.card) *
              g (W : ℝ) (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (n : ℝ)) := by
      refine Finset.sum_congr rfl fun S _ => ?_
      symm
      refine Finset.sum_subset (fun T hT => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2.1⟩) ?_
      intro T hT hnot
      have hTpow := (Finset.mem_filter.mp hT).1
      have hTgt := (Finset.mem_filter.mp hT).2
      have hge2W : n + 2 * W < CP20.Divisor.weight S + CP20.Divisor.weight T := by
        by_contra hle
        exact hnot (Finset.mem_filter.mpr ⟨hTpow, hTgt, by omega⟩)
      have hgz : g (W : ℝ) (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ)) = 0 := by
        apply g_eq_zero hW_pos
        have hpos : (0 : ℝ) ≤ ((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ) := by
          have : (n : ℝ) ≤ ((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) := by exact_mod_cast hTgt.le
          linarith
        rw [abs_of_nonneg hpos]
        have h2 : (n : ℝ) + 2 * (W : ℝ) ≤ ((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) := by
          have : n + 2 * W ≤ CP20.Divisor.weight S + CP20.Divisor.weight T := by omega
          exact_mod_cast this
        linarith
      rw [hgz, mul_zero]
    dsimp only
    rw [hdrop]
    -- Biject `(d, L)` with `(V_set, U_set)` using `prefix_independent_equiv_eq18_nat`!
    let lFam : ℕ → Finset K[X] := fun d => (remSqf K Z Kstar n d).filter (fun L => L ∣ monicY γ F)
    let rFam : Finset K[X] → Finset (Finset K[X]) := fun S =>
      (smallPrimes Z (monicY γ F)).powerset.filter
        (fun T => n < CP20.Divisor.weight S + CP20.Divisor.weight T ∧
          CP20.Divisor.weight S + CP20.Divisor.weight T ≤ n + 2 * W)
    rw [← Finset.sum_sigma (Finset.Icc 1 (2 * W)) lFam (fun p => (CP20.mobius p.2 : ℝ) * g (W : ℝ) (p.1 : ℝ)),
      ← Finset.sum_sigma ((largePrimes Z (monicY γ F)).powerset.filter (fun S => n - Kstar < CP20.Divisor.weight S))
        rFam (fun p => (CP20.mobius (CP20.Divisor.block p.1) : ℝ) * ((-1 : ℝ) ^ p.2.card) *
          g (W : ℝ) (((CP20.Divisor.weight p.1 + CP20.Divisor.weight p.2 : ℕ) : ℝ) - (n : ℝ)))]
    symm
    refine Finset.sum_bij (fun p _ => ⟨CP20.Divisor.weight p.1 + CP20.Divisor.weight p.2 - n,
      CP20.Divisor.block p.1 * CP20.Divisor.block p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨S, T⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hS, hT⟩
      dsimp only [rFam] at hS hT
      rcases Finset.mem_filter.mp hS with ⟨hSpow, hSgt⟩
      rcases Finset.mem_filter.mp hT with ⟨hTpow, hSTgt, hSTle⟩
      have hSsub : S ⊆ CP20.Divisor.primes (monicY γ F) :=
        (Finset.mem_powerset.mp hSpow).trans (Finset.filter_subset _ _)
      have hTsub : T ⊆ CP20.Divisor.primes (monicY γ F) :=
        (Finset.mem_powerset.mp hTpow).trans (Finset.filter_subset _ _)
      have hdisj : Disjoint S T :=
        Disjoint.mono (Finset.mem_powerset.mp hSpow) (Finset.mem_powerset.mp hTpow)
          (smallPrimes_disjoint_largePrimes Z (monicY γ F)).symm
      have hunion_blk : CP20.Divisor.block S * CP20.Divisor.block T = CP20.Divisor.block (S ∪ T) := by
        unfold CP20.Divisor.block; exact (Finset.prod_union hdisj).symm
      have hbp := CP20.Divisor.block_props hYm (Finset.union_subset hSsub hTsub)
      have hLsq : Squarefree (CP20.Divisor.block (S ∪ T)) := hYsq.squarefree_of_dvd hbp.2.1
      set d := CP20.Divisor.weight S + CP20.Divisor.weight T - n
      have hdeg_L : (CP20.Divisor.block (S ∪ T)).natDegree = n + d := by
        rw [hbp.2.2.2.1]
        have hsu : CP20.Divisor.weight (S ∪ T) = CP20.Divisor.weight S + CP20.Divisor.weight T :=
          Finset.sum_union hdisj
        rw [hsu]; omega
      have hpr_L : CP20.Divisor.primes (CP20.Divisor.block (S ∪ T)) = S ∪ T := by
        unfold CP20.Divisor.primes; rw [hbp.2.2.1]; ext Q; simp
      have hsm_L : smallPrimes Z (CP20.Divisor.block (S ∪ T)) = T := by
        ext Q
        simp only [smallPrimes, Finset.mem_filter, hpr_L, Finset.mem_union]
        constructor
        · rintro ⟨hQS | hQT, hdeg⟩
          · have := (Finset.mem_filter.mp (Finset.mem_powerset.mp hSpow hQS)).2; omega
          · exact hQT
        · intro hQT
          exact ⟨Or.inr hQT, (Finset.mem_filter.mp (Finset.mem_powerset.mp hTpow hQT)).2⟩
      have hsm_deg : (smallPart Z (CP20.Divisor.block (S ∪ T))).natDegree = CP20.Divisor.weight T := by
        unfold smallPart; rw [hsm_L]
        exact (CP20.Divisor.block_props hYm hTsub).2.2.2.1
      -- Apply `Reciprocal.prefix_independent_equiv_eq18_nat`!
      have heq18 := prefix_independent_equiv_eq18_nat (CP20.Divisor.weight T) (CP20.Divisor.weight S) n d Kstar
        (by omega)
      have hlt_K : CP20.Divisor.weight T < d + Kstar := by
        have hv : ((CP20.Divisor.weight S : ℤ) - (n : ℤ)) > -(Kstar : ℤ) := by omega
        have hu := heq18.mpr hv
        omega
      refine Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by change 1 ≤ d; omega, by change d ≤ 2 * W; omega⟩, ?_⟩
      dsimp only [lFam]
      rw [hunion_blk]
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_sqfMonics.mpr ⟨hbp.1, hdeg_L, hLsq⟩,
        by rwa [hsm_deg]⟩, hbp.2.1⟩
    · rintro ⟨S₁, T₁⟩ hp₁ ⟨S₂, T₂⟩ hp₂ hEq
      have hpr_eq : ∀ {A : Finset K[X]}, A ⊆ CP20.Divisor.primes (monicY γ F) →
          CP20.Divisor.primes (CP20.Divisor.block A) = A := by
        intro A hA; have hbp := CP20.Divisor.block_props hYm hA
        unfold CP20.Divisor.primes; rw [hbp.2.2.1]; ext Q; simp
      have hS₁ : S₁ ⊆ largePrimes Z (monicY γ F) :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).1).1
      have hT₁ : T₁ ⊆ smallPrimes Z (monicY γ F) :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).1
      have hS₂ : S₂ ⊆ largePrimes Z (monicY γ F) :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).1).1
      have hT₂ : T₂ ⊆ smallPrimes Z (monicY γ F) :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).1
      have hblk_eq : CP20.Divisor.block S₁ * CP20.Divisor.block T₁ =
          CP20.Divisor.block S₂ * CP20.Divisor.block T₂ := congrArg Sigma.snd hEq
      have hdisj₁ := Disjoint.mono hS₁ hT₁ (smallPrimes_disjoint_largePrimes Z (monicY γ F)).symm
      have hdisj₂ := Disjoint.mono hS₂ hT₂ (smallPrimes_disjoint_largePrimes Z (monicY γ F)).symm
      have hu₁ : CP20.Divisor.block S₁ * CP20.Divisor.block T₁ = CP20.Divisor.block (S₁ ∪ T₁) := by
        unfold CP20.Divisor.block; exact (Finset.prod_union hdisj₁).symm
      have hu₂ : CP20.Divisor.block S₂ * CP20.Divisor.block T₂ = CP20.Divisor.block (S₂ ∪ T₂) := by
        unfold CP20.Divisor.block; exact (Finset.prod_union hdisj₂).symm
      rw [hu₁, hu₂] at hblk_eq
      have hUeq : S₁ ∪ T₁ = S₂ ∪ T₂ := by
        rw [← hpr_eq (Finset.union_subset (hS₁.trans (Finset.filter_subset _ _)) (hT₁.trans (Finset.filter_subset _ _))),
          ← hpr_eq (Finset.union_subset (hS₂.trans (Finset.filter_subset _ _)) (hT₂.trans (Finset.filter_subset _ _))),
          hblk_eq]
      have hSeq : S₁ = S₂ := by
        ext P
        constructor
        · intro hP
          have hP2 : P ∈ S₂ ∪ T₂ := hUeq ▸ Finset.mem_union_left T₁ hP
          rcases Finset.mem_union.mp hP2 with h | h
          · exact h
          · exact (Finset.disjoint_left.mp (smallPrimes_disjoint_largePrimes Z (monicY γ F))
              (hT₂ h) (hS₁ hP)).elim
        · intro hP
          have hP1 : P ∈ S₁ ∪ T₁ := hUeq.symm ▸ Finset.mem_union_left T₂ hP
          rcases Finset.mem_union.mp hP1 with h | h
          · exact h
          · exact (Finset.disjoint_left.mp (smallPrimes_disjoint_largePrimes Z (monicY γ F))
              (hT₁ h) (hS₂ hP)).elim
      have hTeq : T₁ = T₂ := by
        have h1 : (S₁ ∪ T₁) \ S₁ = T₁ := Finset.union_sdiff_cancel_left hdisj₁
        have h2 : (S₂ ∪ T₂) \ S₂ = T₂ := Finset.union_sdiff_cancel_left hdisj₂
        rw [← h1, ← h2, hUeq, hSeq]
      exact Sigma.ext hSeq (heq_of_eq hTeq)
    · rintro ⟨d, L⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hd, hL⟩
      dsimp only [lFam] at hd hL
      rcases Finset.mem_Icc.mp hd with ⟨hd1, hd2W⟩
      rcases Finset.mem_filter.mp hL with ⟨hLrem, hLdvd⟩
      rcases Finset.mem_filter.mp hLrem with ⟨hLsqf, hLlt⟩
      obtain ⟨hLm, hLd, hLsq⟩ := mem_sqfMonics.mp hLsqf
      obtain ⟨_, _, _, _, hsm_w, hlg_w, hdeg_sum⟩ := smallPart_largePart_props (Z := Z) hLm hLsq
      set S := largePrimes Z L
      set T := smallPrimes Z L
      have hpr_sub : CP20.Divisor.primes L ⊆ CP20.Divisor.primes (monicY γ F) :=
        CP20.Divisor.primes_subset hYm hLm hLdvd
      have hSsub : S ⊆ largePrimes Z (monicY γ F) :=
        Finset.filter_subset_filter _ hpr_sub
      have hTsub : T ⊆ smallPrimes Z (monicY γ F) :=
        Finset.filter_subset_filter _ hpr_sub
      have heq18 := prefix_independent_equiv_eq18_nat (CP20.Divisor.weight T) (CP20.Divisor.weight S) n d Kstar
        (by omega)
      have hSgt : n - Kstar < CP20.Divisor.weight S := by
        have hu : (CP20.Divisor.weight T : ℤ) < (d : ℤ) + (Kstar : ℤ) := by omega
        have hv := heq18.mp hu
        omega
      have hST_eq : CP20.Divisor.weight S + CP20.Divisor.weight T = n + d := by omega
      have hblk_eq : CP20.Divisor.block S * CP20.Divisor.block T = L := by
        rw [mul_comm]; exact smallPart_mul_largePart hLm hLsq
      refine ⟨⟨S, T⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, hSgt⟩, ?_⟩, ?_⟩
      · dsimp only [rFam]
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTsub, by omega, by omega⟩
      · exact Sigma.ext (by dsimp only; omega) (heq_of_eq hblk_eq)
    · rintro ⟨S, T⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hS, hT⟩
      dsimp only [rFam] at hS hT
      rcases Finset.mem_filter.mp hS with ⟨hSpow, _⟩
      rcases Finset.mem_filter.mp hT with ⟨hTpow, hSTgt, _⟩
      have hSsub : S ⊆ CP20.Divisor.primes (monicY γ F) :=
        (Finset.mem_powerset.mp hSpow).trans (Finset.filter_subset _ _)
      have hTsub : T ⊆ CP20.Divisor.primes (monicY γ F) :=
        (Finset.mem_powerset.mp hTpow).trans (Finset.filter_subset _ _)
      have hdisj := Disjoint.mono (Finset.mem_powerset.mp hSpow) (Finset.mem_powerset.mp hTpow)
        (smallPrimes_disjoint_largePrimes Z (monicY γ F)).symm
      have hbpU := CP20.Divisor.block_props hYm (Finset.union_subset hSsub hTsub)
      have hsqST : Squarefree (CP20.Divisor.block S * CP20.Divisor.block T) := by
        have hunion : CP20.Divisor.block S * CP20.Divisor.block T = CP20.Divisor.block (S ∪ T) := by
          unfold CP20.Divisor.block; exact (Finset.prod_union hdisj).symm
        rw [hunion]; exact hYsq.squarefree_of_dvd hbpU.2.1
      have hmuT := (CP20.Divisor.block_props hYm hTsub).2.2.2.2
      dsimp only
      rw [CP20.mobius_mul hsqST, hmuT, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Nat.cast_sub (le_of_lt hSTgt)]
  rw [hphys_eq]
  -- Step 3: Subtract `extendedPhysSum` pointwise: what remains is precisely `weight S + weight T ≤ n`!
  unfold finAvg
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div,
    abs_of_nonneg (a := ((polyBox K γ n).card : ℝ)) (Nat.cast_nonneg _)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun F _ => ?_)
  unfold extendedPhysSum nonposAbsSum
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  have hsplit_T := Finset.sum_filter_add_sum_filter_not (smallPrimes Z (monicY γ F)).powerset
    (fun T => n < CP20.Divisor.weight S + CP20.Divisor.weight T)
    (fun T => (CP20.mobius (CP20.Divisor.block S) : ℝ) * ((-1 : ℝ) ^ T.card) *
      g (W : ℝ) (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ)))
  have hsub_eq :
      (∑ T ∈ (smallPrimes Z (monicY γ F)).powerset.filter (fun T => n < CP20.Divisor.weight S + CP20.Divisor.weight T),
        (CP20.mobius (CP20.Divisor.block S) : ℝ) * ((-1 : ℝ) ^ T.card) *
          g (W : ℝ) (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ))) -
      (∑ T ∈ (smallPrimes Z (monicY γ F)).powerset,
        (CP20.mobius (CP20.Divisor.block S) : ℝ) * ((-1 : ℝ) ^ T.card) *
          g (W : ℝ) (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ))) =
      -(∑ T ∈ (smallPrimes Z (monicY γ F)).powerset.filter (fun T => CP20.Divisor.weight S + CP20.Divisor.weight T ≤ n),
        (CP20.mobius (CP20.Divisor.block S) : ℝ) * ((-1 : ℝ) ^ T.card) *
          g (W : ℝ) (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ))) := by
    have hnot_eq : (smallPrimes Z (monicY γ F)).powerset.filter
        (fun T => ¬ (n < CP20.Divisor.weight S + CP20.Divisor.weight T)) =
      (smallPrimes Z (monicY γ F)).powerset.filter
        (fun T => CP20.Divisor.weight S + CP20.Divisor.weight T ≤ n) := by
      ext T; simp only [Finset.mem_filter, not_lt]
    rw [hnot_eq] at hsplit_T
    linarith
  rw [hsub_eq, abs_neg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ => ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  have hmu_le : |(CP20.mobius (CP20.Divisor.block S) : ℝ)| ≤ 1 := by
    unfold CP20.mobius; split_ifs <;> simp
  exact mul_le_of_le_one_left (abs_nonneg _) hmu_le

end StepE

/-! ### Section 6 (Step F): Two Finite Differences, Global Charging, and Final Theorem Eq. (1) (`CP20-Q4 §9`) -/

section StepF

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- The second smallest prime-factor degree of `Y` among primes of degree `≤ Z`,
capped at `W` (if `< 2` such prime factors exist, returns `W`). -/
def secondSmallDeg (K : Type) [Field K] (Z W : ℕ) (Y : K[X]) : ℕ :=
  if h2 : 2 ≤ (smallPrimes Z Y).card then
    let h1 : (smallPrimes Z Y).Nonempty := Finset.card_pos.mp (by omega)
    let P₁ := (Finset.exists_min_image (smallPrimes Z Y) Polynomial.natDegree h1).choose
    let h1' : ((smallPrimes Z Y).erase P₁).Nonempty := by
      have hmem := (Finset.exists_min_image (smallPrimes Z Y) Polynomial.natDegree h1).choose_spec.1
      rw [← Finset.card_pos, Finset.card_erase_of_mem hmem]; omega
    ((Finset.exists_min_image ((smallPrimes Z Y).erase P₁) Polynomial.natDegree h1').choose).natDegree
  else W

omit [CharP K 2] in
/-- Key property of `secondSmallDeg`: if `j < secondSmallDeg K Z W Y` and `j ≤ Z`,
then at most one prime of degree `≤ j` divides `Y` (i.e., divides `L` or `Y / L`). -/
theorem low_events_le_one_of_lt_secondSmallDeg {Z W j : ℕ} {Y L : K[X]}
    (hYm : Y.Monic) (hLm : L.Monic) (hLdvd : L ∣ Y)
    (hjZ : j ≤ Z) (hjb : j < secondSmallDeg K Z W Y) :
    ((irreduciblesUpTo K j).filter (fun P => P ∣ L ∨ P ∣ (Y / L))).card ≤ 1 := by
  have hmul : L * (Y / L) = Y := EuclideanDomain.mul_div_cancel' hLm.ne_zero hLdvd
  have hsub : (irreduciblesUpTo K j).filter (fun P => P ∣ L ∨ P ∣ (Y / L)) ⊆ smallPrimes Z Y := by
    intro P hP
    obtain ⟨hPirr, hPdvd⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPm, hPi, _, hPdeg⟩ := mem_irreduciblesUpTo.mp hPirr
    have hPY : P ∣ Y := by
      rw [← hmul]
      rcases hPdvd with h1 | h2
      · exact dvd_mul_of_dvd_left h1 _
      · exact dvd_mul_of_dvd_right h2 _
    exact Finset.mem_filter.mpr ⟨(CP20.Divisor.mem_primes hYm.ne_zero).mpr ⟨hPi, hPm, hPY⟩, by omega⟩
  unfold secondSmallDeg at hjb
  split_ifs at hjb with h2
  · set h1 : (smallPrimes Z Y).Nonempty := Finset.card_pos.mp (by omega)
    set P₁ := (Finset.exists_min_image (smallPrimes Z Y) Polynomial.natDegree h1).choose
    have hP₁_spec := (Finset.exists_min_image (smallPrimes Z Y) Polynomial.natDegree h1).choose_spec
    have h1' : ((smallPrimes Z Y).erase P₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hP₁_spec.1]; omega
    set P₂ := (Finset.exists_min_image ((smallPrimes Z Y).erase P₁) Polynomial.natDegree h1').choose
    have hP₂_spec := (Finset.exists_min_image ((smallPrimes Z Y).erase P₁) Polynomial.natDegree h1').choose_spec
    have hsub1 : (irreduciblesUpTo K j).filter (fun P => P ∣ L ∨ P ∣ (Y / L)) ⊆ {P₁} := by
      intro P hP
      rw [Finset.mem_singleton]
      by_contra hne
      have hP_sm : P ∈ smallPrimes Z Y := hsub hP
      have hP_er : P ∈ (smallPrimes Z Y).erase P₁ := Finset.mem_erase.mpr ⟨hne, hP_sm⟩
      have hP₂_le : P₂.natDegree ≤ P.natDegree := hP₂_spec.2 P hP_er
      have hP_le_j : P.natDegree ≤ j := (mem_irreduciblesUpTo.mp (Finset.mem_filter.mp hP).1).2.2.2
      change j < P₂.natDegree at hjb
      omega
    exact (Finset.card_le_card hsub1).trans (by simp)
  · have hlt2 : (smallPrimes Z Y).card ≤ 1 := by omega
    exact (Finset.card_le_card hsub).trans hlt2

omit [Fintype K] [CharP K 2] in
/-- Splitting a sum over `S.powerset` by pulling out a single element `a ∈ S`. -/
private lemma sum_powerset_extract_one {α : Type*} [DecidableEq α] {S : Finset α} {a : α}
    (ha : a ∈ S) (f : Finset α → ℝ) :
    ∑ T ∈ S.powerset, f T = ∑ R ∈ (S.erase a).powerset, (f R + f (insert a R)) := by
  have hins : insert a (S.erase a) = S := Finset.insert_erase ha
  have hnot : a ∉ S.erase a := Finset.notMem_erase a S
  rw [← hins, Finset.powerset_insert]
  have hdisj : Disjoint (S.erase a).powerset ((S.erase a).powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hT₂
    have ha_in : a ∈ insert a R := Finset.mem_insert_self a R
    exact hnot (Finset.mem_powerset.mp hT₁ ha_in)
  have hinj : Set.InjOn (insert a) ((S.erase a).powerset : Set (Finset α)) := by
    intro R₁ hR₁ R₂ hR₂ hEq
    have h1 : a ∉ R₁ := fun h => hnot (Finset.mem_powerset.mp hR₁ h)
    have h2 : a ∉ R₂ := fun h => hnot (Finset.mem_powerset.mp hR₂ h)
    have he1 : (insert a R₁).erase a = R₁ := Finset.erase_insert h1
    have he2 : (insert a R₂).erase a = R₂ := Finset.erase_insert h2
    rw [← he1, ← he2, hEq]
  rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib,
    Finset.erase_insert hnot]

omit [Fintype K] [CharP K 2] in
/-- Splitting a sum over `S.powerset` into 4-element groups by pulling out two distinct elements `a, b ∈ S`. -/
private lemma sum_powerset_extract_two {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (f : Finset α → ℝ) :
    ∑ T ∈ S.powerset, f T =
      ∑ R ∈ ((S.erase a).erase b).powerset,
        (f R + f (insert a R) + f (insert b R) + f (insert a (insert b R))) := by
  rw [sum_powerset_extract_one ha f]
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  rw [sum_powerset_extract_one hb' (fun R => f R + f (insert a R))]
  refine Finset.sum_congr rfl fun R _ => by ring

/-- **Step F1 (`extendedPhysSum_pointwise_charge`, `CP20-Q4 §9`, lines 309–323)**:
Pointwise bound on `|extendedPhysSum γ Z Kstar W n F|` via four-term second differences
and injective charging to active positive-degree divisors without upper-band prime factors. -/
theorem extendedPhysSum_pointwise_charge {γ : K} (hγ : γ ≠ 0) {W Z R0 Kstar n : ℕ}
    (hn1 : 1 ≤ n) (hW1 : 1 ≤ W) (hR0Z : R0 ≤ Z) (hWK : 2 * W + Kstar ≤ 3 * W)
    {F : K[X]} (hF : F ∈ polyBox K γ n) :
    |extendedPhysSum γ Z Kstar W n F| ≤
      nonposAbsSum γ Z Kstar W n F +
      (10 * ((min (secondSmallDeg K Z W (monicY γ F)) W : ℕ) : ℝ) ^ 2 / (W : ℝ)) *
        ∑ d ∈ Finset.Icc 1 (2 * W),
          (((CP20.Divisor.monics K (n + d)).filter
            (fun L => L ∣ monicY γ F ∧ ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L)).card : ℝ) := by
  obtain ⟨hYm, hYsq, _, _⟩ := monicY_props hγ hn1 hF
  set Y₀ := monicY γ F
  set S_Y := smallPrimes Z Y₀
  set L_Y := largePrimes Z Y₀
  set V_dom := L_Y.powerset.filter (fun S => n - Kstar < CP20.Divisor.weight S)
  set b := secondSmallDeg K Z W Y₀
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  -- The target set of eligible positive divisors `(d, L)` with `1 ≤ d ≤ 2W`, `L ∣ Y₀`, and no upper-band prime.
  let tFam : ℕ → Finset K[X] := fun d =>
    (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ Y₀ ∧ ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L)
  let target : Finset (Σ d : ℕ, K[X]) := (Finset.Icc 1 (2 * W)).sigma tFam
  have htarget_card : (target.card : ℝ) =
      ∑ d ∈ Finset.Icc 1 (2 * W), ((tFam d).card : ℝ) := by
    dsimp only [target]
    rw [Finset.card_sigma, Nat.cast_sum]
  rw [← htarget_card]
  -- Helper: any `(S, T)` with `S ∈ V_dom`, `T ⊆ S_Y`, and `n < deg S + deg T < n + 2W` produces an element of `target`
  -- whose `largePrimes Z L = S` and `smallPrimes Z L = T`!
  have hbuild_target : ∀ {S T : Finset K[X]}, S ∈ V_dom → T ⊆ S_Y →
      n < CP20.Divisor.weight S + CP20.Divisor.weight T →
      CP20.Divisor.weight S + CP20.Divisor.weight T < n + 2 * W →
      (⟨CP20.Divisor.weight S + CP20.Divisor.weight T - n,
          CP20.Divisor.block S * CP20.Divisor.block T⟩ : Σ _ : ℕ, K[X]) ∈ target ∧
      largePrimes Z (CP20.Divisor.block S * CP20.Divisor.block T) = S ∧
      smallPrimes Z (CP20.Divisor.block S * CP20.Divisor.block T) = T := by
    intro S T hS hT hgt hlt
    obtain ⟨hSpow, hSgt⟩ := Finset.mem_filter.mp hS
    have hSsub_L : S ⊆ L_Y := Finset.mem_powerset.mp hSpow
    have hSsub : S ⊆ CP20.Divisor.primes Y₀ := hSsub_L.trans (Finset.filter_subset _ _)
    have hTsub : T ⊆ CP20.Divisor.primes Y₀ := hT.trans (Finset.filter_subset _ _)
    have hdisj : Disjoint S T :=
      Disjoint.mono hSsub_L hT (smallPrimes_disjoint_largePrimes Z Y₀).symm
    have hunion_blk : CP20.Divisor.block S * CP20.Divisor.block T = CP20.Divisor.block (S ∪ T) := by
      unfold CP20.Divisor.block; exact (Finset.prod_union hdisj).symm
    have hbp := CP20.Divisor.block_props hYm (Finset.union_subset hSsub hTsub)
    set d := CP20.Divisor.weight S + CP20.Divisor.weight T - n
    have hdegL : (CP20.Divisor.block (S ∪ T)).natDegree = n + d := by
      rw [hbp.2.2.2.1]
      have hsu : CP20.Divisor.weight (S ∪ T) = CP20.Divisor.weight S + CP20.Divisor.weight T :=
        Finset.sum_union hdisj
      rw [hsu]; omega
    have hpr_L : CP20.Divisor.primes (CP20.Divisor.block (S ∪ T)) = S ∪ T := by
      unfold CP20.Divisor.primes; rw [hbp.2.2.1]; ext Q; simp
    have hlg_L : largePrimes Z (CP20.Divisor.block (S ∪ T)) = S := by
      ext Q; simp only [largePrimes, Finset.mem_filter, hpr_L, Finset.mem_union]
      constructor
      · rintro ⟨hQS | hQT, hdeg⟩
        · exact hQS
        · have := (Finset.mem_filter.mp (hT hQT)).2; omega
      · intro hQS; exact ⟨Or.inl hQS, (Finset.mem_filter.mp (hSsub_L hQS)).2⟩
    have hsm_L : smallPrimes Z (CP20.Divisor.block (S ∪ T)) = T := by
      ext Q; simp only [smallPrimes, Finset.mem_filter, hpr_L, Finset.mem_union]
      constructor
      · rintro ⟨hQS | hQT, hdeg⟩
        · have := (Finset.mem_filter.mp (hSsub_L hQS)).2; omega
        · exact hQT
      · intro hQT; exact ⟨Or.inr hQT, (Finset.mem_filter.mp (hT hQT)).2⟩
    have hno_up : ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ CP20.Divisor.block (S ∪ T) := by
      intro P hPup hPdvd
      obtain ⟨hPirr, hPgt3W⟩ := Finset.mem_filter.mp hPup
      obtain ⟨hPm, hPi, _, hPleR0⟩ := mem_irreduciblesUpTo.mp hPirr
      have hPpr : P ∈ CP20.Divisor.primes (CP20.Divisor.block (S ∪ T)) :=
        (CP20.Divisor.mem_primes hbp.1.ne_zero).mpr ⟨hPi, hPm, hPdvd⟩
      have hPsm : P ∈ smallPrimes Z (CP20.Divisor.block (S ∪ T)) :=
        Finset.mem_filter.mpr ⟨hPpr, le_trans hPleR0 hR0Z⟩
      rw [hsm_L] at hPsm
      have hP_le_T : P.natDegree ≤ CP20.Divisor.weight T :=
        Finset.single_le_sum (f := Polynomial.natDegree) (fun _ _ => Nat.zero_le _) hPsm
      omega
    rw [hunion_blk]
    refine ⟨Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨by change 1 ≤ d; omega, by change d ≤ 2 * W; omega⟩, ?_⟩,
      hlg_L, hsm_L⟩
    dsimp only [tFam]
    exact Finset.mem_filter.mpr ⟨CP20.Divisor.mem_monics.mpr ⟨hbp.1, hdegL⟩, hbp.2.1, hno_up⟩
  -- Split into Case 1 (`S_Y.card < 2`) and Case 2 (`2 ≤ S_Y.card`)
  by_cases h2 : 2 ≤ S_Y.card
  · -- Case 2: At least two small primes `P₁ ≠ P₂` with `a = deg P₁ ≤ b = deg P₂`.
    have h1 : S_Y.Nonempty := Finset.card_pos.mp (by omega)
    set P₁ := (Finset.exists_min_image S_Y Polynomial.natDegree h1).choose
    have hP₁_spec := (Finset.exists_min_image S_Y Polynomial.natDegree h1).choose_spec
    have h1' : (S_Y.erase P₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hP₁_spec.1]; omega
    set P₂ := (Finset.exists_min_image (S_Y.erase P₁) Polynomial.natDegree h1').choose
    have hP₂_spec := (Finset.exists_min_image (S_Y.erase P₁) Polynomial.natDegree h1').choose_spec
    have hP₁_mem : P₁ ∈ S_Y := hP₁_spec.1
    have hP₂_mem : P₂ ∈ S_Y := Finset.mem_of_mem_erase hP₂_spec.1
    have hP12_ne : P₁ ≠ P₂ := (Finset.mem_erase.mp hP₂_spec.1).1.symm
    have hdeg_le : P₁.natDegree ≤ P₂.natDegree := hP₁_spec.2 P₂ hP₂_mem
    have hb_eq : b = P₂.natDegree := by
      dsimp only [b, secondSmallDeg]
      rw [dite_eq_left h2]
    set S_rest := (S_Y.erase P₁).erase P₂
    -- Four-term value for a group `(S, R) ∈ V_dom ×ˢ S_rest.powerset`
    let grpVal : Finset K[X] → Finset K[X] → ℝ := fun S R =>
      let fT : Finset K[X] → ℝ := fun T =>
        (CP20.mobius (CP20.Divisor.block S) : ℝ) * ((-1 : ℝ) ^ T.card) *
          g (W : ℝ) (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ))
      fT R + fT (insert P₁ R) + fT (insert P₂ R) + fT (insert P₁ (insert P₂ R))
    have hphi_split : extendedPhysSum γ Z Kstar W n F =
        ∑ S ∈ V_dom, ∑ R ∈ S_rest.powerset, grpVal S R := by
      unfold extendedPhysSum
      refine Finset.sum_congr rfl fun S _ => ?_
      exact sum_powerset_extract_two hP₁_mem hP₂_mem hP12_ne _
    -- Four-term second-difference bound via `g_second_diff_sq_bound`!
    have hgrp_bound : ∀ S ∈ V_dom, ∀ R ∈ S_rest.powerset,
        |grpVal S R| ≤ 10 * ((min b W : ℕ) : ℝ) ^ 2 / (W : ℝ) := by
      intro S _ R hR
      have hRsub : R ⊆ S_rest := Finset.mem_powerset.mp hR
      have hP₁_notR : P₁ ∉ R := fun h =>
        (Finset.notMem_erase P₁ S_Y) (Finset.mem_of_mem_erase (hRsub h))
      have hP₂_notR : P₂ ∉ R := fun h =>
        (Finset.notMem_erase P₂ (S_Y.erase P₁)) (hRsub h)
      have hP₁_not_ins : P₁ ∉ insert P₂ R := by
        simp [hP12_ne, hP₁_notR]
      have hcard1 : (insert P₁ R).card = R.card + 1 := Finset.card_insert_of_notMem hP₁_notR
      have hcard2 : (insert P₂ R).card = R.card + 1 := Finset.card_insert_of_notMem hP₂_notR
      have hcard12 : (insert P₁ (insert P₂ R)).card = R.card + 2 := by
        rw [Finset.card_insert_of_notMem hP₁_not_ins, hcard2]
      have hwt1 : CP20.Divisor.weight (insert P₁ R) = CP20.Divisor.weight R + P₁.natDegree := by
        unfold CP20.Divisor.weight; rw [Finset.sum_insert hP₁_notR, add_comm]
      have hwt2 : CP20.Divisor.weight (insert P₂ R) = CP20.Divisor.weight R + P₂.natDegree := by
        unfold CP20.Divisor.weight; rw [Finset.sum_insert hP₂_notR, add_comm]
      have hwt12 : CP20.Divisor.weight (insert P₁ (insert P₂ R)) =
          CP20.Divisor.weight R + P₁.natDegree + P₂.natDegree := by
        unfold CP20.Divisor.weight
        rw [Finset.sum_insert hP₁_not_ins, Finset.sum_insert hP₂_notR]; omega
      set x : ℝ := ((CP20.Divisor.weight S + CP20.Divisor.weight R : ℕ) : ℝ) - (n : ℝ)
      have hgrp_eq : grpVal S R =
          (CP20.mobius (CP20.Divisor.block S) : ℝ) * ((-1 : ℝ) ^ R.card) *
            (g (W : ℝ) x - g (W : ℝ) (x + (P₁.natDegree : ℝ)) -
              g (W : ℝ) (x + (P₂.natDegree : ℝ)) +
              g (W : ℝ) (x + (P₁.natDegree : ℝ) + (P₂.natDegree : ℝ))) := by
        dsimp only [grpVal]
        rw [hcard1, hcard2, hcard12, hwt1, hwt2, hwt12]
        have hx0 : (((CP20.Divisor.weight S + CP20.Divisor.weight R : ℕ) : ℝ) - (n : ℝ)) = x := rfl
        have hx1 : (((CP20.Divisor.weight S + (CP20.Divisor.weight R + P₁.natDegree) : ℕ) : ℝ) - (n : ℝ)) =
            x + (P₁.natDegree : ℝ) := by dsimp only [x]; push_cast; ring
        have hx2 : (((CP20.Divisor.weight S + (CP20.Divisor.weight R + P₂.natDegree) : ℕ) : ℝ) - (n : ℝ)) =
            x + (P₂.natDegree : ℝ) := by dsimp only [x]; push_cast; ring
        have hx12 : (((CP20.Divisor.weight S + (CP20.Divisor.weight R + P₁.natDegree + P₂.natDegree) : ℕ) : ℝ) - (n : ℝ)) =
            x + (P₁.natDegree : ℝ) + (P₂.natDegree : ℝ) := by dsimp only [x]; push_cast; ring
        rw [hx0, hx1, hx2, hx12, pow_succ, pow_add]
        norm_num
        ring
      rw [hgrp_eq, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      have hmu_le : |(CP20.mobius (CP20.Divisor.block S) : ℝ)| ≤ 1 := by
        unfold CP20.mobius; split_ifs <;> simp
      refine (mul_le_of_le_one_left (abs_nonneg _) hmu_le).trans ?_
      have hsd := g_second_diff_sq_bound hW_pos x (P₁.natDegree : ℝ) (P₂.natDegree : ℝ)
        (Nat.cast_nonneg _) (by exact_mod_cast hdeg_le)
      rw [hb_eq, Nat.cast_min]
      exact hsd
    -- Active predicate for a group `(S, R)`: at least one of the 4 elements has `n < deg < n + 2W`
    let grpList : Finset K[X] → List (Finset K[X]) := fun R =>
      [R, insert P₁ R, insert P₂ R, insert P₁ (insert P₂ R)]
    let isActive : Finset K[X] × Finset K[X] → Prop := fun sr =>
      ∃ T ∈ grpList sr.2,
        n < CP20.Divisor.weight sr.1 + CP20.Divisor.weight T ∧
        CP20.Divisor.weight sr.1 + CP20.Divisor.weight T < n + 2 * W
    -- Split `V_dom ×ˢ S_rest.powerset` into active and inactive groups
    have hsplit_act :
        |extendedPhysSum γ Z Kstar W n F| ≤
          (∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter (fun sr => ¬ isActive sr), |grpVal sr.1 sr.2|) +
          (∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter isActive, |grpVal sr.1 sr.2|) := by
      rw [hphi_split, ← Finset.sum_product']
      calc
        |∑ sr ∈ V_dom ×ˢ S_rest.powerset, grpVal sr.1 sr.2|
            ≤ ∑ sr ∈ V_dom ×ˢ S_rest.powerset, |grpVal sr.1 sr.2| := Finset.abs_sum_le_sum_abs _ _
        _ = (∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter isActive, |grpVal sr.1 sr.2|) +
            (∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter (fun sr => ¬ isActive sr), |grpVal sr.1 sr.2|) :=
              (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        _ = _ := add_comm _ _
    -- Inactive groups are bounded by `nonposAbsSum`!
    have hinact_le :
        ∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter (fun sr => ¬ isActive sr), |grpVal sr.1 sr.2| ≤
          nonposAbsSum γ Z Kstar W n F := by
      let nonposT : Finset K[X] → Finset K[X] → ℝ := fun S T =>
        if CP20.Divisor.weight S + CP20.Divisor.weight T ≤ n then
          |g (W : ℝ) (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ))|
        else 0
      have hterm_inact : ∀ sr ∈ (V_dom ×ˢ S_rest.powerset).filter (fun sr => ¬ isActive sr),
          |grpVal sr.1 sr.2| ≤
            nonposT sr.1 sr.2 + nonposT sr.1 (insert P₁ sr.2) +
            nonposT sr.1 (insert P₂ sr.2) + nonposT sr.1 (insert P₁ (insert P₂ sr.2)) := by
        intro sr hsr
        have hnot := (Finset.mem_filter.mp hsr).2
        have hsingle : ∀ T ∈ grpList sr.2,
            |(CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * ((-1 : ℝ) ^ T.card) *
              g (W : ℝ) (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ))| ≤
            nonposT sr.1 T := by
          intro T hT
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
          have hmu_le : |(CP20.mobius (CP20.Divisor.block sr.1) : ℝ)| ≤ 1 := by
            unfold CP20.mobius; split_ifs <;> simp
          refine (mul_le_of_le_one_left (abs_nonneg _) hmu_le).trans ?_
          dsimp only [nonposT]
          by_cases hle : CP20.Divisor.weight sr.1 + CP20.Divisor.weight T ≤ n
          · simp [hle]
          · simp only [hle, ↓reduceIte]
            have hge2W : n + 2 * W ≤ CP20.Divisor.weight sr.1 + CP20.Divisor.weight T := by
              by_contra hlt
              exact hnot ⟨T, hT, by omega, by omega⟩
            have hgz : g (W : ℝ) (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ)) = 0 := by
              apply g_eq_zero hW_pos
              have hnn : (0 : ℝ) ≤ ((CP20.Divisor.weight sr.1 + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ) := by
                have : (n : ℝ) ≤ ((CP20.Divisor.weight sr.1 + CP20.Divisor.weight T : ℕ) : ℝ) := by
                  exact_mod_cast (show n ≤ CP20.Divisor.weight sr.1 + CP20.Divisor.weight T by omega)
                linarith
              rw [abs_of_nonneg hnn]
              have h2 : (n : ℝ) + 2 * (W : ℝ) ≤ ((CP20.Divisor.weight sr.1 + CP20.Divisor.weight T : ℕ) : ℝ) := by
                exact_mod_cast hge2W
              linarith
            rw [hgz, abs_zero]
        dsimp only [grpVal]
        have h1 := hsingle sr.2 (by simp [grpList])
        have h2 := hsingle (insert P₁ sr.2) (by simp [grpList])
        have h3 := hsingle (insert P₂ sr.2) (by simp [grpList])
        have h4 := hsingle (insert P₁ (insert P₂ sr.2)) (by simp [grpList])
        have htri1 := abs_add_le
          ((CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ sr.2.card *
              g (W : ℝ) (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight sr.2 : ℕ) : ℝ) - (n : ℝ)) +
            (CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ (insert P₁ sr.2).card *
              g (W : ℝ) (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight (insert P₁ sr.2) : ℕ) : ℝ) - (n : ℝ)) +
            (CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ (insert P₂ sr.2).card *
              g (W : ℝ) (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight (insert P₂ sr.2) : ℕ) : ℝ) - (n : ℝ)))
          ((CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ (insert P₁ (insert P₂ sr.2)).card *
            g (W : ℝ) (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight (insert P₁ (insert P₂ sr.2)) : ℕ) : ℝ) - (n : ℝ)))
        have htri2 := abs_add_le
          ((CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ sr.2.card *
              g (W : ℝ) (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight sr.2 : ℕ) : ℝ) - (n : ℝ)) +
            (CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ (insert P₁ sr.2).card *
              g (W : ℝ) (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight (insert P₁ sr.2) : ℕ) : ℝ) - (n : ℝ)))
          ((CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ (insert P₂ sr.2).card *
            g (W : ℝ) (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight (insert P₂ sr.2) : ℕ) : ℝ) - (n : ℝ)))
        have htri3 := abs_add_le
          ((CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ sr.2.card *
            g (W : ℝ) (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight sr.2 : ℕ) : ℝ) - (n : ℝ)))
          ((CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ (insert P₁ sr.2).card *
            g (W : ℝ) (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight (insert P₁ sr.2) : ℕ) : ℝ) - (n : ℝ)))
        linarith
      have htot_nonpos :
          ∑ sr ∈ V_dom ×ˢ S_rest.powerset,
            (nonposT sr.1 sr.2 + nonposT sr.1 (insert P₁ sr.2) +
              nonposT sr.1 (insert P₂ sr.2) + nonposT sr.1 (insert P₁ (insert P₂ sr.2))) =
          nonposAbsSum γ Z Kstar W n F := by
        rw [Finset.sum_product]
        unfold nonposAbsSum
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [← sum_powerset_extract_two hP₁_mem hP₂_mem hP12_ne (nonposT S)]
        dsimp only [nonposT]
        rw [← Finset.sum_filter]
      calc
        ∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter (fun sr => ¬ isActive sr), |grpVal sr.1 sr.2|
            ≤ ∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter (fun sr => ¬ isActive sr),
                (nonposT sr.1 sr.2 + nonposT sr.1 (insert P₁ sr.2) +
                  nonposT sr.1 (insert P₂ sr.2) + nonposT sr.1 (insert P₁ (insert P₂ sr.2))) :=
              Finset.sum_le_sum hterm_inact
        _ ≤ ∑ sr ∈ V_dom ×ˢ S_rest.powerset,
              (nonposT sr.1 sr.2 + nonposT sr.1 (insert P₁ sr.2) +
                nonposT sr.1 (insert P₂ sr.2) + nonposT sr.1 (insert P₁ (insert P₂ sr.2))) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun sr _ _ => by
                have hnn : ∀ T, 0 ≤ nonposT sr.1 T := fun T => by dsimp only [nonposT]; split_ifs <;> positivity
                linarith [hnn sr.2, hnn (insert P₁ sr.2), hnn (insert P₂ sr.2), hnn (insert P₁ (insert P₂ sr.2))])
        _ = nonposAbsSum γ Z Kstar W n F := htot_nonpos
    -- Active groups map injectively into `target`!
    have hact_card : ((V_dom ×ˢ S_rest.powerset).filter isActive).card ≤ target.card := by
      let chooseT : Finset K[X] × Finset K[X] → Finset K[X] := fun sr =>
        if h : isActive sr then h.choose else ∅
      let φ : Finset K[X] × Finset K[X] → Σ _ : ℕ, K[X] := fun sr =>
        ⟨CP20.Divisor.weight sr.1 + CP20.Divisor.weight (chooseT sr) - n,
          CP20.Divisor.block sr.1 * CP20.Divisor.block (chooseT sr)⟩
      have hT_props : ∀ sr ∈ (V_dom ×ˢ S_rest.powerset).filter isActive,
          chooseT sr ⊆ S_Y ∧
          ((chooseT sr).erase P₁).erase P₂ = sr.2 ∧
          n < CP20.Divisor.weight sr.1 + CP20.Divisor.weight (chooseT sr) ∧
          CP20.Divisor.weight sr.1 + CP20.Divisor.weight (chooseT sr) < n + 2 * W := by
        intro sr hsr
        obtain ⟨hprod, hact⟩ := Finset.mem_filter.mp hsr
        have hRsub : sr.2 ⊆ S_rest := Finset.mem_powerset.mp (Finset.mem_product.mp hprod).2
        have hRsub_SY : sr.2 ⊆ S_Y := hRsub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        have hP₁_notR : P₁ ∉ sr.2 := fun h => (Finset.notMem_erase P₁ S_Y) (Finset.mem_of_mem_erase (hRsub h))
        have hP₂_notR : P₂ ∉ sr.2 := fun h => (Finset.notMem_erase P₂ (S_Y.erase P₁)) (hRsub h)
        have hch : chooseT sr = hact.choose := dite_eq_left hact
        have hspec := hact.choose_spec
        rw [← hch] at hspec
        obtain ⟨hmem_list, hgt, hlt⟩ := hspec
        refine ⟨?_, ?_, hgt, hlt⟩
        · simp only [grpList, List.mem_cons, List.not_mem_nil, or_false] at hmem_list
          rcases hmem_list with heq | heq | heq | heq <;> rw [heq]
          · exact hRsub_SY
          · exact Finset.insert_subset_iff.mpr ⟨hP₁_mem, hRsub_SY⟩
          · exact Finset.insert_subset_iff.mpr ⟨hP₂_mem, hRsub_SY⟩
          · exact Finset.insert_subset_iff.mpr ⟨hP₁_mem, Finset.insert_subset_iff.mpr ⟨hP₂_mem, hRsub_SY⟩⟩
        · simp only [grpList, List.mem_cons, List.not_mem_nil, or_false] at hmem_list
          rcases hmem_list with heq | heq | heq | heq <;> rw [heq]
          · rw [Finset.erase_eq_of_notMem hP₁_notR, Finset.erase_eq_of_notMem hP₂_notR]
          · rw [Finset.erase_insert hP₁_notR, Finset.erase_eq_of_notMem hP₂_notR]
          · have h1 : (insert P₂ sr.2).erase P₁ = insert P₂ sr.2 :=
              Finset.erase_eq_of_notMem (by simp [hP12_ne, hP₁_notR])
            rw [h1, Finset.erase_insert hP₂_notR]
          · have h1 : P₁ ∉ insert P₂ sr.2 := by simp [hP12_ne, hP₁_notR]
            rw [Finset.erase_insert h1, Finset.erase_insert hP₂_notR]
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro sr hsr
        rw [Finset.mem_coe] at hsr ⊢
        have hS := (Finset.mem_product.mp (Finset.mem_filter.mp hsr).1).1
        obtain ⟨hTsub, _, hgt, hlt⟩ := hT_props sr hsr
        exact (hbuild_target hS hTsub hgt hlt).1
      · intro sr₁ hsr₁ sr₂ hsr₂ hEq
        rw [Finset.mem_coe] at hsr₁ hsr₂
        have hS₁ := (Finset.mem_product.mp (Finset.mem_filter.mp hsr₁).1).1
        have hS₂ := (Finset.mem_product.mp (Finset.mem_filter.mp hsr₂).1).1
        obtain ⟨hT₁sub, hR₁eq, hgt₁, hlt₁⟩ := hT_props sr₁ hsr₁
        obtain ⟨hT₂sub, hR₂eq, hgt₂, hlt₂⟩ := hT_props sr₂ hsr₂
        have hb₁ := hbuild_target hS₁ hT₁sub hgt₁ hlt₁
        have hb₂ := hbuild_target hS₂ hT₂sub hgt₂ hlt₂
        have hblk : CP20.Divisor.block sr₁.1 * CP20.Divisor.block (chooseT sr₁) =
            CP20.Divisor.block sr₂.1 * CP20.Divisor.block (chooseT sr₂) := congrArg Sigma.snd hEq
        have hSeq : sr₁.1 = sr₂.1 := by rw [← hb₁.2.1, ← hb₂.2.1, hblk]
        have hTeq : chooseT sr₁ = chooseT sr₂ := by rw [← hb₁.2.2, ← hb₂.2.2, hblk]
        have hReq : sr₁.2 = sr₂.2 := by rw [← hR₁eq, ← hR₂eq, hTeq]
        exact Prod.ext hSeq hReq
    have hact_le :
        ∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter isActive, |grpVal sr.1 sr.2| ≤
          (10 * ((min b W : ℕ) : ℝ) ^ 2 / (W : ℝ)) * (target.card : ℝ) := by
      calc
        ∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter isActive, |grpVal sr.1 sr.2|
            ≤ ∑ _sr ∈ (V_dom ×ˢ S_rest.powerset).filter isActive,
                (10 * ((min b W : ℕ) : ℝ) ^ 2 / (W : ℝ)) := by
              refine Finset.sum_le_sum fun sr hsr => ?_
              obtain ⟨hS, hR⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hsr).1
              exact hgrp_bound sr.1 hS sr.2 hR
        _ = (((V_dom ×ˢ S_rest.powerset).filter isActive).card : ℝ) *
              (10 * ((min b W : ℕ) : ℝ) ^ 2 / (W : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (target.card : ℝ) * (10 * ((min b W : ℕ) : ℝ) ^ 2 / (W : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hact_card) (by positivity)
        _ = (10 * ((min b W : ℕ) : ℝ) ^ 2 / (W : ℝ)) * (target.card : ℝ) := mul_comm _ _
    linarith
  · -- Case 1: `S_Y.card ≤ 1` (`b = W`, so `10 * (min b W)^2 / W = 10 * W`).
    have hSY_le1 : S_Y.card ≤ 1 := by omega
    have hb_eq : b = W := by dsimp only [b, secondSmallDeg]; rw [dite_eq_right h2]
    have h10W : 10 * ((min b W : ℕ) : ℝ) ^ 2 / (W : ℝ) = 10 * (W : ℝ) := by
      rw [hb_eq, min_self]
      field_simp [hW_pos.ne']
    rw [h10W]
    let innerS : Finset K[X] → ℝ := fun S =>
      ∑ T ∈ S_Y.powerset,
        (CP20.mobius (CP20.Divisor.block S) : ℝ) * ((-1 : ℝ) ^ T.card) *
          g (W : ℝ) (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ))
    let isActS : Finset K[X] → Prop := fun S =>
      ∃ T ∈ S_Y.powerset,
        n < CP20.Divisor.weight S + CP20.Divisor.weight T ∧
        CP20.Divisor.weight S + CP20.Divisor.weight T < n + 2 * W
    have hsplit : |extendedPhysSum γ Z Kstar W n F| ≤
        (∑ S ∈ V_dom.filter (fun S => ¬ isActS S), |innerS S|) +
        (∑ S ∈ V_dom.filter isActS, |innerS S|) := by
      change |∑ S ∈ V_dom, innerS S| ≤ _
      calc
        |∑ S ∈ V_dom, innerS S| ≤ ∑ S ∈ V_dom, |innerS S| := Finset.abs_sum_le_sum_abs _ _
        _ = (∑ S ∈ V_dom.filter isActS, |innerS S|) + (∑ S ∈ V_dom.filter (fun S => ¬ isActS S), |innerS S|) :=
              (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        _ = _ := add_comm _ _
    -- Inactive `S` contribute at most `nonposAbsSum`
    have hinact_le : ∑ S ∈ V_dom.filter (fun S => ¬ isActS S), |innerS S| ≤ nonposAbsSum γ Z Kstar W n F := by
      have hterm : ∀ S ∈ V_dom.filter (fun S => ¬ isActS S),
          |innerS S| ≤ ∑ T ∈ S_Y.powerset.filter (fun T => CP20.Divisor.weight S + CP20.Divisor.weight T ≤ n),
            |g (W : ℝ) (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ))| := by
        intro S hS
        have hnot := (Finset.mem_filter.mp hS).2
        dsimp only [innerS]
        have hsub :
            ∑ T ∈ S_Y.powerset,
              (CP20.mobius (CP20.Divisor.block S) : ℝ) * ((-1 : ℝ) ^ T.card) *
                g (W : ℝ) (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ)) =
            ∑ T ∈ S_Y.powerset.filter (fun T => CP20.Divisor.weight S + CP20.Divisor.weight T ≤ n),
              (CP20.mobius (CP20.Divisor.block S) : ℝ) * ((-1 : ℝ) ^ T.card) *
                g (W : ℝ) (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ)) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun T hT hTnot => ?_
          have hgt : n < CP20.Divisor.weight S + CP20.Divisor.weight T := by
            simp only [Finset.mem_filter, hT, true_and] at hTnot; omega
          have hge2W : n + 2 * W ≤ CP20.Divisor.weight S + CP20.Divisor.weight T := by
            by_contra hlt; exact hnot ⟨T, hT, hgt, by omega⟩
          have hgz : g (W : ℝ) (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ)) = 0 := by
            apply g_eq_zero hW_pos
            have hnn : (0 : ℝ) ≤ ((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ) := by
              have : (n : ℝ) ≤ ((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) := by exact_mod_cast hgt.le
              linarith
            rw [abs_of_nonneg hnn]
            have h2 : (n : ℝ) + 2 * (W : ℝ) ≤ ((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) := by
              exact_mod_cast hge2W
            linarith
          rw [hgz, mul_zero]
        rw [hsub]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun T _ => ?_)
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
        have hmu_le : |(CP20.mobius (CP20.Divisor.block S) : ℝ)| ≤ 1 := by
          unfold CP20.mobius; split_ifs <;> simp
        exact mul_le_of_le_one_left (abs_nonneg _) hmu_le
      calc
        ∑ S ∈ V_dom.filter (fun S => ¬ isActS S), |innerS S|
            ≤ ∑ S ∈ V_dom.filter (fun S => ¬ isActS S),
                ∑ T ∈ S_Y.powerset.filter (fun T => CP20.Divisor.weight S + CP20.Divisor.weight T ≤ n),
                  |g (W : ℝ) (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ))| :=
              Finset.sum_le_sum hterm
        _ ≤ ∑ S ∈ V_dom,
              ∑ T ∈ S_Y.powerset.filter (fun T => CP20.Divisor.weight S + CP20.Divisor.weight T ≤ n),
                |g (W : ℝ) (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ))| :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        _ = nonposAbsSum γ Z Kstar W n F := rfl
    -- Each active `S` has `|innerS S| ≤ 4 * W ≤ 10 * W`, and active `S` inject into `target`!
    have hact_each : ∀ S ∈ V_dom, |innerS S| ≤ 10 * (W : ℝ) := by
      intro S _
      dsimp only [innerS]
      have hpow_card : (S_Y.powerset.card : ℝ) ≤ 2 := by
        rw [Finset.card_powerset]
        have : 2 ^ S_Y.card ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hSY_le1
        exact_mod_cast this
      calc
        |∑ T ∈ S_Y.powerset, _|
            ≤ ∑ T ∈ S_Y.powerset, |(CP20.mobius (CP20.Divisor.block S) : ℝ) * ((-1 : ℝ) ^ T.card) *
                g (W : ℝ) (((CP20.Divisor.weight S + CP20.Divisor.weight T : ℕ) : ℝ) - (n : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _T ∈ S_Y.powerset, (2 * (W : ℝ)) := by
              refine Finset.sum_le_sum fun T _ => ?_
              rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
              have hmu_le : |(CP20.mobius (CP20.Divisor.block S) : ℝ)| ≤ 1 := by
                unfold CP20.mobius; split_ifs <;> simp
              exact (mul_le_of_le_one_left (abs_nonneg _) hmu_le).trans (abs_g_le hW_pos _)
        _ = (S_Y.powerset.card : ℝ) * (2 * (W : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (2 * (W : ℝ)) := mul_le_mul_of_nonneg_right hpow_card (by positivity)
        _ ≤ 10 * (W : ℝ) := by linarith
    have hact_card : (V_dom.filter isActS).card ≤ target.card := by
      let chooseT : Finset K[X] → Finset K[X] := fun S => if h : isActS S then h.choose else ∅
      let φ : Finset K[X] → Σ _ : ℕ, K[X] := fun S =>
        ⟨CP20.Divisor.weight S + CP20.Divisor.weight (chooseT S) - n,
          CP20.Divisor.block S * CP20.Divisor.block (chooseT S)⟩
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro S hS
        rw [Finset.mem_coe] at hS ⊢
        obtain ⟨hSV, hact⟩ := Finset.mem_filter.mp hS
        have hch : chooseT S = hact.choose := dite_eq_left hact
        have hspec := hact.choose_spec
        rw [← hch] at hspec
        exact (hbuild_target hSV (Finset.mem_powerset.mp hspec.1) hspec.2.1 hspec.2.2).1
      · intro S₁ hS₁ S₂ hS₂ hEq
        rw [Finset.mem_coe] at hS₁ hS₂
        obtain ⟨hS₁V, hact₁⟩ := Finset.mem_filter.mp hS₁
        obtain ⟨hS₂V, hact₂⟩ := Finset.mem_filter.mp hS₂
        have hch₁ : chooseT S₁ = hact₁.choose := dite_eq_left hact₁
        have hch₂ : chooseT S₂ = hact₂.choose := dite_eq_left hact₂
        have hspec₁ := hact₁.choose_spec; rw [← hch₁] at hspec₁
        have hspec₂ := hact₂.choose_spec; rw [← hch₂] at hspec₂
        have hb₁ := hbuild_target hS₁V (Finset.mem_powerset.mp hspec₁.1) hspec₁.2.1 hspec₁.2.2
        have hb₂ := hbuild_target hS₂V (Finset.mem_powerset.mp hspec₂.1) hspec₂.2.1 hspec₂.2.2
        have hblk : CP20.Divisor.block S₁ * CP20.Divisor.block (chooseT S₁) =
            CP20.Divisor.block S₂ * CP20.Divisor.block (chooseT S₂) := congrArg Sigma.snd hEq
        rw [← hb₁.2.1, ← hb₂.2.1, hblk]
    have hact_le : ∑ S ∈ V_dom.filter isActS, |innerS S| ≤ 10 * (W : ℝ) * (target.card : ℝ) := by
      calc
        ∑ S ∈ V_dom.filter isActS, |innerS S|
            ≤ ∑ _S ∈ V_dom.filter isActS, (10 * (W : ℝ)) :=
              Finset.sum_le_sum fun S hS => hact_each S (Finset.mem_filter.mp hS).1
        _ = ((V_dom.filter isActS).card : ℝ) * (10 * (W : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (target.card : ℝ) * (10 * (W : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hact_card) (by positivity)
        _ = 10 * (W : ℝ) * (target.card : ℝ) := by ring
    linarith

/-- **Step F2 (`extendedPhysSum_avg_bound`, `CP20-Q4 §9`, lines 323–327)**:
Averaging `extendedPhysSum_pointwise_charge`, applying `TwoColorSieve.weighted_min_sq_eq_sum_odd`
and Step D (`two_color_sieve_bound_eq20`), gives
`|𝔼_F[extendedPhysSum]| ≤ 16 * exp(4) * K_*^3 / (Z + 1) + 40 * C₂₀ * W * (1 + log W)^2 / n`. -/
theorem extendedPhysSum_avg_bound (hCorr : CorrelationHyp K) :
    ∃ C_phys : ℝ, 0 < C_phys ∧ ∃ N_phys : ℕ, ∀ n : ℕ, N_phys ≤ n →
      ∀ γ : K, γ ≠ 0 →
      |finAvg (polyBox K γ n) (extendedPhysSum γ (innerZ n) (innerKstar K n) (innerW n) n)| ≤
        16 * Real.exp 4 * (innerKstar K n : ℝ) ^ 3 / ((innerZ n : ℝ) + 1) +
        C_phys * (innerW n : ℝ) * (1 + Real.log (innerW n : ℝ)) ^ 2 / (n : ℝ) := by
  obtain ⟨C₂₀, hC₂₀, N₂₀, hsieve20⟩ := two_color_sieve_bound_eq20 (K := K) hCorr
  obtain ⟨N₀, hparams⟩ := innerParams_eventually K
  refine ⟨40 * C₂₀, by positivity, max N₂₀ N₀, fun n hn γ hγ => ?_⟩
  have hn20 : N₂₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hn36, _, hW1, _, hK1, _, _, hZ1, h4WKZ, _, _, _, h3WR0, h2ZnK, h2Wn, _, _, hKW⟩ := hparams n hn0
  set W := innerW n
  set Z := innerZ n
  set R0 := innerR0 n
  set Kstar := innerKstar K n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hR0Z : R0 ≤ Z := Nat.div_le_self Z 20
  -- Step 1: Take `abs_finAvg_le_finAvg_abs` and apply `extendedPhysSum_pointwise_charge`
  have hstep1 :
      |finAvg (polyBox K γ n) (extendedPhysSum γ Z Kstar W n)| ≤
        finAvg (polyBox K γ n) (nonposAbsSum γ Z Kstar W n) +
        (10 / (W : ℝ)) * ∑ d ∈ Finset.Icc 1 (2 * W),
          measureM K γ n d (fun L Q =>
            if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
              ((min (secondSmallDeg K Z W (L * Q)) W : ℕ) : ℝ) ^ 2
            else 0) := by
    refine (abs_finAvg_le_finAvg_abs _ _).trans ?_
    unfold finAvg
    rw [card_polyBox, Nat.cast_pow]
    have hsum_pt :
        ∑ F ∈ polyBox K γ n, |extendedPhysSum γ Z Kstar W n F| ≤
          (∑ F ∈ polyBox K γ n, nonposAbsSum γ Z Kstar W n F) +
          (10 / (W : ℝ)) * ∑ d ∈ Finset.Icc 1 (2 * W),
            ∑ F ∈ polyBox K γ n,
              ∑ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
                if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
                  ((min (secondSmallDeg K Z W (L * (monicY γ F / L))) W : ℕ) : ℝ) ^ 2
                else 0 := by
      have h1 :
          ∑ F ∈ polyBox K γ n, |extendedPhysSum γ Z Kstar W n F| ≤
          ∑ F ∈ polyBox K γ n,
            (nonposAbsSum γ Z Kstar W n F +
              (10 * ((min (secondSmallDeg K Z W (monicY γ F)) W : ℕ) : ℝ) ^ 2 / (W : ℝ)) *
                ∑ d ∈ Finset.Icc 1 (2 * W),
                  (((CP20.Divisor.monics K (n + d)).filter
                    (fun L => L ∣ monicY γ F ∧ ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L)).card : ℝ)) :=
        Finset.sum_le_sum fun F hF =>
          extendedPhysSum_pointwise_charge hγ (by omega) hW1 hR0Z (by omega) hF
      refine h1.trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib]
      congr 1
      have hF_rew : ∀ F ∈ polyBox K γ n,
          (10 * ((min (secondSmallDeg K Z W (monicY γ F)) W : ℕ) : ℝ) ^ 2 / (W : ℝ)) *
            ∑ d ∈ Finset.Icc 1 (2 * W),
              (((CP20.Divisor.monics K (n + d)).filter
                (fun L => L ∣ monicY γ F ∧ ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L)).card : ℝ) =
          (10 / (W : ℝ)) * ∑ d ∈ Finset.Icc 1 (2 * W),
            ∑ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
              if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
                ((min (secondSmallDeg K Z W (L * (monicY γ F / L))) W : ℕ) : ℝ) ^ 2
              else 0 := by
        intro F _
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hinner :
            ∑ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
              (if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
                ((min (secondSmallDeg K Z W (L * (monicY γ F / L))) W : ℕ) : ℝ) ^ 2
              else 0) =
            (((CP20.Divisor.monics K (n + d)).filter
              (fun L => L ∣ monicY γ F ∧ ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L)).card : ℝ) *
              ((min (secondSmallDeg K Z W (monicY γ F)) W : ℕ) : ℝ) ^ 2 := by
          rw [← Finset.sum_filter, Finset.filter_filter]
          have hconst : ∀ L ∈ (CP20.Divisor.monics K (n + d)).filter
              (fun L => L ∣ monicY γ F ∧ ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L),
              ((min (secondSmallDeg K Z W (L * (monicY γ F / L))) W : ℕ) : ℝ) ^ 2 =
              ((min (secondSmallDeg K Z W (monicY γ F)) W : ℕ) : ℝ) ^ 2 := by
            intro L hL
            obtain ⟨hLm, hLdvd, _⟩ := Finset.mem_filter.mp hL
            rw [EuclideanDomain.mul_div_cancel' (CP20.Divisor.mem_monics.mp hLm).1.ne_zero hLdvd]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        rw [hinner]; ring
      rw [Finset.sum_congr rfl hF_rew, ← Finset.mul_sum, Finset.sum_comm]
    calc
      (∑ F ∈ polyBox K γ n, |extendedPhysSum γ Z Kstar W n F|) / (Fintype.card K : ℝ) ^ n
          ≤ ((∑ F ∈ polyBox K γ n, nonposAbsSum γ Z Kstar W n F) +
              (10 / (W : ℝ)) * ∑ d ∈ Finset.Icc 1 (2 * W),
                ∑ F ∈ polyBox K γ n,
                  ∑ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
                    if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
                      ((min (secondSmallDeg K Z W (L * (monicY γ F / L))) W : ℕ) : ℝ) ^ 2
                    else 0) / (Fintype.card K : ℝ) ^ n :=
            div_le_div_of_nonneg_right hsum_pt (by positivity)
      _ = (∑ F ∈ polyBox K γ n, nonposAbsSum γ Z Kstar W n F) / (Fintype.card K : ℝ) ^ n +
            (10 / (W : ℝ)) * ∑ d ∈ Finset.Icc 1 (2 * W),
              measureM K γ n d (fun L Q =>
                if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
                  ((min (secondSmallDeg K Z W (L * Q)) W : ℕ) : ℝ) ^ 2
                else 0) := by
            rw [add_div]
            congr 1
            unfold measureM
            rw [mul_div_assoc]
            congr 1
            rw [← one_div_mul_eq_div, Finset.mul_sum]
  -- Step 2: Bound each `d ∈ Icc 1 (2 * W)` via `weighted_min_sq_eq_sum_odd` and `hsieve20`!
  have hd_bound : ∀ d ∈ Finset.Icc 1 (2 * W),
      (10 / (W : ℝ)) * measureM K γ n d (fun L Q =>
        if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
          ((min (secondSmallDeg K Z W (L * Q)) W : ℕ) : ℝ) ^ 2
        else 0) ≤
      20 * C₂₀ * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ) := by
    intro d hd
    obtain ⟨hd1, hd2W⟩ := Finset.mem_Icc.mp hd
    -- Apply `weighted_min_sq_eq_sum_odd` on the inner sum for each `F`!
    have hodd :
        measureM K γ n d (fun L Q =>
          if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
            ((min (secondSmallDeg K Z W (L * Q)) W : ℕ) : ℝ) ^ 2
          else 0) =
        ∑ j ∈ Finset.range W, ((2 * j + 1 : ℕ) : ℝ) *
          measureM K γ n d (fun L Q =>
            if (∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L) ∧ j < secondSmallDeg K Z W (L * Q)
            then (1 : ℝ) else 0) := by
      unfold measureM
      have hF_odd : ∀ F,
          ∑ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
            (if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
              ((min (secondSmallDeg K Z W (L * (monicY γ F / L))) W : ℕ) : ℝ) ^ 2
            else 0) =
          ∑ j ∈ Finset.range W, ((2 * j + 1 : ℕ) : ℝ) *
            ∑ L ∈ (CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F),
              (if (∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L) ∧ j < secondSmallDeg K Z W (L * (monicY γ F / L))
              then (1 : ℝ) else 0) := by
        intro F
        have h := weighted_min_sq_eq_sum_odd
          ((CP20.Divisor.monics K (n + d)).filter (fun L => L ∣ monicY γ F))
          (fun _ => (1 : ℝ))
          (fun L => ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L)
          (fun L => secondSmallDeg K Z W (L * (monicY γ F / L))) W
        simp only [one_mul] at h
        refine (Finset.sum_congr rfl fun L _ => ?_).trans
          (h.trans (Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun L _ => ?_)))
        · by_cases hE : ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L <;> simp [hE]
        · by_cases hE : (∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L) ∧
              j < secondSmallDeg K Z W (L * (monicY γ F / L)) <;> simp [hE]
      simp_rw [hF_odd]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [hodd, Finset.mul_sum]
    have hj_bound : ∀ j ∈ Finset.range W,
        (10 / (W : ℝ)) * (((2 * j + 1 : ℕ) : ℝ) *
          measureM K γ n d (fun L Q =>
            if (∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L) ∧ j < secondSmallDeg K Z W (L * Q)
            then (1 : ℝ) else 0)) ≤
        20 * C₂₀ * (1 + Real.log (W : ℝ)) / (n : ℝ) * (1 / ((j : ℝ) + 1)) := by
      intro j hj
      have hjW : j < W := Finset.mem_range.mp hj
      have hmono :
          measureM K γ n d (fun L Q =>
            if (∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L) ∧ j < secondSmallDeg K Z W (L * Q)
            then (1 : ℝ) else 0) ≤
          measureM K γ n d (fun L Q =>
            if (∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L) ∧
                ((irreduciblesUpTo K j).filter (fun P => P ∣ L ∨ P ∣ Q)).card ≤ 1
            then (1 : ℝ) else 0) := by
        refine measureM_mono fun F hF L hL => ?_
        obtain ⟨hLm, hLdvd⟩ := Finset.mem_filter.mp hL
        have hLmon := (CP20.Divisor.mem_monics.mp hLm).1
        have hYm := (monicY_props hγ (by omega) hF).1
        have hmulLQ : L * (monicY γ F / L) = monicY γ F :=
          EuclideanDomain.mul_div_cancel' hLmon.ne_zero hLdvd
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          refine ⟨h1.1, ?_⟩
          have hjb : j < secondSmallDeg K Z W (monicY γ F) := by rw [← hmulLQ]; exact h1.2
          exact low_events_le_one_of_lt_secondSmallDeg hYm hLmon hLdvd (by omega) hjb
        · norm_num
        · exact le_rfl
      have hs := hsieve20 n hn20 γ hγ d hd1 hd2W j hjW.le
      have hM_le := hmono.trans hs
      have hlog_le : 1 + Real.log ((j : ℝ) + 1) ≤ 1 + Real.log (W : ℝ) := by
        have h1 : (j : ℝ) + 1 ≤ (W : ℝ) := by exact_mod_cast (show j + 1 ≤ W by omega)
        have h2 := Real.log_le_log (by positivity) h1
        linarith
      have hlogj_nn : 0 ≤ 1 + Real.log ((j : ℝ) + 1) := by
        have : 0 ≤ Real.log ((j : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
        linarith
      have h2j1 : ((2 * j + 1 : ℕ) : ℝ) ≤ 2 * ((j : ℝ) + 1) := by push_cast; linarith
      have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      calc
        (10 / (W : ℝ)) * (((2 * j + 1 : ℕ) : ℝ) * _)
            ≤ (10 / (W : ℝ)) * (((2 * j + 1 : ℕ) : ℝ) *
                (C₂₀ * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _)) (by positivity)
        _ ≤ (10 / (W : ℝ)) * ((2 * ((j : ℝ) + 1)) *
                (C₂₀ * ((W : ℝ) / (n : ℝ)) * (1 + Real.log (W : ℝ)) / ((j : ℝ) + 1) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine mul_le_mul h2j1 ?_ (div_nonneg (mul_nonneg (by positivity) hlogj_nn) (sq_nonneg _)) (by positivity)
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (sq_nonneg _)
        _ = 20 * C₂₀ * (1 + Real.log (W : ℝ)) / (n : ℝ) * (1 / ((j : ℝ) + 1)) := by
              field_simp [hW_pos.ne', hn_pos.ne', hj1_pos.ne']
              ring
    have hsum_harm : ∑ j ∈ Finset.range W, (1 : ℝ) / ((j : ℝ) + 1) = harmonicSum W := by
      unfold harmonicSum
      refine Finset.sum_bij (fun j _ => j + 1)
        (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
          by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun j _ => by push_cast; rfl)
    have hharm_le : harmonicSum W ≤ 1 + Real.log (W : ℝ) := by
      suffices hgen : ∀ m : ℕ, 1 ≤ m → harmonicSum m ≤ 1 + Real.log (m : ℝ) from hgen W hW1
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp [harmonicSum]
      | succ k hk ih =>
        rw [harmonicSum_succ]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
        have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
          field_simp [hk1_pos.ne']; ring
        push_cast; linarith
    calc
      ∑ j ∈ Finset.range W, _
          ≤ ∑ j ∈ Finset.range W, (20 * C₂₀ * (1 + Real.log (W : ℝ)) / (n : ℝ) * (1 / ((j : ℝ) + 1))) :=
            Finset.sum_le_sum hj_bound
      _ = 20 * C₂₀ * (1 + Real.log (W : ℝ)) / (n : ℝ) * harmonicSum W := by
            rw [← Finset.mul_sum, hsum_harm]
      _ ≤ 20 * C₂₀ * (1 + Real.log (W : ℝ)) / (n : ℝ) * (1 + Real.log (W : ℝ)) := by
            refine mul_le_mul_of_nonneg_left hharm_le ?_
            have hlogW : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW1)
            positivity
      _ = 20 * C₂₀ * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ) := by ring
  -- Step 3: Combine `nonpos_extension_bound` and `∑_{d=1}^{2W} hd_bound`!
  have hZ3_n : 3 * Z ≤ n := by
    have h1 := (hparams n hn0).2.2.2.2.2.2.2.2.2.2.2.1
    exact le_trans h1 (Nat.div_le_self n 1000)
  have hnonpos := nonpos_extension_bound (K := K) (W := W) (Z := Z) (Kstar := Kstar) (n := n)
    hγ (by omega) hW1 (by omega) (by omega) (by omega)
  have hsum_d :
      (10 / (W : ℝ)) * ∑ d ∈ Finset.Icc 1 (2 * W),
        measureM K γ n d (fun L Q =>
          if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
            ((min (secondSmallDeg K Z W (L * Q)) W : ℕ) : ℝ) ^ 2
          else 0) ≤
      40 * C₂₀ * (W : ℝ) * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ) := by
    rw [Finset.mul_sum]
    calc
      ∑ d ∈ Finset.Icc 1 (2 * W), _
          ≤ ∑ _d ∈ Finset.Icc 1 (2 * W), (20 * C₂₀ * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ)) :=
            Finset.sum_le_sum hd_bound
      _ = ((2 * W : ℕ) : ℝ) * (20 * C₂₀ * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc, show 2 * W + 1 - 1 = 2 * W by omega, nsmul_eq_mul]
      _ = 40 * C₂₀ * (W : ℝ) * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ) := by push_cast; ring
  linarith

/-- **Final Main Theorem (`CP20-Q4` Equation (1), `q4_main_asymptotic_of_correlation`)**:
Over any fixed finite field `K` of characteristic two and any `γ ≠ 0`, conditional only on the
explicit correlation interface `CorrelationHyp K` (CP20-Q4 eqs. (5) & (8)),
`#{F ∈ polyBox K γ n : Irreducible (F^2 + X)} = (q^n / (2n)) * (1 + O_q((log n)^3 / n^(1/3)))`
for every `n ≥ 2`. -/
theorem q4_main_asymptotic_of_correlation
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (hCorr : CorrelationHyp K) (γ : K) (hγ : γ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |((countIrredFsqAddX K γ n : ℝ) - (Fintype.card K : ℝ) ^ n / (2 * (n : ℝ)))| ≤
        C * ((Fintype.card K : ℝ) ^ n / (2 * (n : ℝ))) *
          ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) := by
  obtain ⟨C_pref, hC_pref, N_pref, hpref⟩ := prefix_error_bound_eq17 (K := K) hCorr
  obtain ⟨C_phys, hC_phys, N_phys, hphys⟩ := extendedPhysSum_avg_bound (K := K) hCorr
  obtain ⟨N₀, hparams⟩ := innerParams_eventually K
  set N_big : ℕ := max (max N_pref N_phys) N₀
  -- Asymptotic constant for all `n ≥ N_big`
  set C_big : ℝ :=
    (4 + C_pref) + 32 * Real.exp 4 * (10 ^ 7 : ℝ) * 50 +
    32 * Real.exp 4 * (10 ^ 7 : ℝ) * (101 : ℝ) ^ 3 +
    C_phys * 50 * 4
  have hC_big_pos : 0 < C_big := by positivity
  -- First prove the normalized error bound for all `n ≥ N_big`!
  have hbig : ∀ n : ℕ, N_big ≤ n →
      |2 * (n : ℝ) * (countIrredFsqAddX K γ n : ℝ) / (Fintype.card K : ℝ) ^ n - 1| ≤
        C_big * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) := by
    intro n hn
    have hn_pref : N_pref ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_phys : N_phys ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn0 : N₀ ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨hn36, hlog40, hW1, hWup, hK1, _, hKup, hZ1, h4WKZ, _, _, _, _, h2ZnK, h2Wn, _, _, _⟩ :=
      hparams n hn0
    set W := innerW n
    set Z := innerZ n
    set Kstar := innerKstar K n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
    have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
    have hn13_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
    have hn23_pos : (0 : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
    -- Step A: `|2 n * count / q^n - 1| = |∑_{d=1}^n d * a_d|`
    rw [expected_folding_eq2 hγ (by omega : 1 ≤ n), sub_sub_cancel_left, abs_neg]
    -- Split `∑_{d=1}^n d * a_d` into:
    -- (1) truncation diff (`smooth_truncation_error`)
    -- (2) prefix sum (`prefix_error_bound_eq17`)
    -- (3) uniform term on `remSqf` (`uniform_term_bound`)
    -- (4) extension diff on `remSqf` (`remSqf_to_extendedPhysSum_diff` + `nonpos_extension_bound`)
    -- (5) extended physical sum (`extendedPhysSum_avg_bound`)
    have hB := smooth_truncation_error (K := K) hγ hn36 hlog40 hW1 h2Wn
    have hC := hpref n hn_pref γ hγ
    have hE1 := uniform_term_bound (K := K) (W := W) (Z := Z) (Kstar := Kstar) (n := n)
      hW1 hK1 (by omega) (by omega)
    have hE2 := nonpos_extension_bound (K := K) hγ (W := W) (Z := Z) (Kstar := Kstar) (n := n)
      (by omega) hW1 (by omega) (by omega) (by omega)
    have hE3 := remSqf_to_extendedPhysSum_diff (K := K) hγ (W := W) (Z := Z) (Kstar := Kstar) (n := n)
      hW1 h2Wn (by omega)
    have hF := hphys n hn_phys γ hγ
    -- Exact split of `∑_{d=1}^{2W} g W d * a_d` into `prefixSqf` and `remSqf` using eq. (16)!
    have hsplit_eq16 :
        ∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) * outerCoeff K γ n d =
          (∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) *
            ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
              ∑ L ∈ prefixSqf K Z Kstar n d,
                (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1))) +
          (∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) *
            ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
              ∑ L ∈ remSqf K Z Kstar n d,
                (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hd1, hd2W⟩ := Finset.mem_Icc.mp hd
      rw [outerCoeff_eq16 hγ (by omega) hd1 (le_trans hd2W h2Wn)]
      have hpart := Finset.sum_filter_add_sum_filter_not (sqfMonics K (n + d))
        (fun L => d + Kstar ≤ (smallPart Z L).natDegree)
        (fun L => (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1))
      have hnot_eq : (sqfMonics K (n + d)).filter (fun L => ¬ (d + Kstar ≤ (smallPart Z L).natDegree)) =
          remSqf K Z Kstar n d := by
        ext L; simp only [remSqf, Finset.mem_filter, not_le]
      have hpref_eq : (sqfMonics K (n + d)).filter (fun L => d + Kstar ≤ (smallPart Z L).natDegree) =
          prefixSqf K Z Kstar n d := rfl
      rw [hnot_eq, hpref_eq] at hpart
      change g (W : ℝ) (d : ℝ) * ((1 / (Fintype.card K : ℝ) ^ (n + d)) * _) = _
      rw [← hpart]; ring
    -- Triangle inequality combining all 5 pieces
    set S_all := ∑ d ∈ Finset.Icc 1 n, (d : ℝ) * outerCoeff K γ n d
    set S_tr := ∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) * outerCoeff K γ n d
    set S_pr := ∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) *
      ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
        ∑ L ∈ prefixSqf K Z Kstar n d,
          (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1))
    set S_rm := ∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) *
      ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
        ∑ L ∈ remSqf K Z Kstar n d,
          (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1))
    set S_un := ∑ d ∈ Finset.Icc 1 (2 * W), g (W : ℝ) (d : ℝ) *
      ((1 / (Fintype.card K : ℝ) ^ (n + d)) *
        ∑ L ∈ remSqf K Z Kstar n d, (CP20.mobius L : ℝ))
    set S_ph := finAvg (polyBox K γ n) (extendedPhysSum γ Z Kstar W n)
    have hident : S_all = (S_all - S_tr) + S_pr + (S_rm + S_un - S_ph) - S_un + S_ph := by
      have : S_tr = S_pr + S_rm := hsplit_eq16
      linarith
    have htri : |S_all| ≤ |S_all - S_tr| + |S_pr| + |S_rm + S_un - S_ph| + |S_un| + |S_ph| := by
      conv_lhs => rw [hident]
      have h1 := abs_add_le ((S_all - S_tr) + S_pr + (S_rm + S_un - S_ph) - S_un) S_ph
      have h2 := abs_sub ((S_all - S_tr) + S_pr + (S_rm + S_un - S_ph)) S_un
      have h3 := abs_add_le ((S_all - S_tr) + S_pr) (S_rm + S_un - S_ph)
      have h4 := abs_add_le (S_all - S_tr) S_pr
      linarith
    -- Now compare every piece against `(log n)^3 / n^(1/3)`!
    set E_tar : ℝ := (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)
    have hZ_low : (n : ℝ) / (10 ^ 7 : ℝ) ≤ (Z : ℝ) + 1 := by
      have hnat : n ≤ 10 ^ 7 * (Z + 1) := by unfold Z innerZ; omega
      have hreal : (n : ℝ) ≤ (10 ^ 7 : ℝ) * ((Z : ℝ) + 1) := by exact_mod_cast hnat
      rw [div_le_iff₀ (by positivity)]; linarith
    have hZ_inv : 1 / ((Z : ℝ) + 1) ≤ (10 ^ 7 : ℝ) / (n : ℝ) := by
      calc
        1 / ((Z : ℝ) + 1) ≤ 1 / ((n : ℝ) / (10 ^ 7 : ℝ)) :=
          one_div_le_one_div_of_le (by positivity) hZ_low
        _ = (10 ^ 7 : ℝ) / (n : ℝ) := one_div_div _ _
    have hW_div_n : (W : ℝ) / (n : ℝ) ≤ 50 * Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have hprod : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [div_le_div_iff₀ hn_pos hn13_pos]
      have : 50 * Real.log (n : ℝ) * (n : ℝ) =
          50 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
        calc
          50 * Real.log (n : ℝ) * (n : ℝ)
              = 50 * Real.log (n : ℝ) * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by rw [hprod]
          _ = _ := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hWup hn13_pos.le
    have h1_div_n : 1 / (n : ℝ) ≤ E_tar := by
      dsimp only [E_tar]
      have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        calc
          (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      have hlog3 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := one_le_pow₀ hlogn_ge1
      rw [div_le_div_iff₀ hn_pos hn13_pos]
      nlinarith
    have hlog_div_n13 : Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) ≤ E_tar := by
      dsimp only [E_tar]
      refine div_le_div_of_nonneg_right ?_ hn13_pos.le
      conv_lhs => rw [← pow_one (Real.log (n : ℝ))]
      exact pow_le_pow_right₀ hlogn_ge1 (by decide)
    -- Bound each of the 5 summands
    have hp1 : (4 + C_pref) / (n : ℝ) ≤ (4 + C_pref) * E_tar := by
      have : (4 + C_pref) / (n : ℝ) = (4 + C_pref) * (1 / (n : ℝ)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left h1_div_n (by positivity)
    have hp2 : 32 * Real.exp 4 * (W : ℝ) / ((Z : ℝ) + 1) ≤
        32 * Real.exp 4 * (10 ^ 7 : ℝ) * 50 * E_tar := by
      calc
        32 * Real.exp 4 * (W : ℝ) / ((Z : ℝ) + 1)
            = 32 * Real.exp 4 * (W : ℝ) * (1 / ((Z : ℝ) + 1)) := by ring
        _ ≤ 32 * Real.exp 4 * (W : ℝ) * ((10 ^ 7 : ℝ) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hZ_inv (by positivity)
        _ = 32 * Real.exp 4 * (10 ^ 7 : ℝ) * ((W : ℝ) / (n : ℝ)) := by ring
        _ ≤ 32 * Real.exp 4 * (10 ^ 7 : ℝ) * (50 * Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left hW_div_n (by positivity)
        _ = 32 * Real.exp 4 * (10 ^ 7 : ℝ) * 50 * (Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ ≤ 32 * Real.exp 4 * (10 ^ 7 : ℝ) * 50 * E_tar :=
              mul_le_mul_of_nonneg_left hlog_div_n13 (by positivity)
    have hp3 : 2 * (16 * Real.exp 4 * (Kstar : ℝ) ^ 3 / ((Z : ℝ) + 1)) ≤
        32 * Real.exp 4 * (10 ^ 7 : ℝ) * (101 : ℝ) ^ 3 * E_tar := by
      have hK3 : (Kstar : ℝ) ^ 3 ≤ (101 : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 3 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hKup 3
        rw [mul_pow] at h1; exact h1
      have hdiv_n : (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ≤ E_tar := by
        dsimp only [E_tar]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
        have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) := by
          calc
            (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
            _ = (n : ℝ) := Real.rpow_one _
        exact div_le_div_of_nonneg_left (by positivity) hn13_pos h1
      calc
        2 * (16 * Real.exp 4 * (Kstar : ℝ) ^ 3 / ((Z : ℝ) + 1))
            = 32 * Real.exp 4 * (Kstar : ℝ) ^ 3 * (1 / ((Z : ℝ) + 1)) := by ring
        _ ≤ 32 * Real.exp 4 * ((101 : ℝ) ^ 3 * (Real.log (n : ℝ)) ^ 3) * ((10 ^ 7 : ℝ) / (n : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hK3 (by positivity)) hZ_inv (by positivity) (by positivity)
        _ = 32 * Real.exp 4 * (10 ^ 7 : ℝ) * (101 : ℝ) ^ 3 * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)) := by ring
        _ ≤ 32 * Real.exp 4 * (10 ^ 7 : ℝ) * (101 : ℝ) ^ 3 * E_tar :=
              mul_le_mul_of_nonneg_left hdiv_n (by positivity)
    have hp4 : C_phys * (W : ℝ) * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ) ≤
        C_phys * 50 * 4 * E_tar := by
      have hlogW_le : 1 + Real.log (W : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        have hWn : (W : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show W ≤ n by omega)
        have h1 := Real.log_le_log (Nat.cast_pos.mpr hW1) hWn
        linarith
      have hlogW_sq : (1 + Real.log (W : ℝ)) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
        have hnn : 0 ≤ 1 + Real.log (W : ℝ) := by
          have := Real.log_nonneg (by exact_mod_cast hW1 : (1 : ℝ) ≤ (W : ℝ)); linarith
        have h1 := pow_le_pow_left₀ hnn hlogW_le 2
        have h2 : (2 * Real.log (n : ℝ)) ^ 2 = 4 * (Real.log (n : ℝ)) ^ 2 := by ring
        linarith
      calc
        C_phys * (W : ℝ) * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ)
            = C_phys * ((W : ℝ) / (n : ℝ)) * (1 + Real.log (W : ℝ)) ^ 2 := by ring
        _ ≤ C_phys * (50 * Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) * (4 * (Real.log (n : ℝ)) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hW_div_n hC_phys.le) hlogW_sq (sq_nonneg _) (by positivity)
        _ = C_phys * 50 * 4 * E_tar := by dsimp only [E_tar]; ring
    have hgoal_eq :
        (4 + C_pref) * E_tar + 32 * Real.exp 4 * (10 ^ 7 : ℝ) * 50 * E_tar +
        32 * Real.exp 4 * (10 ^ 7 : ℝ) * (101 : ℝ) ^ 3 * E_tar +
        C_phys * 50 * 4 * E_tar = C_big * E_tar := by
      dsimp only [C_big]; ring
    have hsum_4 : 4 / (n : ℝ) + C_pref / (n : ℝ) = (4 + C_pref) / (n : ℝ) := by ring
    linarith [htri, hB, hC, hE1, hE2, hE3, hF, hp1, hp2, hp3, hp4, hgoal_eq, hsum_4]
  -- Absorb finitely many small `n ∈ Ico 2 N_big` into a single constant `C > 0`!
  let rhsBase : ℕ → ℝ := fun n =>
    ((Fintype.card K : ℝ) ^ n / (2 * (n : ℝ))) *
      ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3))
  let C_small : ℝ := 1 + ∑ m ∈ Finset.Ico 2 N_big,
    |((countIrredFsqAddX K γ m : ℝ) - (Fintype.card K : ℝ) ^ m / (2 * (m : ℝ)))| / rhsBase m
  have hrhs_pos : ∀ m : ℕ, 2 ≤ m → 0 < rhsBase m := by
    intro m hm
    dsimp only [rhsBase]
    have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
    positivity
  have hC_small_pos : 0 < C_small := by
    dsimp only [C_small]
    have hnn : 0 ≤ ∑ m ∈ Finset.Ico 2 N_big,
        |((countIrredFsqAddX K γ m : ℝ) - (Fintype.card K : ℝ) ^ m / (2 * (m : ℝ)))| / rhsBase m :=
      Finset.sum_nonneg fun m hm => div_nonneg (abs_nonneg _) (hrhs_pos m (Finset.mem_Ico.mp hm).1).le
    linarith
  refine ⟨max C_big C_small, lt_of_lt_of_le hC_big_pos (le_max_left _ _), fun n hn2 => ?_⟩
  by_cases hge : N_big ≤ n
  · have hb := hbig n hge
    have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hscale_pos : 0 < (Fintype.card K : ℝ) ^ n / (2 * (n : ℝ)) := by positivity
    have hrew :
        (countIrredFsqAddX K γ n : ℝ) - (Fintype.card K : ℝ) ^ n / (2 * (n : ℝ)) =
        ((Fintype.card K : ℝ) ^ n / (2 * (n : ℝ))) *
          (2 * (n : ℝ) * (countIrredFsqAddX K γ n : ℝ) / (Fintype.card K : ℝ) ^ n - 1) := by
      field_simp [(pow_pos hq_pos n).ne', hn_pos.ne']
    rw [hrew, abs_mul, abs_of_pos hscale_pos]
    calc
      ((Fintype.card K : ℝ) ^ n / (2 * (n : ℝ))) *
          |2 * (n : ℝ) * (countIrredFsqAddX K γ n : ℝ) / (Fintype.card K : ℝ) ^ n - 1|
          ≤ ((Fintype.card K : ℝ) ^ n / (2 * (n : ℝ))) *
              (C_big * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3))) :=
            mul_le_mul_of_nonneg_left hb hscale_pos.le
      _ = C_big * rhsBase n := by dsimp only [rhsBase]; ring
      _ ≤ max C_big C_small * rhsBase n :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (hrhs_pos n hn2).le
      _ = max C_big C_small * ((Fintype.card K : ℝ) ^ n / (2 * (n : ℝ))) *
            ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) := by dsimp only [rhsBase]; ring
  · have hmem : n ∈ Finset.Ico 2 N_big := Finset.mem_Ico.mpr ⟨hn2, by omega⟩
    have hsingle :
        |((countIrredFsqAddX K γ n : ℝ) - (Fintype.card K : ℝ) ^ n / (2 * (n : ℝ)))| / rhsBase n ≤ C_small := by
      have hle := Finset.single_le_sum (f := fun m =>
        |((countIrredFsqAddX K γ m : ℝ) - (Fintype.card K : ℝ) ^ m / (2 * (m : ℝ)))| / rhsBase m)
        (fun m hm => div_nonneg (abs_nonneg _) (hrhs_pos m (Finset.mem_Ico.mp hm).1).le) hmem
      dsimp only [C_small]
      linarith
    have hmul := (div_le_iff₀ (hrhs_pos n hn2)).mp (hsingle.trans (le_max_right C_big C_small))
    have heq : max C_big C_small * rhsBase n =
        max C_big C_small * ((Fintype.card K : ℝ) ^ n / (2 * (n : ℝ))) *
          ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) := by dsimp only [rhsBase]; ring
    linarith

end StepF

end BHQ4

-- Axiom verification: only the standard 3 axioms (`propext`, `Classical.choice`, `Quot.sound`)
#print axioms BHQ4.expected_folding_eq2
#print axioms BHQ4.outerCoeff_eq_sum_indicatorI
#print axioms BHQ4.outerCoeff_eq16
#print axioms BHQ4.smooth_truncation_error
#print axioms BHQ4.separated_bilinear_bound
#print axioms BHQ4.prefix_sum_single_d_bound
#print axioms BHQ4.prefix_error_bound_eq17
#print axioms BHQ4.measureM_two_color_exact
#print axioms BHQ4.two_color_moment_eq19
#print axioms BHQ4.two_color_sieve_fixed_atom
#print axioms BHQ4.two_color_sieve_bound_eq20
#print axioms BHQ4.remSqf_uniform_single_d_eq
#print axioms BHQ4.uniform_term_bound
#print axioms BHQ4.nonpos_extension_bound
#print axioms BHQ4.remSqf_to_extendedPhysSum_diff
#print axioms BHQ4.extendedPhysSum_pointwise_charge
#print axioms BHQ4.extendedPhysSum_avg_bound
#print axioms BHQ4.q4_main_asymptotic_of_correlation
