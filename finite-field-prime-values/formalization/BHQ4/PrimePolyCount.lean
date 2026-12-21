import BHQ4.TwoColorSieve
import CP20.PrimeMass
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.Divisors

/-!
# CP20-Q4 §§7–8：有限域素多项式计数、无平方因子倍数渐近与 `Z`-粗糙筛上界

本模块 形式化 `CP20-Q4.tex` 第 7–8 节所需的三个核心基础解析计数定理：

1. **有限域素多项式计数定理（`sum_divisors_mul_prime_count`、`prime_poly_count_exact`、`prime_poly_count_bounds`）**：
   - 基于 `CP20.Divisor.total_mass`（`∑_{Y ∈ monics K h} Λ(Y) = q^h`）及素幂分解双射，
     严格证明精确恒等式 `∑ d ∈ h.divisors, d * primePolyCount K d = q ^ h`；
   - 导出无复分析双边界 `q^h - 2 * q^(h/2) ≤ h * π_q(h) ≤ q^h`（对所有 `h ≥ 1`、`q = |K| ≥ 2` 零误差成立）；
   - 导出 `CP20-Q4 §7` 与 `§8` 所需的 Mertens 型和界、Euler 乘积上界与期望次数上界。

2. **无平方因子首一多项式计数与倍数计数渐近（`card_sqfMonics`、`card_sqfMultiples_approx`）**：
   - 利用每个首一多项式的唯一分解 `M = S * E^2`（`S` 首一无平方、`E` 首一），
     无围道积分精确证明 `card_sqfMonics`（`m = 0: 1`；`m = 1: q`；`m ≥ 2: q^m - q^(m-1)`）；
   - 建立精确递推 `N_{R*P}(m) + N_{R*P}(m - deg P) = N_R(m - deg P)`（`deg P ≤ m`），
     纯初等双归纳证明 `CP20-Q4 §7` 式 (19) 的主项与指数误差界：
     `|(card (sqfMultiples K R m) : ℝ) / q^m - (1 - 1/q) * ∏_{P ∈ primes R} 1 / (q^(deg P) + 1)| ≤ 3^(deg R) * q^(-m/2)`。

3. **`Z`-粗糙无平方因子多项式计数上界（`rough_sqfMonics_proportion_le`、`rough_mobius_mean_bound`）**：
   - 在均匀首一多项式空间 `monics K m`（`2 * Z ≤ m`）上证明小素因子（`deg P ≤ ⌊Z/4⌋`）的精确正交性（零转移误差），
     结合 `BHQ4.orthogonal_square_upper_sieve`、`BHQ4.sieveB0_markov_truncation_half` 与 Euler 乘积界，
     证明 `Z`-粗糙首一（及无平方）多项式比例与 `§8` 中的 `b_e` 均受显式界 `O(1 / (Z + 1))` 控制。
-/

noncomputable section
open scoped Classical
open Polynomial Finset UniqueFactorizationMonoid
open CP20.Divisor

namespace BHQ4

/-! ## 第一部分：有限域素多项式计数定理与 Mertens 型推论 -/

section PrimePolyCount

variable {K : Type} [Field K] [Fintype K]

/-- 首一 `h` 次不可约多项式集合。 -/
def irreducibles (K : Type) [Field K] [Fintype K] (h : ℕ) : Finset K[X] :=
  (monics K h).filter Irreducible

/-- 首一 `h` 次不可约多项式个数 `π_q(h)`。 -/
def primePolyCount (K : Type) [Field K] [Fintype K] (h : ℕ) : ℕ :=
  (irreducibles K h).card

theorem mem_irreducibles {P : K[X]} {h : ℕ} :
    P ∈ irreducibles K h ↔ P.Monic ∧ P.natDegree = h ∧ Irreducible P := by
  simp only [irreducibles, Finset.mem_filter, mem_monics, and_assoc]

theorem irreducibles_zero (K : Type) [Field K] [Fintype K] :
    irreducibles K 0 = ∅ := by
  ext P
  simp only [mem_irreducibles, Finset.notMem_empty, iff_false, not_and]
  intro hmon hdeg hirr
  exact hirr.not_isUnit (by rw [hmon.natDegree_eq_zero.mp hdeg]; exact isUnit_one)

theorem primePolyCount_zero (K : Type) [Field K] [Fintype K] :
    primePolyCount K 0 = 0 := by
  simp [primePolyCount, irreducibles_zero]

omit [Fintype K] in
/-- 不可约首一多项式的次数必严格为正。 -/
lemma natDegree_pos_of_monic_irreducible {P : K[X]} (hmon : P.Monic) (hirr : Irreducible P) :
    0 < P.natDegree := by
  by_contra h
  have h0 : P.natDegree = 0 := by omega
  exact hirr.not_isUnit (by rw [hmon.natDegree_eq_zero.mp h0]; exact isUnit_one)

/-- 素幂集合：`d` 次首一不可约多项式的 `h / d` 次幂像集。 -/
private def primePowerFiber (K : Type) [Field K] [Fintype K] (h d : ℕ) : Finset K[X] :=
  (irreducibles K d).image (fun P => P ^ (h / d))

omit [Fintype K] in
/-- 若两个首一不可约多项式的正整数次幂相等，则它们的底数必相等。 -/
private lemma eq_of_irreducible_pow_eq {P Q : K[X]} {a b : ℕ}
    (hPm : P.Monic) (hPi : Irreducible P) (ha : a ≠ 0)
    (hQm : Q.Monic) (hQi : Irreducible Q) (hb : b ≠ 0)
    (heq : P ^ a = Q ^ b) : P = Q := by
  have h1 : primes (P ^ a) = {P} :=
    (singleton_primes_iff (hPm.pow a)).mpr ⟨hPi, hPm, a, ha, rfl⟩
  have h2 : primes (Q ^ b) = {Q} :=
    (singleton_primes_iff (hQm.pow b)).mpr ⟨hQi, hQm, b, hb, rfl⟩
  rw [heq] at h1
  exact Finset.singleton_injective (h1.symm.trans h2)

/-- **精确素多项式计数恒等式（`sum_divisors_mul_prime_count`）**：
对任意有限域 `K` 与正整数 `h ≥ 1`，
`∑ d ∈ h.divisors, d * primePolyCount K d = Fintype.card K ^ h`。 -/
theorem sum_divisors_mul_prime_count (K : Type) [Field K] [Fintype K] {h : ℕ} (hh : 1 ≤ h) :
    ∑ d ∈ h.divisors, d * primePolyCount K d = Fintype.card K ^ h := by
  have hh_pos : 0 < h := hh
  have hh_ne : h ≠ 0 := by omega
  let S : Finset K[X] := (monics K h).filter (fun Y => mangoldt Y ≠ 0)
  have htot : ∑ Y ∈ S, mangoldt Y = Fintype.card K ^ h := by
    rw [← total_mass K hh_pos]
    unfold S
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun Y _ => ?_
    by_cases h0 : mangoldt Y = 0 <;> simp [h0]
  have hdisj : (↑h.divisors : Set ℕ).PairwiseDisjoint (primePowerFiber K h) := by
    intro d₁ hd₁ d₂ hd₂ hne
    rw [Finset.mem_coe, Nat.mem_divisors] at hd₁ hd₂
    have hk₁ : h / d₁ ≠ 0 := Nat.div_ne_zero_iff.mpr
      ⟨ne_zero_of_dvd_ne_zero hh_ne hd₁.1, Nat.le_of_dvd hh_pos hd₁.1⟩
    have hk₂ : h / d₂ ≠ 0 := Nat.div_ne_zero_iff.mpr
      ⟨ne_zero_of_dvd_ne_zero hh_ne hd₂.1, Nat.le_of_dvd hh_pos hd₂.1⟩
    refine Finset.disjoint_left.mpr fun Y hY₁ hY₂ => ?_
    rcases Finset.mem_image.mp hY₁ with ⟨P₁, hP₁, rfl⟩
    rcases Finset.mem_image.mp hY₂ with ⟨P₂, hP₂, hEq⟩
    obtain ⟨hP₁m, hP₁d, hP₁i⟩ := mem_irreducibles.mp hP₁
    obtain ⟨hP₂m, hP₂d, hP₂i⟩ := mem_irreducibles.mp hP₂
    have hPQ : P₁ = P₂ :=
      eq_of_irreducible_pow_eq hP₁m hP₁i hk₁ hP₂m hP₂i hk₂ hEq.symm
    exact hne (by rw [← hP₁d, ← hP₂d, hPQ])
  have hbiUnion : h.divisors.biUnion (primePowerFiber K h) = S := by
    ext Y
    simp only [Finset.mem_biUnion, primePowerFiber, Finset.mem_image, S, Finset.mem_filter,
      mem_monics, Nat.mem_divisors]
    constructor
    · rintro ⟨d, ⟨hdvd, _⟩, P, hP, rfl⟩
      obtain ⟨hPm, hPd, hPi⟩ := mem_irreducibles.mp hP
      have hd_pos : 0 < d := by rw [← hPd]; exact natDegree_pos_of_monic_irreducible hPm hPi
      have hk_ne : h / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd_pos.ne', Nat.le_of_dvd hh_pos hdvd⟩
      refine ⟨⟨hPm.pow _, ?_⟩, ?_⟩
      · rw [natDegree_pow, hPd, Nat.div_mul_cancel hdvd]
      · rw [mangoldt_power hPm hPi hk_ne, hPd]
        exact hd_pos.ne'
    · rintro ⟨⟨hYm, hYd⟩, hmang⟩
      have hex : ∃ (P : K[X]) (k : ℕ), Irreducible P ∧ P.Monic ∧ k ≠ 0 ∧ Y = P ^ k := by
        by_contra hno
        exact hmang (mangoldt_other hYm hno)
      rcases hex with ⟨P, k, hPi, hPm, hk, rfl⟩
      have hdeg_eq : k * P.natDegree = h := by rw [← natDegree_pow, hYd]
      have hdvd : P.natDegree ∣ h := ⟨k, by linarith⟩
      have hd_pos : 0 < P.natDegree := natDegree_pos_of_monic_irreducible hPm hPi
      have hk_eq : h / P.natDegree = k := by
        rw [← hdeg_eq, Nat.mul_div_cancel _ hd_pos]
      refine ⟨P.natDegree, ⟨hdvd, hh_ne⟩, P, mem_irreducibles.mpr ⟨hPm, rfl, hPi⟩, ?_⟩
      rw [hk_eq]
  rw [← htot, ← hbiUnion, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdvd : d ∣ h := (Nat.mem_divisors.mp hd).1
  have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero hh_ne hdvd
  have hk_ne : h / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨hd_ne, Nat.le_of_dvd hh_pos hdvd⟩
  unfold primePowerFiber
  have hinj : Set.InjOn (fun P : K[X] => P ^ (h / d)) (irreducibles K d) := by
    intro P₁ hP₁ P₂ hP₂ hEq
    obtain ⟨hP₁m, _, hP₁i⟩ := mem_irreducibles.mp hP₁
    obtain ⟨hP₂m, _, hP₂i⟩ := mem_irreducibles.mp hP₂
    exact eq_of_irreducible_pow_eq hP₁m hP₁i hk_ne hP₂m hP₂i hk_ne hEq
  rw [Finset.sum_image hinj]
  have hconst : ∀ P ∈ irreducibles K d, mangoldt (P ^ (h / d)) = d := by
    intro P hP
    obtain ⟨hPm, hPd, hPi⟩ := mem_irreducibles.mp hP
    rw [mangoldt_power hPm hPi hk_ne, hPd]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, primePolyCount, mul_comm]

/-- 精确素多项式计数定理别名。 -/
theorem prime_poly_count_exact (K : Type) [Field K] [Fintype K] {h : ℕ} (hh : 1 ≤ h) :
    ∑ d ∈ h.divisors, d * primePolyCount K d = Fintype.card K ^ h :=
  sum_divisors_mul_prime_count K hh

/-- 几何级数上界：对 `q ≥ 2` 与任意 `m : ℕ`，`∑ d ∈ Finset.range (m + 1), q ^ d ≤ 2 * q ^ m`。 -/
lemma sum_pow_range_le_two_mul {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    ∑ d ∈ Finset.range (m + 1), q ^ d ≤ 2 * q ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep : 2 * q ^ k ≤ q ^ (k + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hq
    omega

/-- 单项上界：`h * π_q(h) ≤ q ^ h`（对所有 `h : ℕ` 成立）。 -/
theorem mul_primePolyCount_le (K : Type) [Field K] [Fintype K] (h : ℕ) :
    h * primePolyCount K h ≤ Fintype.card K ^ h := by
  cases h with
  | zero => simp
  | succ k =>
    have hmem : k + 1 ∈ (k + 1).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.succ_ne_zero k⟩
    calc
      (k + 1) * primePolyCount K (k + 1)
          ≤ ∑ d ∈ (k + 1).divisors, d * primePolyCount K d :=
            Finset.single_le_sum (f := fun d => d * primePolyCount K d)
              (fun _ _ => Nat.zero_le _) hmem
      _ = Fintype.card K ^ (k + 1) := sum_divisors_mul_prime_count K (Nat.succ_pos k)

/-- 真因子贡献上界：`∑_{d ∣ h, d < h} d * π_q(d) ≤ 2 * q ^ (h / 2)`。 -/
lemma sum_properDivisors_mul_prime_count_le (K : Type) [Field K] [Fintype K] {h : ℕ} (hh : 1 ≤ h) :
    ∑ d ∈ h.divisors.erase h, d * primePolyCount K d ≤ 2 * Fintype.card K ^ (h / 2) := by
  have hsub : h.divisors.erase h ⊆ Finset.range (h / 2 + 1) := by
    intro d hd
    rw [Finset.mem_erase, Nat.mem_divisors] at hd
    rcases hd with ⟨hne, ⟨k, hk⟩, _⟩
    have hk2 : 2 ≤ k := by
      rcases k with _ | _ | k'
      · simp at hk; omega
      · simp at hk; exact absurd hk.symm hne
      · omega
    have h2d : 2 * d ≤ h := by
      calc
        2 * d = d * 2 := mul_comm 2 d
        _ ≤ d * k := Nat.mul_le_mul_left d hk2
        _ = h := hk.symm
    rw [Finset.mem_range]
    omega
  calc
    ∑ d ∈ h.divisors.erase h, d * primePolyCount K d
        ≤ ∑ d ∈ h.divisors.erase h, Fintype.card K ^ d :=
          Finset.sum_le_sum fun d _ => mul_primePolyCount_le K d
    _ ≤ ∑ d ∈ Finset.range (h / 2 + 1), Fintype.card K ^ d :=
          Finset.sum_le_sum_of_subset hsub
    _ ≤ 2 * Fintype.card K ^ (h / 2) :=
          sum_pow_range_le_two_mul Fintype.one_lt_card (h / 2)

/-- **素多项式计数精确双边界（`prime_poly_count_bounds`）**：
对任意有限域 `K`（`q = |K| ≥ 2`）与 `h ≥ 1`，
`q ^ h - 2 * q ^ (h / 2) ≤ h * π_q(h) ∧ h * π_q(h) ≤ q ^ h`。 -/
theorem prime_poly_count_bounds (K : Type) [Field K] [Fintype K] {h : ℕ} (hh : 1 ≤ h) :
    Fintype.card K ^ h - 2 * Fintype.card K ^ (h / 2) ≤ h * primePolyCount K h ∧
      h * primePolyCount K h ≤ Fintype.card K ^ h := by
  have hup := mul_primePolyCount_le K h
  have hmem : h ∈ h.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsplit : ∑ d ∈ h.divisors.erase h, d * primePolyCount K d + h * primePolyCount K h =
      Fintype.card K ^ h := by
    rw [Finset.sum_erase_add _ _ hmem, sum_divisors_mul_prime_count K hh]
  have hprop := sum_properDivisors_mul_prime_count_le K hh
  exact ⟨by omega, hup⟩

/-- 实数版素多项式计数双边界（无自然数截断减法）。 -/
theorem prime_poly_count_bounds_real (K : Type) [Field K] [Fintype K] {h : ℕ} (hh : 1 ≤ h) :
    (Fintype.card K : ℝ) ^ h - 2 * (Fintype.card K : ℝ) ^ (h / 2) ≤
        (h : ℝ) * (primePolyCount K h : ℝ) ∧
      (h : ℝ) * (primePolyCount K h : ℝ) ≤ (Fintype.card K : ℝ) ^ h := by
  have hmem : h ∈ h.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsplit : ∑ d ∈ h.divisors.erase h, d * primePolyCount K d + h * primePolyCount K h =
      Fintype.card K ^ h := by
    rw [Finset.sum_erase_add _ _ hmem, sum_divisors_mul_prime_count K hh]
  have hprop := sum_properDivisors_mul_prime_count_le K hh
  have hle_nat : Fintype.card K ^ h ≤ h * primePolyCount K h + 2 * Fintype.card K ^ (h / 2) := by
    omega
  have hle_real : ((Fintype.card K ^ h : ℕ) : ℝ) ≤
      ((h * primePolyCount K h + 2 * Fintype.card K ^ (h / 2) : ℕ) : ℝ) := by
    exact_mod_cast hle_nat
  have hup_real : ((h * primePolyCount K h : ℕ) : ℝ) ≤ ((Fintype.card K ^ h : ℕ) : ℝ) := by
    exact_mod_cast mul_primePolyCount_le K h
  push_cast at hle_real hup_real
  exact ⟨by linarith, hup_real⟩

/-! ### Mertens 型求和、对数比较与期望次数推论（`CP20-Q4 §§7–8`） -/

/-- 调和数 `H_N = ∑_{h=1}^N 1 / h`。 -/
def harmonicSum (N : ℕ) : ℝ :=
  ∑ h ∈ Finset.Icc 1 N, (1 : ℝ) / (h : ℝ)

lemma harmonicSum_zero : harmonicSum 0 = 0 := by
  simp [harmonicSum]

lemma harmonicSum_succ (N : ℕ) :
    harmonicSum (N + 1) = harmonicSum N + 1 / ((N + 1 : ℕ) : ℝ) := by
  unfold harmonicSum
  have hsplit : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp), add_comm]

/-- 调和数上界辅助引理：对 `n ≥ 1`，`H_n ≤ 1 + log n`。 -/
private lemma harmonicSum_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    harmonicSum n ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp [harmonicSum]
  | succ j hj ihj =>
    rw [harmonicSum_succ]
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hinv : (0 : ℝ) < (j : ℝ) / ((j : ℝ) + 1) := div_pos hj_pos hj1_pos
    have hlog := Real.log_le_sub_one_of_pos hinv
    rw [Real.log_div hj_pos.ne' hj1_pos.ne'] at hlog
    have hsub : (j : ℝ) / ((j : ℝ) + 1) - 1 = -(1 / ((j : ℝ) + 1)) := by
      field_simp [hj1_pos.ne']
      ring
    push_cast
    linarith

/-- 调和数与对数的精确双边比较：`log(N + 1) ≤ H_N ≤ 1 + log(N + 1)`。 -/
theorem harmonicSum_log_bounds (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ harmonicSum N ∧
      harmonicSum N ≤ 1 + Real.log ((N : ℝ) + 1) := by
  have hlow : ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ harmonicSum n := by
    intro n
    induction n with
    | zero => simp [harmonicSum_zero]
    | succ k ih =>
      rw [harmonicSum_succ]
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hlog_step : Real.log ((k : ℝ) + 2) - Real.log ((k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
        rw [← Real.log_div hk2_pos.ne' hk1_pos.ne']
        have hdiv_pos : (0 : ℝ) < ((k : ℝ) + 2) / ((k : ℝ) + 1) := div_pos hk2_pos hk1_pos
        calc
          Real.log (((k : ℝ) + 2) / ((k : ℝ) + 1))
              ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 := Real.log_le_sub_one_of_pos hdiv_pos
          _ = 1 / ((k : ℝ) + 1) := by field_simp [hk1_pos.ne']; ring
      have heq : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
      have heq2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [heq, heq2]
      linarith
  have hhigh : harmonicSum N ≤ 1 + Real.log ((N : ℝ) + 1) := by
    cases N with
    | zero => simp [harmonicSum_zero]
    | succ k =>
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hmono : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) + 1) :=
        Real.log_le_log hk_pos (by linarith)
      linarith [harmonicSum_le_one_add_log (Nat.succ_pos k)]
  exact ⟨hlow N, hhigh⟩

/-- 几何尾和辅助引理：`∑_{h=1}^{2m} (1 / 2)^((h + 1) / 2) = 2 * (1 - (1 / 2)^m)`。 -/
private lemma sum_half_pow_even (m : ℕ) :
    ∑ h ∈ Finset.Icc 1 (2 * m), ((1 : ℝ) / 2) ^ ((h + 1) / 2) =
      2 * (1 - ((1 : ℝ) / 2) ^ m) := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (2 * (k + 1)) =
        insert (2 * k + 2) (insert (2 * k + 1) (Finset.Icc 1 (2 * k))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : 2 * k + 1 ∉ Finset.Icc 1 (2 * k) := by simp
    have hnot2 : 2 * k + 2 ∉ insert (2 * k + 1) (Finset.Icc 1 (2 * k)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot2, Finset.sum_insert hnot1, ih]
    have hdiv1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hdiv2 : (2 * k + 2 + 1) / 2 = k + 1 := by omega
    rw [hdiv1, hdiv2, pow_succ]
    ring

/-- 几何尾和上界：对任意 `H : ℕ`，`∑_{h=1}^H (1 / 2)^((h + 1) / 2) ≤ 2`。 -/
lemma sum_half_pow_le_two (H : ℕ) :
    ∑ h ∈ Finset.Icc 1 H, ((1 : ℝ) / 2) ^ ((h + 1) / 2) ≤ 2 := by
  have hsub : Finset.Icc 1 H ⊆ Finset.Icc 1 (2 * H) := by
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    omega
  calc
    ∑ h ∈ Finset.Icc 1 H, ((1 : ℝ) / 2) ^ ((h + 1) / 2)
        ≤ ∑ h ∈ Finset.Icc 1 (2 * H), ((1 : ℝ) / 2) ^ ((h + 1) / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 2 * (1 - ((1 : ℝ) / 2) ^ H) := sum_half_pow_even H
    _ ≤ 2 := by
          have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ H := by positivity
          linarith

/-- 单项比值界：对 `q ≥ 2`、`h ≥ 1`，`q^(h/2) / q^h ≤ (1/2)^((h+1)/2)`。 -/
private lemma pow_half_div_pow_le {q h : ℕ} (hq : 2 ≤ q) :
    (q : ℝ) ^ (h / 2) / (q : ℝ) ^ h ≤ ((1 : ℝ) / 2) ^ ((h + 1) / 2) := by
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have hexp : h = h / 2 + (h + 1) / 2 := by omega
  have hpow : (q : ℝ) ^ h = (q : ℝ) ^ (h / 2) * (q : ℝ) ^ ((h + 1) / 2) := by
    conv_lhs => rw [hexp, pow_add]
  rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero _ hq_pos.ne')]
  rw [one_div, one_div, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hq2 _)

/-- **Mertens 型双色和界（`CP20-Q4 §7`）**：
`2 * H_H - 12 ≤ ∑_{h=1}^H 2 * π_q(h) / (q^h + 1) ≤ 2 * H_H`，
从而 `|∑_{h=1}^H 2 * π_q(h) / (q^h + 1) - 2 * H_H| ≤ 12`（与 `q, H` 无关的显式常数）。 -/
theorem mertens_two_color_sum (K : Type) [Field K] [Fintype K] (H : ℕ) :
    2 * harmonicSum H - 12 ≤
        ∑ h ∈ Finset.Icc 1 H, (primePolyCount K h : ℝ) * twoColorProb (Fintype.card K) h ∧
      ∑ h ∈ Finset.Icc 1 H, (primePolyCount K h : ℝ) * twoColorProb (Fintype.card K) h ≤
        2 * harmonicSum H := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hup_term : ∀ h ∈ Finset.Icc 1 H,
      (primePolyCount K h : ℝ) * twoColorProb q h ≤ 2 * (1 / (h : ℝ)) := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hqh_pos : (0 : ℝ) < (q : ℝ) ^ h := pow_pos hq_pos h
    have hden_pos : (0 : ℝ) < (q : ℝ) ^ h + 1 := by linarith
    have hbd := (prime_poly_count_bounds_real K hh1).2
    unfold twoColorProb
    rw [mul_div_assoc', mul_one_div, div_le_div_iff₀ hden_pos hh_pos]
    nlinarith
  have hup : ∑ h ∈ Finset.Icc 1 H, (primePolyCount K h : ℝ) * twoColorProb q h ≤
      2 * harmonicSum H := by
    rw [harmonicSum, Finset.mul_sum]
    exact Finset.sum_le_sum hup_term
  have hdiff_term : ∀ h ∈ Finset.Icc 1 H,
      2 * (1 / (h : ℝ)) - (primePolyCount K h : ℝ) * twoColorProb q h ≤
        6 * ((1 : ℝ) / 2) ^ ((h + 1) / 2) := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    have hqh_pos : (0 : ℝ) < (q : ℝ) ^ h := pow_pos hq_pos h
    have hden_pos : (0 : ℝ) < (q : ℝ) ^ h + 1 := by linarith
    have hbd := (prime_poly_count_bounds_real K hh1).1
    have hqh2_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ (h / 2) := one_le_pow₀ (by exact_mod_cast (show 1 ≤ q by omega))
    unfold twoColorProb
    have hrewrite : 2 * (1 / (h : ℝ)) - (primePolyCount K h : ℝ) * (2 / ((q : ℝ) ^ h + 1)) =
        2 * ((q : ℝ) ^ h + 1 - (h : ℝ) * (primePolyCount K h : ℝ)) / ((h : ℝ) * ((q : ℝ) ^ h + 1)) := by
      field_simp [hh_pos.ne', hden_pos.ne']
    rw [hrewrite]
    have hnum_le : 2 * ((q : ℝ) ^ h + 1 - (h : ℝ) * (primePolyCount K h : ℝ)) ≤
        6 * (q : ℝ) ^ (h / 2) := by linarith
    have hden_ge : (q : ℝ) ^ h ≤ (h : ℝ) * ((q : ℝ) ^ h + 1) := by nlinarith
    calc
      2 * ((q : ℝ) ^ h + 1 - (h : ℝ) * (primePolyCount K h : ℝ)) / ((h : ℝ) * ((q : ℝ) ^ h + 1))
          ≤ 6 * (q : ℝ) ^ (h / 2) / ((h : ℝ) * ((q : ℝ) ^ h + 1)) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ 6 * (q : ℝ) ^ (h / 2) / (q : ℝ) ^ h :=
            div_le_div_of_nonneg_left (by positivity) hqh_pos hden_ge
      _ = 6 * ((q : ℝ) ^ (h / 2) / (q : ℝ) ^ h) := by ring
      _ ≤ 6 * ((1 : ℝ) / 2) ^ ((h + 1) / 2) :=
            mul_le_mul_of_nonneg_left (pow_half_div_pow_le hq) (by norm_num)
  have hdiff : 2 * harmonicSum H -
      ∑ h ∈ Finset.Icc 1 H, (primePolyCount K h : ℝ) * twoColorProb q h ≤ 12 := by
    calc
      2 * harmonicSum H - ∑ h ∈ Finset.Icc 1 H, (primePolyCount K h : ℝ) * twoColorProb q h
          = ∑ h ∈ Finset.Icc 1 H, (2 * (1 / (h : ℝ)) - (primePolyCount K h : ℝ) * twoColorProb q h) := by
            rw [harmonicSum, Finset.mul_sum, Finset.sum_sub_distrib]
      _ ≤ ∑ h ∈ Finset.Icc 1 H, 6 * ((1 : ℝ) / 2) ^ ((h + 1) / 2) :=
            Finset.sum_le_sum hdiff_term
      _ = 6 * ∑ h ∈ Finset.Icc 1 H, ((1 : ℝ) / 2) ^ ((h + 1) / 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 6 * 2 := mul_le_mul_of_nonneg_left (sum_half_pow_le_two H) (by norm_num)
      _ = 12 := by norm_num
  exact ⟨by linarith, hup⟩

/-- Mertens 型双色和的对数形式推论：
`|∑_{h=1}^H 2 * π_q(h) / (q^h + 1) - 2 * log(H + 1)| ≤ 12`。 -/
theorem mertens_two_color_log_bound (K : Type) [Field K] [Fintype K] (H : ℕ) :
    |∑ h ∈ Finset.Icc 1 H, (primePolyCount K h : ℝ) * twoColorProb (Fintype.card K) h -
        2 * Real.log ((H : ℝ) + 1)| ≤ 12 := by
  have hm := mertens_two_color_sum K H
  have hl := harmonicSum_log_bounds H
  rw [abs_le]
  constructor <;> linarith

/-- **Mertens 型单色和界（`CP20-Q4 §8`）**：
`H_H - 4 ≤ ∑_{h=1}^H π_q(h) / q^h ≤ H_H`。 -/
theorem mertens_single_color_sum (K : Type) [Field K] [Fintype K] (H : ℕ) :
    harmonicSum H - 4 ≤
        ∑ h ∈ Finset.Icc 1 H, (primePolyCount K h : ℝ) / (Fintype.card K : ℝ) ^ h ∧
      ∑ h ∈ Finset.Icc 1 H, (primePolyCount K h : ℝ) / (Fintype.card K : ℝ) ^ h ≤
        harmonicSum H := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hup : ∑ h ∈ Finset.Icc 1 H, (primePolyCount K h : ℝ) / (q : ℝ) ^ h ≤ harmonicSum H := by
    unfold harmonicSum
    refine Finset.sum_le_sum fun h hh => ?_
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hqh_pos : (0 : ℝ) < (q : ℝ) ^ h := pow_pos hq_pos h
    have hbd := (prime_poly_count_bounds_real K hh1).2
    rw [div_le_div_iff₀ hqh_pos hh_pos]
    linarith
  have hdiff_term : ∀ h ∈ Finset.Icc 1 H,
      1 / (h : ℝ) - (primePolyCount K h : ℝ) / (q : ℝ) ^ h ≤
        2 * ((1 : ℝ) / 2) ^ ((h + 1) / 2) := by
    intro h hh
    have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh1
    have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    have hqh_pos : (0 : ℝ) < (q : ℝ) ^ h := pow_pos hq_pos h
    have hbd := (prime_poly_count_bounds_real K hh1).1
    have hrew : 1 / (h : ℝ) - (primePolyCount K h : ℝ) / (q : ℝ) ^ h =
        ((q : ℝ) ^ h - (h : ℝ) * (primePolyCount K h : ℝ)) / ((h : ℝ) * (q : ℝ) ^ h) := by
      field_simp [hh_pos.ne', hqh_pos.ne']
    rw [hrew]
    have hnum : (q : ℝ) ^ h - (h : ℝ) * (primePolyCount K h : ℝ) ≤ 2 * (q : ℝ) ^ (h / 2) := by
      linarith
    have hden : (q : ℝ) ^ h ≤ (h : ℝ) * (q : ℝ) ^ h := by nlinarith
    calc
      ((q : ℝ) ^ h - (h : ℝ) * (primePolyCount K h : ℝ)) / ((h : ℝ) * (q : ℝ) ^ h)
          ≤ 2 * (q : ℝ) ^ (h / 2) / ((h : ℝ) * (q : ℝ) ^ h) :=
            div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 2 * (q : ℝ) ^ (h / 2) / (q : ℝ) ^ h :=
            div_le_div_of_nonneg_left (by positivity) hqh_pos hden
      _ = 2 * ((q : ℝ) ^ (h / 2) / (q : ℝ) ^ h) := by ring
      _ ≤ 2 * ((1 : ℝ) / 2) ^ ((h + 1) / 2) :=
            mul_le_mul_of_nonneg_left (pow_half_div_pow_le hq) (by norm_num)
  have hdiff : harmonicSum H -
      ∑ h ∈ Finset.Icc 1 H, (primePolyCount K h : ℝ) / (q : ℝ) ^ h ≤ 4 := by
    calc
      harmonicSum H - ∑ h ∈ Finset.Icc 1 H, (primePolyCount K h : ℝ) / (q : ℝ) ^ h
          = ∑ h ∈ Finset.Icc 1 H, (1 / (h : ℝ) - (primePolyCount K h : ℝ) / (q : ℝ) ^ h) := by
            rw [harmonicSum, Finset.sum_sub_distrib]
      _ ≤ ∑ h ∈ Finset.Icc 1 H, 2 * ((1 : ℝ) / 2) ^ ((h + 1) / 2) :=
            Finset.sum_le_sum hdiff_term
      _ = 2 * ∑ h ∈ Finset.Icc 1 H, ((1 : ℝ) / 2) ^ ((h + 1) / 2) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * 2 := mul_le_mul_of_nonneg_left (sum_half_pow_le_two H) (by norm_num)
      _ = 4 := by norm_num
  exact ⟨by linarith, hup⟩

/-- **双色期望次数上界（`CP20-Q4 §7`）**：
`∑_{h=1}^H h * π_q(h) * (2 / (q^h + 1)) ≤ 2 * H`。 -/
theorem expected_degree_two_color_le (K : Type) [Field K] [Fintype K] (H : ℕ) :
    ∑ h ∈ Finset.Icc 1 H,
        (h : ℝ) * (primePolyCount K h : ℝ) * twoColorProb (Fintype.card K) h ≤
      2 * (H : ℝ) := by
  set q := Fintype.card K
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q from Fintype.card_pos)
  calc
    ∑ h ∈ Finset.Icc 1 H, (h : ℝ) * (primePolyCount K h : ℝ) * twoColorProb q h
        ≤ ∑ _h ∈ Finset.Icc 1 H, (2 : ℝ) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
          have hqh_pos : (0 : ℝ) < (q : ℝ) ^ h := pow_pos hq_pos h
          have hden_pos : (0 : ℝ) < (q : ℝ) ^ h + 1 := by linarith
          have hbd := (prime_poly_count_bounds_real K hh1).2
          unfold twoColorProb
          rw [mul_div_assoc', div_le_iff₀ hden_pos]
          linarith
    _ = 2 * (H : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : H + 1 - 1 = H := by omega
          rw [hcard, mul_comm]

/-- **单色期望次数上界（`CP20-Q4 §8`）**：
`∑_{h=1}^H h * π_q(h) * (1 / q^h) ≤ H`。 -/
theorem expected_degree_single_color_le (K : Type) [Field K] [Fintype K] (H : ℕ) :
    ∑ h ∈ Finset.Icc 1 H,
        (h : ℝ) * (primePolyCount K h : ℝ) * (1 / (Fintype.card K : ℝ) ^ h) ≤
      (H : ℝ) := by
  set q := Fintype.card K
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q from Fintype.card_pos)
  calc
    ∑ h ∈ Finset.Icc 1 H, (h : ℝ) * (primePolyCount K h : ℝ) * (1 / (q : ℝ) ^ h)
        ≤ ∑ _h ∈ Finset.Icc 1 H, (1 : ℝ) := by
          refine Finset.sum_le_sum fun h hh => ?_
          have hh1 : 1 ≤ h := (Finset.mem_Icc.mp hh).1
          have hqh_pos : (0 : ℝ) < (q : ℝ) ^ h := pow_pos hq_pos h
          have hbd := (prime_poly_count_bounds_real K hh1).2
          rw [mul_one_div, div_le_one hqh_pos]
          exact hbd
    _ = (H : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
          have hcard : H + 1 - 1 = H := by omega
          rw [hcard]

/-- 次数不超过 `H` 的所有首一不可约多项式集合。 -/
def irreduciblesUpTo (K : Type) [Field K] [Fintype K] (H : ℕ) : Finset K[X] :=
  (Finset.Icc 1 H).biUnion (irreducibles K)

lemma mem_irreduciblesUpTo {P : K[X]} {H : ℕ} :
    P ∈ irreduciblesUpTo K H ↔ P.Monic ∧ Irreducible P ∧ 1 ≤ P.natDegree ∧ P.natDegree ≤ H := by
  simp only [irreduciblesUpTo, Finset.mem_biUnion, Finset.mem_Icc, mem_irreducibles]
  constructor
  · rintro ⟨d, ⟨hd1, hdH⟩, hPm, rfl, hPi⟩
    exact ⟨hPm, hPi, hd1, hdH⟩
  · rintro ⟨hPm, hPi, hd1, hdH⟩
    exact ⟨P.natDegree, ⟨hd1, hdH⟩, hPm, rfl, hPi⟩

lemma irreducibles_pairwiseDisjoint (K : Type) [Field K] [Fintype K] (H : ℕ) :
    (↑(Finset.Icc 1 H) : Set ℕ).PairwiseDisjoint (irreducibles K) := by
  intro d₁ _ d₂ _ hne
  refine Finset.disjoint_left.mpr fun P h1 h2 => ?_
  exact hne ((mem_irreducibles.mp h1).2.1.symm.trans (mem_irreducibles.mp h2).2.1)

/-- 按次数分组求和恒等式：在 `irreduciblesUpTo K H` 上对仅依赖次数的函数求和。 -/
lemma sum_irreduciblesUpTo_by_deg (K : Type) [Field K] [Fintype K] (H : ℕ) (f : ℕ → ℝ) :
    ∑ P ∈ irreduciblesUpTo K H, f P.natDegree =
      ∑ h ∈ Finset.Icc 1 H, (primePolyCount K h : ℝ) * f h := by
  unfold irreduciblesUpTo
  rw [Finset.sum_biUnion (irreducibles_pairwiseDisjoint K H)]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hcongr : ∀ P ∈ irreducibles K h, f P.natDegree = f h := by
    intro P hP
    rw [(mem_irreducibles.mp hP).2.1]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, primePolyCount]

/-- **单色 Euler 乘积显式上界（`CP20-Q4 §8` 筛分主项底座）**：
`∏_{P ∈ irreduciblesUpTo K H} (1 - 1 / q^(deg P)) ≤ exp(4) / (H + 1)`。 -/
theorem euler_prod_single_color_le (K : Type) [Field K] [Fintype K] (H : ℕ) :
    ∏ P ∈ irreduciblesUpTo K H, (1 - 1 / (Fintype.card K : ℝ) ^ P.natDegree) ≤
      Real.exp 4 / ((H : ℝ) + 1) := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hfactor : ∀ P ∈ irreduciblesUpTo K H,
      0 ≤ 1 - 1 / (q : ℝ) ^ P.natDegree ∧
      1 - 1 / (q : ℝ) ^ P.natDegree ≤ Real.exp (-(1 / (q : ℝ) ^ P.natDegree)) := by
    intro P hP
    have hdeg1 : 1 ≤ P.natDegree := (mem_irreduciblesUpTo.mp hP).2.2.1
    have h2 : (2 : ℝ) ≤ (q : ℝ) ^ P.natDegree := two_le_pow_of_two_le hq hdeg1
    have hle1 : 1 / (q : ℝ) ^ P.natDegree ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    refine ⟨by linarith, ?_⟩
    have hexp := Real.add_one_le_exp (-(1 / (q : ℝ) ^ P.natDegree))
    linarith
  have hprod_le :
      ∏ P ∈ irreduciblesUpTo K H, (1 - 1 / (q : ℝ) ^ P.natDegree) ≤
        Real.exp (- ∑ P ∈ irreduciblesUpTo K H, (1 / (q : ℝ) ^ P.natDegree)) := by
    calc
      ∏ P ∈ irreduciblesUpTo K H, (1 - 1 / (q : ℝ) ^ P.natDegree)
          ≤ ∏ P ∈ irreduciblesUpTo K H, Real.exp (-(1 / (q : ℝ) ^ P.natDegree)) :=
            Finset.prod_le_prod₀ (fun P hP => (hfactor P hP).1) (fun P hP => (hfactor P hP).2)
      _ = Real.exp (∑ P ∈ irreduciblesUpTo K H, -(1 / (q : ℝ) ^ P.natDegree)) :=
            (Real.exp_sum _ _).symm
      _ = Real.exp (- ∑ P ∈ irreduciblesUpTo K H, (1 / (q : ℝ) ^ P.natDegree)) := by
            rw [Finset.sum_neg_distrib]
  have hsum_eq : ∑ P ∈ irreduciblesUpTo K H, (1 / (q : ℝ) ^ P.natDegree) =
      ∑ h ∈ Finset.Icc 1 H, (primePolyCount K h : ℝ) / (q : ℝ) ^ h := by
    rw [sum_irreduciblesUpTo_by_deg K H (fun h => 1 / (q : ℝ) ^ h)]
    refine Finset.sum_congr rfl fun h _ => by ring
  have hsum_ge : Real.log ((H : ℝ) + 1) - 4 ≤
      ∑ P ∈ irreduciblesUpTo K H, (1 / (q : ℝ) ^ P.natDegree) := by
    rw [hsum_eq]
    linarith [(mertens_single_color_sum K H).1, (harmonicSum_log_bounds H).1]
  have hH1_pos : (0 : ℝ) < (H : ℝ) + 1 := by positivity
  calc
    ∏ P ∈ irreduciblesUpTo K H, (1 - 1 / (q : ℝ) ^ P.natDegree)
        ≤ Real.exp (- ∑ P ∈ irreduciblesUpTo K H, (1 / (q : ℝ) ^ P.natDegree)) := hprod_le
    _ ≤ Real.exp (4 - Real.log ((H : ℝ) + 1)) := by
          apply Real.exp_le_exp.mpr
          linarith
    _ = Real.exp 4 / Real.exp (Real.log ((H : ℝ) + 1)) := Real.exp_sub _ _
    _ = Real.exp 4 / ((H : ℝ) + 1) := by rw [Real.exp_log hH1_pos]

end PrimePolyCount

/-! ## 第二部分：无平方因子首一多项式计数与倍数计数渐近（`CP20-Q4 §7` 式 (19) 底座） -/

section SquarefreeCounting

variable {K : Type} [Field K] [Fintype K]

/-- 首一 `m` 次无平方因子多项式集合。 -/
def sqfMonics (K : Type) [Field K] [Fintype K] (m : ℕ) : Finset K[X] :=
  (monics K m).filter Squarefree

/-- 被 `R` 整除的首一 `m` 次无平方因子多项式集合。 -/
def sqfMultiples (K : Type) [Field K] [Fintype K] (R : K[X]) (m : ℕ) : Finset K[X] :=
  (sqfMonics K m).filter (fun L => R ∣ L)

theorem mem_sqfMonics {L : K[X]} {m : ℕ} :
    L ∈ sqfMonics K m ↔ L.Monic ∧ L.natDegree = m ∧ Squarefree L := by
  simp only [sqfMonics, Finset.mem_filter, mem_monics, and_assoc]

theorem mem_sqfMultiples {R L : K[X]} {m : ℕ} :
    L ∈ sqfMultiples K R m ↔ L.Monic ∧ L.natDegree = m ∧ Squarefree L ∧ R ∣ L := by
  simp only [sqfMultiples, Finset.mem_filter, mem_sqfMonics, and_assoc]

/-- 辅助引理：任何多重集之积等于按去重元素及重数写的乘积。 -/
private lemma multiset_prod_eq_finset_prod_pow {α : Type*} [CommMonoid α] [DecidableEq α]
    (s : Multiset α) :
    s.prod = ∏ a ∈ s.toFinset, a ^ s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a ∈ s
    · have hto : (a ::ₘ s).toFinset = s.toFinset := by
        ext x
        simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        exact ⟨fun h => h.elim (fun he => he ▸ ha) id, Or.inr⟩
      rw [Multiset.prod_cons, ih, hto]
      have ha_mem : a ∈ s.toFinset := Multiset.mem_toFinset.mpr ha
      rw [← Finset.mul_prod_erase s.toFinset (fun x => x ^ (a ::ₘ s).count x) ha_mem]
      rw [← Finset.mul_prod_erase s.toFinset (fun x => x ^ s.count x) ha_mem]
      rw [Multiset.count_cons_self, pow_succ', mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne : x ≠ a := (Finset.mem_erase.mp hx).1
      rw [Multiset.count_cons_of_ne hne]
    · have ha_not : a ∉ s.toFinset := by rwa [Multiset.mem_toFinset]
      have hto : (a ::ₘ s).toFinset = insert a s.toFinset := by
        ext x
        simp only [Multiset.mem_toFinset, Multiset.mem_cons, Finset.mem_insert]
      rw [Multiset.prod_cons, ih, hto, Finset.prod_insert ha_not, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr ha, zero_add, pow_one]
      congr 1
      refine Finset.prod_congr rfl fun x hx => ?_
      have hne : x ≠ a := fun h => ha (h ▸ Multiset.mem_toFinset.mp hx)
      rw [Multiset.count_cons_of_ne hne]

omit [Fintype K] in
/-- 每个首一多项式均可唯一分解为 `M = S * E^2`（其中 `S` 首一无平方，`E` 首一）。 -/
theorem exists_unique_sqf_mul_sq {M : K[X]} (hM : M.Monic) :
    ∃! p : K[X] × K[X], p.1.Monic ∧ Squarefree p.1 ∧ p.2.Monic ∧ M = p.1 * p.2 ^ 2 := by
  let f := normalizedFactors M
  let Sset := (primes M).filter (fun P => f.count P % 2 = 1)
  let S : K[X] := block Sset
  let E : K[X] := ∏ P ∈ primes M, P ^ (f.count P / 2)
  have hS_sub : Sset ⊆ primes M := Finset.filter_subset _ _
  have hS_props := block_props hM hS_sub
  have hS_mon : S.Monic := hS_props.1
  have hS_sq : Squarefree S :=
    (squarefree_iff_nodup_normalizedFactors hS_mon.ne_zero).mpr (hS_props.2.2.1.symm ▸ Sset.nodup)
  have hE_mon : E.Monic := by
    refine monic_prod_of_monic _ _ fun P hP => ?_
    exact ((mem_primes hM.ne_zero).mp hP).2.1.pow _
  have hS_eq : S = ∏ P ∈ primes M, P ^ (f.count P % 2) := by
    unfold S block Sset
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun P _ => ?_
    have hmod : f.count P % 2 = 0 ∨ f.count P % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]
  have hmul : M = S * E ^ 2 := by
    rw [hS_eq]
    unfold E
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    have hterm : ∀ P ∈ primes M,
        P ^ (f.count P % 2) * (P ^ (f.count P / 2)) ^ 2 = P ^ (f.count P) := by
      intro P _
      rw [← pow_mul, ← pow_add, mul_comm (f.count P / 2) 2, Nat.mod_add_div]
    rw [Finset.prod_congr rfl hterm]
    conv_lhs => rw [← factor_identity hM]
    change f.prod = ∏ x ∈ primes M, x ^ Multiset.count x f
    rw [multiset_prod_eq_finset_prod_pow f]
    refine Finset.prod_congr (by ext x; simp [primes, f]) fun x _ => rfl
  refine ⟨(S, E), ⟨hS_mon, hS_sq, hE_mon, hmul⟩, ?_⟩
  rintro ⟨S', E'⟩ ⟨hS'_mon, hS'_sq, hE'_mon, hmul'⟩
  dsimp only at hS'_mon hS'_sq hE'_mon hmul'
  have heq : S' * E' ^ 2 = S * E ^ 2 := hmul'.symm.trans hmul
  have hnf_eq : normalizedFactors (S' * E' ^ 2) = normalizedFactors (S * E ^ 2) :=
    congrArg normalizedFactors heq
  rw [normalizedFactors_mul hS'_mon.ne_zero (pow_ne_zero 2 hE'_mon.ne_zero),
      normalizedFactors_mul hS_mon.ne_zero (pow_ne_zero 2 hE_mon.ne_zero),
      sq, sq,
      normalizedFactors_mul hE'_mon.ne_zero hE'_mon.ne_zero,
      normalizedFactors_mul hE_mon.ne_zero hE_mon.ne_zero] at hnf_eq
  have hS'_nodup : (normalizedFactors S').Nodup :=
    (squarefree_iff_nodup_normalizedFactors hS'_mon.ne_zero).mp hS'_sq
  have hS_nodup : (normalizedFactors S).Nodup :=
    (squarefree_iff_nodup_normalizedFactors hS_mon.ne_zero).mp hS_sq
  have hnf_S : normalizedFactors S' = normalizedFactors S := by
    ext P
    have hc := congrArg (Multiset.count P) hnf_eq
    simp only [Multiset.count_add] at hc
    have hle1 : (normalizedFactors S').count P ≤ 1 := Multiset.nodup_iff_count_le_one.mp hS'_nodup P
    have hle2 : (normalizedFactors S).count P ≤ 1 := Multiset.nodup_iff_count_le_one.mp hS_nodup P
    omega
  have hnf_E : normalizedFactors E' = normalizedFactors E := by
    ext P
    have hc := congrArg (Multiset.count P) hnf_eq
    simp only [Multiset.count_add] at hc
    have hle1 : (normalizedFactors S').count P ≤ 1 := Multiset.nodup_iff_count_le_one.mp hS'_nodup P
    have hle2 : (normalizedFactors S).count P ≤ 1 := Multiset.nodup_iff_count_le_one.mp hS_nodup P
    omega
  have hS_eq' : S' = S := by
    rw [← factor_identity hS'_mon, ← factor_identity hS_mon, hnf_S]
  have hE_eq' : E' = E := by
    rw [← factor_identity hE'_mon, ← factor_identity hE_mon, hnf_E]
  exact Prod.ext hS_eq' hE_eq'

/-- 卷积计数恒等式：`∑_{k=0}^{⌊m/2⌋} |sqfMonics K (m - 2k)| * q^k = q^m`。 -/
theorem sum_card_sqfMonics_mul_pow (K : Type) [Field K] [Fintype K] (m : ℕ) :
    ∑ k ∈ Finset.range (m / 2 + 1), (sqfMonics K (m - 2 * k)).card * Fintype.card K ^ k =
      Fintype.card K ^ m := by
  let T : ℕ → Finset (K[X] × K[X]) := fun k => sqfMonics K (m - 2 * k) ×ˢ monics K k
  let idx : Finset (Σ k : ℕ, K[X] × K[X]) := (Finset.range (m / 2 + 1)).sigma T
  have hcard_idx : idx.card =
      ∑ k ∈ Finset.range (m / 2 + 1), (sqfMonics K (m - 2 * k)).card * Fintype.card K ^ k := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [T, Finset.card_product, card_monics]
  rw [← hcard_idx, ← card_monics K m]
  refine Finset.card_bij (fun x _ => x.2.1 * x.2.2 ^ 2) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_sigma] at hx
    rcases hx with ⟨hk, hp⟩
    rw [Finset.mem_range] at hk
    rw [Finset.mem_product, mem_sqfMonics, mem_monics] at hp
    rcases hp with ⟨⟨hSm, hSd, _⟩, ⟨hEm, hEd⟩⟩
    refine mem_monics.mpr ⟨hSm.mul (hEm.pow 2), ?_⟩
    rw [natDegree_mul hSm.ne_zero (pow_ne_zero 2 hEm.ne_zero), natDegree_pow, hSd, hEd]
    omega
  · intro x hx y hy hEq
    rw [Finset.mem_sigma] at hx hy
    rw [Finset.mem_product, mem_sqfMonics, mem_monics] at hx hy
    rcases hx with ⟨_, ⟨hS1m, _, hS1sq⟩, ⟨hE1m, hE1d⟩⟩
    rcases hy with ⟨_, ⟨hS2m, _, hS2sq⟩, ⟨hE2m, hE2d⟩⟩
    have hM_mon : (x.2.1 * x.2.2 ^ 2).Monic := hS1m.mul (hE1m.pow 2)
    have huniq := exists_unique_sqf_mul_sq hM_mon
    have h1 := huniq.unique ⟨hS1m, hS1sq, hE1m, rfl⟩ ⟨hS2m, hS2sq, hE2m, hEq⟩
    have hS : x.2.1 = y.2.1 := congrArg Prod.fst h1
    have hE : x.2.2 = y.2.2 := congrArg Prod.snd h1
    have hk : x.1 = y.1 := by rw [← hE1d, ← hE2d, hE]
    cases x; cases y
    dsimp only at hk hS hE
    subst hk
    exact Sigma.ext rfl (heq_of_eq (Prod.ext hS hE))
  · intro M hM
    obtain ⟨hMm, hMd⟩ := mem_monics.mp hM
    rcases (exists_unique_sqf_mul_sq hMm).exists with ⟨⟨S, E⟩, hSm, hSsq, hEm, hmul⟩
    have hdeg : S.natDegree + 2 * E.natDegree = m := by
      rw [← hMd, hmul, natDegree_mul hSm.ne_zero (pow_ne_zero 2 hEm.ne_zero), natDegree_pow]
    refine ⟨⟨E.natDegree, (S, E)⟩, ?_, hmul.symm⟩
    rw [Finset.mem_sigma]
    dsimp only
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_product, mem_sqfMonics, mem_monics]
    dsimp only
    exact ⟨⟨hSm, by omega, hSsq⟩, ⟨hEm, rfl⟩⟩

/-- **无平方因子首一多项式精确计数定理（`card_sqfMonics`）**：
- `m = 0`: `1`
- `m = 1`: `q`
- `m ≥ 2`: `q ^ m - q ^ (m - 1)`。 -/
theorem card_sqfMonics_zero (K : Type) [Field K] [Fintype K] :
    (sqfMonics K 0).card = 1 := by
  have h := sum_card_sqfMonics_mul_pow K 0
  simpa using h

theorem card_sqfMonics_one (K : Type) [Field K] [Fintype K] :
    (sqfMonics K 1).card = Fintype.card K := by
  have h := sum_card_sqfMonics_mul_pow K 1
  simpa using h

theorem card_sqfMonics_of_two_le (K : Type) [Field K] [Fintype K] {m : ℕ} (hm : 2 ≤ m) :
    (sqfMonics K m).card = Fintype.card K ^ m - Fintype.card K ^ (m - 1) := by
  have h := sum_card_sqfMonics_mul_pow K m
  have hdiv : m / 2 + 1 = ((m - 2) / 2 + 1) + 1 := by omega
  rw [hdiv, Finset.sum_range_succ'] at h
  simp only [mul_zero, Nat.sub_zero, pow_zero, mul_one] at h
  have htail :
      ∑ k ∈ Finset.range ((m - 2) / 2 + 1),
          (sqfMonics K (m - 2 * (k + 1))).card * Fintype.card K ^ (k + 1) =
        Fintype.card K ^ (m - 1) := by
    calc
      ∑ k ∈ Finset.range ((m - 2) / 2 + 1),
          (sqfMonics K (m - 2 * (k + 1))).card * Fintype.card K ^ (k + 1)
          = Fintype.card K * ∑ k ∈ Finset.range ((m - 2) / 2 + 1),
              (sqfMonics K ((m - 2) - 2 * k)).card * Fintype.card K ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            have hsub : m - 2 * (k + 1) = (m - 2) - 2 * k := by omega
            rw [hsub, pow_succ']
            ring
      _ = Fintype.card K * Fintype.card K ^ (m - 2) := by
            rw [sum_card_sqfMonics_mul_pow K (m - 2)]
      _ = Fintype.card K ^ (m - 1) := by
            rw [← pow_succ']
            congr 1
            omega
  rw [htail] at h
  omega

/-- 汇总版 `card_sqfMonics`。 -/
theorem card_sqfMonics (K : Type) [Field K] [Fintype K] (m : ℕ) :
    (sqfMonics K m).card =
      if m = 0 then 1
      else if m = 1 then Fintype.card K
      else Fintype.card K ^ m - Fintype.card K ^ (m - 1) := by
  rcases m with _ | _ | k
  · simp [card_sqfMonics_zero]
  · simp [card_sqfMonics_one]
  · simp [card_sqfMonics_of_two_le K (show 2 ≤ k + 2 by omega)]

/-- 无平方因子首一多项式个数下界：对所有 `m : ℕ`，`|sqfMonics K m| ≥ q^m / 2`。 -/
theorem half_pow_le_card_sqfMonics (K : Type) [Field K] [Fintype K] (m : ℕ) :
    (Fintype.card K : ℝ) ^ m / 2 ≤ ((sqfMonics K m).card : ℝ) := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  rcases m with _ | _ | k
  · rw [card_sqfMonics_zero]; norm_num
  · rw [card_sqfMonics_one]; simp; linarith
  · rw [card_sqfMonics_of_two_le K (show 2 ≤ k + 2 by omega)]
    have hpow_le : q ^ (k + 1) ≤ q ^ (k + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hsub : ((q ^ (k + 2) - q ^ (k + 1) : ℕ) : ℝ) = (q : ℝ) ^ (k + 2) - (q : ℝ) ^ (k + 1) := by
      rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow]
    have h2 : 2 * (q : ℝ) ^ (k + 1) ≤ (q : ℝ) ^ (k + 2) := by
      rw [pow_succ' (q : ℝ) (k + 1)]
      exact mul_le_mul_of_nonneg_right hq2 (pow_nonneg (show (0 : ℝ) ≤ (q : ℝ) by linarith) (k + 1))
    change (q : ℝ) ^ (k + 2) / 2 ≤ ((q ^ (k + 2) - q ^ (k + 1) : ℕ) : ℝ)
    rw [hsub]
    linarith

/-! ### 无平方因子倍数计数精确递推与渐近公式（`CP20-Q4 §7` 式 (19)） -/

omit [Fintype K] in
/-- 若 `P` 不可约且 `P ∤ R`，则 `IsCoprime P R`。 -/
private lemma isCoprime_of_irreducible_not_dvd {P R : K[X]}
    (hPi : Irreducible P) (hndvd : ¬ P ∣ R) : IsCoprime P R :=
  hPi.coprime_iff_not_dvd.mpr hndvd

/-- 若 `m < deg P`，则被 `R * P` 整除的 `m` 次无平方首一多项式个数为 `0`。 -/
theorem card_sqfMultiples_mul_prime_lt {R P : K[X]} {m : ℕ}
    (_hP_irred : Irreducible P) (hm : m < P.natDegree) :
    (sqfMultiples K (R * P) m).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro L hL
  obtain ⟨hLm, hLd, _, hRP⟩ := mem_sqfMultiples.mp hL
  have hP_dvd : P ∣ L := dvd_trans (dvd_mul_left P R) hRP
  have hle : P.natDegree ≤ L.natDegree := natDegree_le_of_dvd hP_dvd hLm.ne_zero
  omega

/-- **无平方因子倍数精确递推**：对首一无平方 `R`、首一不可约 `P`（`P ∤ R`）及 `m ≥ deg P`，
`N_{R*P}(m) + N_{R*P}(m - deg P) = N_R(m - deg P)`。 -/
theorem card_sqfMultiples_mul_prime_add {R P : K[X]} {m : ℕ}
    (_hR_mon : R.Monic) (hP_mon : P.Monic) (hP_irred : Irreducible P)
    (hndvd : ¬ P ∣ R) (hm : P.natDegree ≤ m) :
    (sqfMultiples K (R * P) m).card + (sqfMultiples K (R * P) (m - P.natDegree)).card =
      (sqfMultiples K R (m - P.natDegree)).card := by
  have hcopPR : IsCoprime P R := isCoprime_of_irreducible_not_dvd hP_irred hndvd
  have hcopRP : IsCoprime R P := hcopPR.symm
  have hbij : (sqfMultiples K (R * P) m).card =
      ((sqfMultiples K R (m - P.natDegree)).filter (fun M => ¬ P ∣ M)).card := by
    symm
    refine Finset.card_bij (fun M _ => P * M) ?_ ?_ ?_
    · intro M hM
      rw [Finset.mem_filter, mem_sqfMultiples] at hM
      rcases hM with ⟨⟨hMm, hMd, hMsq, hRM⟩, hPndvd⟩
      refine mem_sqfMultiples.mpr ⟨hP_mon.mul hMm, ?_, ?_, ?_⟩
      · rw [natDegree_mul hP_mon.ne_zero hMm.ne_zero, hMd, Nat.add_sub_of_le hm]
      · rw [squarefree_iff_nodup_normalizedFactors (mul_ne_zero hP_mon.ne_zero hMm.ne_zero),
            normalizedFactors_mul hP_mon.ne_zero hMm.ne_zero,
            normalizedFactors_irreducible hP_irred, hP_mon.normalize_eq_self]
        have hM_nodup : (normalizedFactors M).Nodup :=
          (squarefree_iff_nodup_normalizedFactors hMm.ne_zero).mp hMsq
        have hP_not_mem : P ∉ normalizedFactors M := by
          intro hmem
          exact hPndvd ((Polynomial.mem_normalizedFactors_iff hMm.ne_zero).mp hmem).2.2
        simpa [Multiset.nodup_cons, hP_not_mem] using hM_nodup
      · rw [mul_comm R P]
        exact mul_dvd_mul_left P hRM
    · intro M₁ _ M₂ _ hEq
      exact mul_left_cancel₀ hP_mon.ne_zero hEq
    · intro L hL
      obtain ⟨hLm, hLd, hLsq, hRP⟩ := mem_sqfMultiples.mp hL
      have hP_dvd : P ∣ L := dvd_trans (dvd_mul_left P R) hRP
      rcases hP_dvd with ⟨M, rfl⟩
      have hMm : M.Monic := hP_mon.of_mul_monic_left hLm
      have hMd : M.natDegree = m - P.natDegree := by
        rw [natDegree_mul hP_mon.ne_zero hMm.ne_zero] at hLd
        omega
      have hMsq : Squarefree M := hLsq.squarefree_of_dvd (dvd_mul_left M P)
      have hPndvd : ¬ P ∣ M := by
        rintro ⟨Q, rfl⟩
        have hsq : P * P ∣ P * (P * Q) := ⟨Q, by ring⟩
        exact hP_irred.not_isUnit (hLsq P hsq)
      have hRM : R ∣ M := by
        rcases hRP with ⟨Q, hQ⟩
        refine ⟨Q, ?_⟩
        have hcancel : P * M = P * (R * Q) := by
          calc
            P * M = R * P * Q := hQ
            _ = P * (R * Q) := by ring
        exact mul_left_cancel₀ hP_mon.ne_zero hcancel
      refine ⟨M, Finset.mem_filter.mpr ⟨mem_sqfMultiples.mpr ⟨hMm, hMd, hMsq, hRM⟩, hPndvd⟩, rfl⟩
  have hfilt : (sqfMultiples K R (m - P.natDegree)).filter (fun M => P ∣ M) =
      sqfMultiples K (R * P) (m - P.natDegree) := by
    ext M
    simp only [Finset.mem_filter, mem_sqfMultiples]
    constructor
    · rintro ⟨⟨hMm, hMd, hMsq, hRM⟩, hPM⟩
      exact ⟨hMm, hMd, hMsq, hcopRP.mul_dvd hRM hPM⟩
    · rintro ⟨hMm, hMd, hMsq, hRPM⟩
      exact ⟨⟨hMm, hMd, hMsq, dvd_trans (dvd_mul_right R P) hRPM⟩,
        dvd_trans (dvd_mul_left P R) hRPM⟩
  rw [hbij, ← hfilt, add_comm]
  have hsum := Finset.sum_filter_add_sum_filter_not
    (sqfMultiples K R (m - P.natDegree)) (fun M => P ∣ M) (fun _ => (1 : ℕ))
  simpa using hsum

/-- 无平方因子倍数密度主项：
`sqfDensity K R = (1 - 1 / q) * ∏_{P ∈ primes R} 1 / (q^(deg P) + 1)`。 -/
def sqfDensity (K : Type) [Field K] [Fintype K] (R : K[X]) : ℝ :=
  (1 - 1 / (Fintype.card K : ℝ)) *
    ∏ P ∈ primes R, (1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1))

lemma sqfDensity_one (K : Type) [Field K] [Fintype K] :
    sqfDensity K (1 : K[X]) = 1 - 1 / (Fintype.card K : ℝ) := by
  unfold sqfDensity
  have h : primes (1 : K[X]) = ∅ := by simp [primes]
  rw [h, Finset.prod_empty, mul_one]

lemma sqfDensity_bounds (K : Type) [Field K] [Fintype K] (R : K[X]) :
    0 ≤ sqfDensity K R ∧ sqfDensity K R ≤ 1 := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have h1 : 0 ≤ 1 - 1 / (q : ℝ) ∧ 1 - 1 / (q : ℝ) ≤ 1 := by
    have hinv : 1 / (q : ℝ) ≤ 1 := by
      rw [div_le_one hq_pos]
      exact_mod_cast (show 1 ≤ q by omega)
    have hinv0 : 0 ≤ 1 / (q : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hprod0 : 0 ≤ ∏ P ∈ primes R, (1 / ((q : ℝ) ^ P.natDegree + 1)) :=
    Finset.prod_nonneg fun _ _ => by positivity
  have hprod1 : ∏ P ∈ primes R, (1 / ((q : ℝ) ^ P.natDegree + 1)) ≤ 1 := by
    calc
      ∏ P ∈ primes R, (1 / ((q : ℝ) ^ P.natDegree + 1))
          ≤ ∏ _P ∈ primes R, (1 : ℝ) := by
            refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun P _ => ?_
            have hden : (1 : ℝ) ≤ (q : ℝ) ^ P.natDegree + 1 := by
              have : (0 : ℝ) ≤ (q : ℝ) ^ P.natDegree := by positivity
              linarith
            exact div_le_one_of_le₀ hden (by positivity)
      _ = 1 := Finset.prod_const_one
  unfold sqfDensity
  refine ⟨mul_nonneg h1.1 hprod0, ?_⟩
  calc
    (1 - 1 / (q : ℝ)) * ∏ P ∈ primes R, (1 / ((q : ℝ) ^ P.natDegree + 1))
        ≤ 1 * ∏ P ∈ primes R, (1 / ((q : ℝ) ^ P.natDegree + 1)) :=
          mul_le_mul_of_nonneg_right h1.2 hprod0
    _ = ∏ P ∈ primes R, (1 / ((q : ℝ) ^ P.natDegree + 1)) := one_mul _
    _ ≤ 1 := hprod1

omit [Fintype K] in
/-- 由素多项式集合 `S` 构造的乘积 `block S` 的基础性质。 -/
private lemma block_of_primes_props {S : Finset K[X]}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    (block S).Monic ∧ Squarefree (block S) ∧ primes (block S) = S := by
  have hm : ∀ P ∈ S, P.Monic := fun P hP => (hS P hP).1
  have hmon : (block S).Monic := monic_prod_of_monic _ _ hm
  have hb : block S = S.val.prod := by rw [block, Finset.prod_val]; rfl
  have hnf : normalizedFactors (block S) = S.val := by
    rw [hb, normalizedFactors_prod_eq S.val (fun P hP => (hS P hP).2)]
    exact (Multiset.map_congr rfl (g := id) (fun P hP => (hm P hP).normalize_eq_self)).trans
      (Multiset.map_id _)
  have hsq : Squarefree (block S) :=
    (squarefree_iff_nodup_normalizedFactors hmon.ne_zero).mpr (hnf.symm ▸ S.nodup)
  have hpr : primes (block S) = S := by
    unfold primes
    rw [hnf]
    ext P
    simp
  exact ⟨hmon, hsq, hpr⟩

/-- 内部强归纳主引理：以 `r = (√q)⁻¹` 给出对任意有限素集 `S` 与任意 `m : ℕ` 的指数误差界
`|N_{block S}(m) / q^m - sqfDensity K (block S)| ≤ 3^(S.card) * r^m`。 -/
private theorem sqfMultiples_approx_block (K : Type) [Field K] [Fintype K]
    (S : Finset K[X]) (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) :
    ∀ m : ℕ,
      |((sqfMultiples K (block S) m).card : ℝ) / (Fintype.card K : ℝ) ^ m -
          sqfDensity K (block S)| ≤
        (3 : ℝ) ^ S.card * ((Real.sqrt (Fintype.card K : ℝ))⁻¹) ^ m := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  set r : ℝ := (Real.sqrt (q : ℝ))⁻¹
  have hsqrt_pos : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  have hr_pos : 0 < r := inv_pos.mpr hsqrt_pos
  have hr_sq : r ^ 2 = ((q : ℝ))⁻¹ := by
    unfold r
    rw [inv_pow, Real.sq_sqrt hq_pos.le]
  have hsqrt2_le : Real.sqrt 2 ≤ Real.sqrt (q : ℝ) := Real.sqrt_le_sqrt hq2
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr_le_inv_sqrt2 : r ≤ (Real.sqrt 2)⁻¹ := inv_anti₀ hsqrt2_pos hsqrt2_le
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hr_lt1 : r < 1 := lt_of_le_of_lt hr_le_inv_sqrt2 (inv_lt_one_of_one_lt₀ hsqrt2_gt1)
  induction S using Finset.induction_on with
  | empty =>
    intro m
    have hblk : block (∅ : Finset K[X]) = 1 := by simp [block]
    rw [hblk, Finset.card_empty, pow_zero, one_mul, sqfDensity_one]
    have hmult : sqfMultiples K (1 : K[X]) m = sqfMonics K m := by
      ext L
      simp [mem_sqfMultiples, mem_sqfMonics]
    rw [hmult]
    rcases m with _ | _ | k
    · rw [card_sqfMonics_zero]
      simp only [Nat.cast_one, pow_zero, div_one, sub_sub_cancel]
      rw [abs_of_pos (by positivity)]
      rw [div_le_one hq_pos]
      linarith
    · change |((sqfMonics K 1).card : ℝ) / (q : ℝ) ^ 1 - (1 - 1 / (q : ℝ))| ≤ r ^ 1
      rw [card_sqfMonics_one]
      change |(q : ℝ) / (q : ℝ) ^ 1 - (1 - 1 / (q : ℝ))| ≤ r ^ 1
      rw [pow_one, pow_one, div_self hq_pos.ne', sub_sub_cancel]
      rw [abs_of_pos (by positivity)]
      calc
        1 / (q : ℝ) = r ^ 2 := by rw [one_div, hr_sq]
        _ = r * r := sq r
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hr_lt1.le hr_pos.le
        _ = r := mul_one r
    · rw [card_sqfMonics_of_two_le K (show 2 ≤ k + 2 by omega)]
      have hpow_le : q ^ (k + 1) ≤ q ^ (k + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hcast : ((q ^ (k + 2) - q ^ (k + 1) : ℕ) : ℝ) =
          (q : ℝ) ^ (k + 2) - (q : ℝ) ^ (k + 1) := by
        rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow]
      change |((q ^ (k + 2) - q ^ (k + 1) : ℕ) : ℝ) / (q : ℝ) ^ (k + 2) - (1 - 1 / (q : ℝ))| ≤
        r ^ (k + 2)
      rw [hcast]
      have hzero : ((q : ℝ) ^ (k + 2) - (q : ℝ) ^ (k + 1)) / (q : ℝ) ^ (k + 2) -
          (1 - 1 / (q : ℝ)) = 0 := by
        have hqne : (q : ℝ) ≠ 0 := hq_pos.ne'
        rw [pow_succ (q : ℝ) (k + 1)]
        field_simp [hqne]
        ring
      rw [hzero, abs_zero]
      positivity
  | @insert P S hPnot ih =>
    have hS' : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q :=
      fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ)
    have hP_props := hS P (Finset.mem_insert_self P S)
    have hPm : P.Monic := hP_props.1
    have hPi : Irreducible P := hP_props.2
    have hih := ih hS'
    set R := block S
    obtain ⟨hRm, hRsq, hRpr⟩ := block_of_primes_props hS'
    have hblk_ins : block (insert P S) = R * P := by
      change block (insert P S) = block S * P
      unfold block
      rw [Finset.prod_insert hPnot, mul_comm]
    have hPndvd : ¬ P ∣ R := by
      intro hdvd
      have hmem : P ∈ primes R := (mem_primes hRm.ne_zero).mpr ⟨hPi, hPm, hdvd⟩
      rw [hRpr] at hmem
      exact hPnot hmem
    have hRP_pr : primes (R * P) = insert P S := by
      rw [← hblk_ins]
      exact (block_of_primes_props hS).2.2
    have hdens_mul : sqfDensity K (R * P) =
        sqfDensity K R * (1 / ((q : ℝ) ^ P.natDegree + 1)) := by
      unfold sqfDensity
      rw [hRP_pr, hRpr, Finset.prod_insert hPnot]
      ring
    set d := P.natDegree
    have hd_pos : 0 < d := natDegree_pos_of_monic_irreducible hPm hPi
    set C : ℝ := (3 : ℝ) ^ S.card
    have hC_ge1 : (1 : ℝ) ≤ C := one_le_pow₀ (by norm_num)
    have hC_pos : 0 < C := by positivity
    rw [hblk_ins, Finset.card_insert_of_notMem hPnot, pow_succ']
    -- 对 `m` 做强归纳
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihm =>
      by_cases hlt : m < d
      · -- `m < d` 时无倍数，误差就是 `sqfDensity K (R * P) ≤ 1 / q^d = r^(2d) ≤ r^m`
        rw [card_sqfMultiples_mul_prime_lt hPi hlt]
        simp only [Nat.cast_zero, zero_div, zero_sub, abs_neg]
        have hdens_nn : 0 ≤ sqfDensity K (R * P) := (sqfDensity_bounds K (R * P)).1
        rw [abs_of_nonneg hdens_nn, hdens_mul]
        have hR_le1 : sqfDensity K R ≤ 1 := (sqfDensity_bounds K R).2
        have hqd_pos : (0 : ℝ) < (q : ℝ) ^ d := pow_pos hq_pos d
        have hstep1 : sqfDensity K R * (1 / ((q : ℝ) ^ d + 1)) ≤ 1 / (q : ℝ) ^ d := by
          calc
            sqfDensity K R * (1 / ((q : ℝ) ^ d + 1))
                ≤ 1 * (1 / ((q : ℝ) ^ d + 1)) :=
                  mul_le_mul_of_nonneg_right hR_le1 (by positivity)
            _ = 1 / ((q : ℝ) ^ d + 1) := one_mul _
            _ ≤ 1 / (q : ℝ) ^ d := one_div_le_one_div_of_le hqd_pos (by linarith)
        have hstep2 : 1 / (q : ℝ) ^ d = r ^ (2 * d) := by
          rw [pow_mul, hr_sq, inv_pow, one_div]
        have hstep3 : r ^ (2 * d) ≤ r ^ m :=
          pow_le_pow_of_le_one hr_pos.le hr_lt1.le (by omega)
        have hstep4 : (1 : ℝ) ≤ 3 * C := by linarith
        calc
          sqfDensity K R * (1 / ((q : ℝ) ^ d + 1))
              ≤ r ^ m := by linarith [hstep1, hstep2, hstep3]
          _ = 1 * r ^ m := (one_mul _).symm
          _ ≤ (3 * C) * r ^ m := mul_le_mul_of_nonneg_right hstep4 (by positivity)
      · -- `d ≤ m` 时利用递推 `N_{R*P}(m) + N_{R*P}(m-d) = N_R(m-d)`
        have hm_ge : d ≤ m := Nat.le_of_not_lt hlt
        have hrec_nat := card_sqfMultiples_mul_prime_add hRm hPm hPi hPndvd hm_ge
        have hrec_real : ((sqfMultiples K (R * P) m).card : ℝ) +
            ((sqfMultiples K (R * P) (m - d)).card : ℝ) =
            ((sqfMultiples K R (m - d)).card : ℝ) := by
          exact_mod_cast hrec_nat
        set t : ℝ := ((q : ℝ) ^ d)⁻¹
        have ht_pos : 0 < t := inv_pos.mpr (pow_pos hq_pos d)
        have hqm_split : (q : ℝ) ^ m = (q : ℝ) ^ d * (q : ℝ) ^ (m - d) := by
          rw [← pow_add, Nat.add_sub_of_le hm_ge]
        have hnorm_rec :
            ((sqfMultiples K (R * P) m).card : ℝ) / (q : ℝ) ^ m =
              t * (((sqfMultiples K R (m - d)).card : ℝ) / (q : ℝ) ^ (m - d)) -
              t * (((sqfMultiples K (R * P) (m - d)).card : ℝ) / (q : ℝ) ^ (m - d)) := by
          have hqd_ne : (q : ℝ) ^ d ≠ 0 := (pow_pos hq_pos d).ne'
          have hqmd_ne : (q : ℝ) ^ (m - d) ≠ 0 := (pow_pos hq_pos (m - d)).ne'
          rw [hqm_split]
          unfold t
          field_simp [hqd_ne, hqmd_ne]
          linarith
        have hdens_rec : sqfDensity K (R * P) = t * sqfDensity K R - t * sqfDensity K (R * P) := by
          rw [hdens_mul]
          unfold t
          have hqd_ne : (q : ℝ) ^ d ≠ 0 := (pow_pos hq_pos d).ne'
          have hden_ne : (q : ℝ) ^ d + 1 ≠ 0 := by positivity
          field_simp [hqd_ne, hden_ne]
          ring
        have herr_rec :
            ((sqfMultiples K (R * P) m).card : ℝ) / (q : ℝ) ^ m - sqfDensity K (R * P) =
              t * (((sqfMultiples K R (m - d)).card : ℝ) / (q : ℝ) ^ (m - d) - sqfDensity K R) -
              t * (((sqfMultiples K (R * P) (m - d)).card : ℝ) / (q : ℝ) ^ (m - d) -
                sqfDensity K (R * P)) := by
          conv_lhs => rw [hnorm_rec, hdens_rec]
          ring
        have h1 := hih (m - d)
        have h2 := ihm (m - d) (by omega)
        have ht_r : t * r ^ (m - d) = r ^ d * r ^ m := by
          have ht_eq : t = r ^ (2 * d) := by
            unfold t
            rw [pow_mul, hr_sq, inv_pow]
          rw [ht_eq, ← pow_add, ← pow_add]
          congr 1
          omega
        have h4rd : 4 * r ^ d ≤ 3 := by
          have hrd_le : r ^ d ≤ (Real.sqrt 2)⁻¹ := by
            calc
              r ^ d ≤ r ^ 1 := pow_le_pow_of_le_one hr_pos.le hr_lt1.le hd_pos
              _ = r := pow_one r
              _ ≤ (Real.sqrt 2)⁻¹ := hr_le_inv_sqrt2
          have h4_le : 4 * (Real.sqrt 2)⁻¹ ≤ 3 := by
            rw [mul_inv_le_iff₀ hsqrt2_pos]
            have hsq : (4 : ℝ) ^ 2 ≤ (3 * Real.sqrt 2) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]
              norm_num
            nlinarith [hsqrt2_pos]
          linarith
        calc
          |((sqfMultiples K (R * P) m).card : ℝ) / (q : ℝ) ^ m - sqfDensity K (R * P)|
              = |t * (((sqfMultiples K R (m - d)).card : ℝ) / (q : ℝ) ^ (m - d) - sqfDensity K R) -
                  t * (((sqfMultiples K (R * P) (m - d)).card : ℝ) / (q : ℝ) ^ (m - d) -
                    sqfDensity K (R * P))| := by rw [herr_rec]
          _ ≤ |t * (((sqfMultiples K R (m - d)).card : ℝ) / (q : ℝ) ^ (m - d) - sqfDensity K R)| +
              |t * (((sqfMultiples K (R * P) (m - d)).card : ℝ) / (q : ℝ) ^ (m - d) -
                sqfDensity K (R * P))| := abs_sub _ _
          _ = t * |((sqfMultiples K R (m - d)).card : ℝ) / (q : ℝ) ^ (m - d) - sqfDensity K R| +
              t * |((sqfMultiples K (R * P) (m - d)).card : ℝ) / (q : ℝ) ^ (m - d) -
                sqfDensity K (R * P)| := by
                rw [abs_mul, abs_mul, abs_of_pos ht_pos]
          _ ≤ t * (C * r ^ (m - d)) + t * (3 * C * r ^ (m - d)) := by
                gcongr
          _ = (t * r ^ (m - d)) * (4 * C) := by ring
          _ = (r ^ d * r ^ m) * (4 * C) := by rw [ht_r]
          _ = (4 * r ^ d) * C * r ^ m := by ring
          _ ≤ 3 * C * r ^ m := by
                gcongr

omit [Fintype K] in
/-- 素因子个数不超过次数：对任意首一多项式 `R`，`(primes R).card ≤ R.natDegree`。 -/
lemma card_primes_le_natDegree {R : K[X]} (hR : R.Monic) :
    (primes R).card ≤ R.natDegree := by
  have hbp := block_props hR (Finset.Subset.refl (primes R))
  have hle1 : (primes R).card ≤ weight (primes R) := by
    unfold weight
    calc
      (primes R).card = ∑ _P ∈ primes R, 1 := by simp
      _ ≤ ∑ P ∈ primes R, P.natDegree := by
            refine Finset.sum_le_sum fun P hP => ?_
            obtain ⟨hPi, hPm, _⟩ := (mem_primes hR.ne_zero).mp hP
            exact natDegree_pos_of_monic_irreducible hPm hPi
  have hle2 : (block (primes R)).natDegree ≤ R.natDegree :=
    natDegree_le_of_dvd hbp.2.1 hR.ne_zero
  rw [hbp.2.2.2.1] at hle2
  exact le_trans hle1 hle2

/-- 实数幂恒等式：`((Real.sqrt q)⁻¹) ^ m = (q : ℝ) ^ (-(m : ℝ) / 2)`。 -/
lemma inv_sqrt_pow_eq_rpow {q : ℕ} (hq : 0 < q) (m : ℕ) :
    ((Real.sqrt (q : ℝ))⁻¹) ^ m = (q : ℝ) ^ (-(m : ℝ) / 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hq_pos.le, ← Real.rpow_natCast,
      ← Real.rpow_mul hq_pos.le]
  congr 1
  ring

/-- **无平方因子倍数计数主项与误差（`CP20-Q4 §7` 式 (19) 底座，`card_sqfMultiples_approx`）**：
对任意首一无平方因子多项式 `R ∈ K[X]` 及任意 `m : ℕ`：
`|(card (sqfMultiples K R m) : ℝ) / q^m - (1 - 1/q) * ∏_{P ∈ primes R} 1 / (q^(deg P) + 1)| ≤ 3^(deg R) * q^(-m/2)`。 -/
theorem card_sqfMultiples_approx (K : Type) [Field K] [Fintype K]
    {R : K[X]} (hR_mon : R.Monic) (hR_sq : Squarefree R) (m : ℕ) :
    |((sqfMultiples K R m).card : ℝ) / (Fintype.card K : ℝ) ^ m -
        (1 - 1 / (Fintype.card K : ℝ)) *
          ∏ P ∈ primes R, (1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1))| ≤
      (3 : ℝ) ^ R.natDegree * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 2) := by
  have hS : ∀ P ∈ primes R, P.Monic ∧ Irreducible P := by
    intro P hP
    obtain ⟨hPi, hPm, _⟩ := (mem_primes hR_mon.ne_zero).mp hP
    exact ⟨hPm, hPi⟩
  have hblk : block (primes R) = R := squarefree_block hR_mon hR_sq
  have hmain := sqfMultiples_approx_block K (primes R) hS m
  rw [hblk] at hmain
  rw [← inv_sqrt_pow_eq_rpow Fintype.card_pos m]
  change |((sqfMultiples K R m).card : ℝ) / (Fintype.card K : ℝ) ^ m - sqfDensity K R| ≤ _
  refine le_trans hmain ?_
  gcongr
  · norm_num
  · exact card_primes_le_natDegree hR_mon

end SquarefreeCounting

/-! ## 第三部分：`Z`-粗糙无平方因子多项式计数上界（`CP20-Q4 §8` `b_e = O_q(1/Z)`） -/

section RoughSieve

variable {K : Type} [Field K] [Fintype K]

/-- `Z`-粗糙首一 `m` 次多项式集合（不含次数 `≤ Z` 的首一不可约因子）。 -/
def roughMonics (K : Type) [Field K] [Fintype K] (Z m : ℕ) : Finset K[X] :=
  (monics K m).filter (fun L => ∀ P : K[X], P.Monic → Irreducible P → P.natDegree ≤ Z → ¬ P ∣ L)

/-- `Z`-粗糙无平方因子首一 `m` 次多项式集合。 -/
def roughSqfMonics (K : Type) [Field K] [Fintype K] (Z m : ℕ) : Finset K[X] :=
  (sqfMonics K m).filter (fun L => ∀ P : K[X], P.Monic → Irreducible P → P.natDegree ≤ Z → ¬ P ∣ L)

omit [Fintype K] in
/-- 互素不可约乘积整除等价性：对素多项式集合 `A`，`(∀ P ∈ A, P ∣ L) ↔ block A ∣ L`。 -/
private lemma block_dvd_iff_forall_dvd {A : Finset K[X]}
    (hA : ∀ P ∈ A, P.Monic ∧ Irreducible P) (L : K[X]) :
    block A ∣ L ↔ ∀ P ∈ A, P ∣ L := by
  induction A using Finset.induction_on with
  | empty => simp [block]
  | @insert P S hPnot ih =>
    have hS : ∀ Q ∈ S, Q.Monic ∧ Irreducible Q :=
      fun Q hQ => hA Q (Finset.mem_insert_of_mem hQ)
    have hPm := (hA P (Finset.mem_insert_self P S)).1
    have hPi := (hA P (Finset.mem_insert_self P S)).2
    obtain ⟨hSm, _, hSpr⟩ := block_of_primes_props hS
    have hPndvd : ¬ P ∣ block S := by
      intro hdvd
      have hmem : P ∈ primes (block S) := (mem_primes hSm.ne_zero).mpr ⟨hPi, hPm, hdvd⟩
      rw [hSpr] at hmem
      exact hPnot hmem
    have hcop : IsCoprime P (block S) := isCoprime_of_irreducible_not_dvd hPi hPndvd
    unfold block
    rw [Finset.prod_insert hPnot]
    constructor
    · intro h Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQS
      · exact dvd_trans (dvd_mul_right Q _) h
      · exact (ih hS).mp (dvd_trans (dvd_mul_left _ P) h) Q hQS
    · intro hall
      have hPL : P ∣ L := hall P (Finset.mem_insert_self P S)
      have hSL : block S ∣ L := (ih hS).mpr (fun Q hQ => hall Q (Finset.mem_insert_of_mem hQ))
      exact hcop.mul_dvd hPL hSL

/-- 均匀首一多项式上可分离乘积的精确独立期望恒等式：
若 `U` 是互异首一不可约多项式集且 `weight U ≤ m`，则对任意 `a b : K[X] → ℝ`，
`∑_{L ∈ monics K m} (1 / q^m) * ∏_{P ∈ U} (if P ∣ L then a P else b P) = ∏_{P ∈ U} (p_P * a P + (1 - p_P) * b P)`。 -/
theorem uniform_monics_prod_expectation (K : Type) [Field K] [Fintype K]
    {U : Finset K[X]} {m : ℕ}
    (hU : ∀ P ∈ U, P.Monic ∧ Irreducible P) (hwt : weight U ≤ m)
    (a b : K[X] → ℝ) :
    ∑ L ∈ monics K m, (1 / (Fintype.card K : ℝ) ^ m) *
        (∏ P ∈ U, if P ∣ L then a P else b P) =
      ∏ P ∈ U, ((1 / (Fintype.card K : ℝ) ^ P.natDegree) * a P +
        (1 - 1 / (Fintype.card K : ℝ) ^ P.natDegree) * b P) := by
  set q := Fintype.card K
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q from Fintype.card_pos)
  let X : K[X] → K[X] → ℝ := fun P L => if P ∣ L then 1 else 0
  have hpoint : ∀ L : K[X],
      (∏ P ∈ U, if P ∣ L then a P else b P) =
        ∑ A ∈ U.powerset, (∏ P ∈ A, (a P - b P)) * (∏ P ∈ U \ A, b P) * (∏ P ∈ A, X P L) := by
    intro L
    have h1 : (∏ P ∈ U, if P ∣ L then a P else b P) =
        ∏ P ∈ U, ((a P - b P) * X P L + b P) := by
      refine Finset.prod_congr rfl fun P _ => ?_
      unfold X
      by_cases hd : P ∣ L <;> simp [hd]
    rw [h1, Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  have hA_exp : ∀ A ∈ U.powerset,
      ∑ L ∈ monics K m, (1 / (q : ℝ) ^ m) * (∏ P ∈ A, X P L) =
        ∏ P ∈ A, (1 / (q : ℝ) ^ P.natDegree) := by
    intro A hA
    have hAU : A ⊆ U := Finset.mem_powerset.mp hA
    have hA_pr : ∀ P ∈ A, P.Monic ∧ Irreducible P := fun P hP => hU P (hAU hP)
    have hAm : (block A).Monic := (block_of_primes_props hA_pr).1
    have hAd : (block A).natDegree = weight A := by
      unfold block weight
      exact natDegree_prod_of_monic A id (fun P hP => (hA_pr P hP).1)
    have hAwt : (block A).natDegree ≤ m := by
      rw [hAd]
      exact le_trans (Finset.sum_le_sum_of_subset hAU) hwt
    have hprod_ind : ∀ L : K[X], (∏ P ∈ A, X P L) = if block A ∣ L then (1 : ℝ) else 0 := by
      intro L
      by_cases hd : block A ∣ L
      · simp only [hd, ↓reduceIte]
        have hall := (block_dvd_iff_forall_dvd hA_pr L).mp hd
        refine Finset.prod_eq_one fun P hP => ?_
        simp [X, hall P hP]
      · simp only [hd, ↓reduceIte]
        have hnot : ¬ ∀ P ∈ A, P ∣ L := fun h => hd ((block_dvd_iff_forall_dvd hA_pr L).mpr h)
        push Not at hnot
        rcases hnot with ⟨P, hPA, hPnd⟩
        exact Finset.prod_eq_zero hPA (by simp [X, hPnd])
    simp_rw [hprod_ind]
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_multiples hAm hAwt, Nat.cast_pow]
    have hpow : (q : ℝ) ^ m = (q : ℝ) ^ (block A).natDegree * (q : ℝ) ^ (m - (block A).natDegree) := by
      rw [← pow_add, Nat.add_sub_of_le hAwt]
    have h1 : (1 / (q : ℝ) ^ m) * (q : ℝ) ^ (m - (block A).natDegree) =
        1 / (q : ℝ) ^ (block A).natDegree := by
      rw [hpow]
      have hne1 : (q : ℝ) ^ (block A).natDegree ≠ 0 := (pow_pos hq_pos _).ne'
      have hne2 : (q : ℝ) ^ (m - (block A).natDegree) ≠ 0 := (pow_pos hq_pos _).ne'
      field_simp [hne1, hne2]
    rw [h1, hAd, weight, ← Finset.prod_pow_eq_pow_sum, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun P _ => (one_div _).symm
  calc
    ∑ L ∈ monics K m, (1 / (q : ℝ) ^ m) * (∏ P ∈ U, if P ∣ L then a P else b P)
        = ∑ L ∈ monics K m, ∑ A ∈ U.powerset,
            (∏ P ∈ A, (a P - b P)) * (∏ P ∈ U \ A, b P) *
              ((1 / (q : ℝ) ^ m) * (∏ P ∈ A, X P L)) := by
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [hpoint L, Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => by ring
    _ = ∑ A ∈ U.powerset, (∏ P ∈ A, (a P - b P)) * (∏ P ∈ U \ A, b P) *
          (∑ L ∈ monics K m, (1 / (q : ℝ) ^ m) * (∏ P ∈ A, X P L)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun A _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ A ∈ U.powerset, (∏ P ∈ A, (a P - b P) * (1 / (q : ℝ) ^ P.natDegree)) *
          (∏ P ∈ U \ A, b P) := by
          refine Finset.sum_congr rfl fun A hA => ?_
          rw [hA_exp A hA, Finset.prod_mul_distrib]
          ring
    _ = ∏ P ∈ U, ((a P - b P) * (1 / (q : ℝ) ^ P.natDegree) + b P) :=
          (Finset.prod_add _ _ _).symm
    _ = ∏ P ∈ U, ((1 / (q : ℝ) ^ P.natDegree) * a P +
          (1 - 1 / (q : ℝ) ^ P.natDegree) * b P) := by
          refine Finset.prod_congr rfl fun P _ => by ring

/-- 均匀首一多项式空间上 `sieveZ` 的精确正交性（当 `weight R₁ + weight R₂ ≤ m` 时零误差成立）。 -/
theorem uniform_monics_exact_orthogonality (K : Type) [Field K] [Fintype K]
    {I R₁ R₂ : Finset K[X]} {m : ℕ}
    (hI : ∀ P ∈ I, P.Monic ∧ Irreducible P)
    (hR₁ : R₁ ⊆ I) (hR₂ : R₂ ⊆ I) (hwt : weight R₁ + weight R₂ ≤ m) :
    let X : K[X] → K[X] → ℝ := fun P L => if P ∣ L then 1 else 0
    let p : K[X] → ℝ := fun P => 1 / (Fintype.card K : ℝ) ^ P.natDegree
    ∑ L ∈ monics K m, (1 / (Fintype.card K : ℝ) ^ m) *
        (sieveZ X p R₁ L * sieveZ X p R₂ L) =
      if R₁ = R₂ then sieveV p R₁ else 0 := by
  intro X p
  set U := R₁ ∪ R₂
  have hU : ∀ P ∈ U, P.Monic ∧ Irreducible P := by
    intro P hP
    rcases Finset.mem_union.mp hP with h1 | h2
    · exact hI P (hR₁ h1)
    · exact hI P (hR₂ h2)
  have hU_wt : weight U ≤ m := by
    have hle : weight U ≤ weight R₁ + weight R₂ := by
      unfold weight U
      have h := Finset.sum_union_inter (s₁ := R₁) (s₂ := R₂) (f := Polynomial.natDegree)
      omega
    exact le_trans hle hwt
  let a : K[X] → ℝ := fun P =>
    (if P ∈ R₁ then 1 - p P else 1) * (if P ∈ R₂ then 1 - p P else 1)
  let b : K[X] → ℝ := fun P =>
    (if P ∈ R₁ then -p P else 1) * (if P ∈ R₂ then -p P else 1)
  have hrewrite : ∀ L : K[X],
      sieveZ X p R₁ L * sieveZ X p R₂ L = ∏ P ∈ U, if P ∣ L then a P else b P := by
    intro L
    have hZ₁ : sieveZ X p R₁ L =
        ∏ P ∈ U, if P ∣ L then (if P ∈ R₁ then 1 - p P else 1)
          else (if P ∈ R₁ then -p P else 1) := by
      unfold sieveZ X
      rw [← Finset.prod_sdiff (Finset.subset_union_left (s₁ := R₁) (s₂ := R₂))]
      have hone : (∏ P ∈ U \ R₁, if P ∣ L then (if P ∈ R₁ then 1 - p P else 1)
          else (if P ∈ R₁ then -p P else 1)) = 1 := by
        refine Finset.prod_eq_one fun P hP => ?_
        have hnot : P ∉ R₁ := (Finset.mem_sdiff.mp hP).2
        by_cases hd : P ∣ L <;> simp [hnot, hd]
      rw [hone, one_mul]
      refine Finset.prod_congr rfl fun P hP => ?_
      by_cases hd : P ∣ L <;> simp [hP, hd]
    have hZ₂ : sieveZ X p R₂ L =
        ∏ P ∈ U, if P ∣ L then (if P ∈ R₂ then 1 - p P else 1)
          else (if P ∈ R₂ then -p P else 1) := by
      unfold sieveZ X
      rw [← Finset.prod_sdiff (Finset.subset_union_right (s₁ := R₁) (s₂ := R₂))]
      have hone : (∏ P ∈ U \ R₂, if P ∣ L then (if P ∈ R₂ then 1 - p P else 1)
          else (if P ∈ R₂ then -p P else 1)) = 1 := by
        refine Finset.prod_eq_one fun P hP => ?_
        have hnot : P ∉ R₂ := (Finset.mem_sdiff.mp hP).2
        by_cases hd : P ∣ L <;> simp [hnot, hd]
      rw [hone, one_mul]
      refine Finset.prod_congr rfl fun P hP => ?_
      by_cases hd : P ∣ L <;> simp [hP, hd]
    rw [hZ₁, hZ₂, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun P _ => ?_
    by_cases hd : P ∣ L <;> simp [hd, a, b]
  simp_rw [hrewrite]
  rw [uniform_monics_prod_expectation K hU hU_wt a b]
  by_cases heq : R₁ = R₂
  · subst heq
    have hUeq : U = R₁ := Finset.union_idempotent R₁
    simp only [↓reduceIte, hUeq]
    unfold sieveV
    refine Finset.prod_congr rfl fun P hP => ?_
    simp only [a, b, p, hP, ↓reduceIte]
    ring
  · simp only [heq, ↓reduceIte]
    have hdiff : ∃ P ∈ U, (P ∈ R₁ ∧ P ∉ R₂) ∨ (P ∉ R₁ ∧ P ∈ R₂) := by
      by_contra hall
      push Not at hall
      apply heq
      ext P
      constructor
      · intro h1
        exact (hall P (Finset.mem_union_left R₂ h1)).1 h1
      · intro h2
        by_contra h1
        exact (hall P (Finset.mem_union_right R₁ h2)).2 h1 h2
    rcases hdiff with ⟨P, hPU, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · refine Finset.prod_eq_zero hPU ?_
      simp only [a, b, p, h1, h2, ↓reduceIte, mul_one]
      ring
    · refine Finset.prod_eq_zero hPU ?_
      simp only [a, b, p, h1, h2, ↓reduceIte, one_mul]
      ring

/-- **`Z`-粗糙首一多项式比例上界（`CP20-Q4 §8` 核心筛界）**：
对任意有限域 `K` 与满足 `2 * Z ≤ m` 的 `Z, m : ℕ`，
`|(roughMonics K Z m).card| / q^m ≤ 8 * exp(4) / (Z + 1)`。 -/
theorem rough_monics_proportion_le (K : Type) [Field K] [Fintype K] {Z m : ℕ}
    (hm : 2 * Z ≤ m) :
    ((roughMonics K Z m).card : ℝ) / (Fintype.card K : ℝ) ^ m ≤
      8 * Real.exp 4 / ((Z : ℝ) + 1) := by
  set q := Fintype.card K
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos hq_pos m
  by_cases hZ0 : Z = 0
  · subst hZ0
    have hcard_le : ((roughMonics K 0 m).card : ℝ) ≤ (q : ℝ) ^ m := by
      have hsub : (roughMonics K 0 m).card ≤ (monics K m).card := by
        unfold roughMonics
        exact Finset.card_le_card (Finset.filter_subset _ _)
      rw [card_monics] at hsub
      exact_mod_cast hsub
    have hfrac_le1 : ((roughMonics K 0 m).card : ℝ) / (q : ℝ) ^ m ≤ 1 :=
      (div_le_one hqm_pos).mpr hcard_le
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
    simp only [Nat.cast_zero, zero_add, div_one]
    linarith
  · have hZ_pos : 1 ≤ Z := Nat.pos_of_ne_zero hZ0
    set H := Z / 4
    set I := irreduciblesUpTo K H
    let X : K[X] → K[X] → ℝ := fun P L => if P ∣ L then 1 else 0
    let p : K[X] → ℝ := fun P => 1 / (q : ℝ) ^ P.natDegree
    let deg : K[X] → ℝ := fun P => (P.natDegree : ℝ)
    let D : Finset (Finset K[X]) := I.powerset.filter (fun R => ∑ P ∈ R, deg P ≤ (Z : ℝ))
    have hI_props : ∀ P ∈ I, P.Monic ∧ Irreducible P := by
      intro P hP
      have hm' := mem_irreduciblesUpTo.mp hP
      exact ⟨hm'.1, hm'.2.1⟩
    have hp_bounds : ∀ P ∈ I, 0 < p P ∧ p P < 1 := by
      intro P hP
      have hdeg1 : 1 ≤ P.natDegree := (mem_irreduciblesUpTo.mp hP).2.2.1
      have h2 : (2 : ℝ) ≤ (q : ℝ) ^ P.natDegree := two_le_pow_of_two_le hq hdeg1
      refine ⟨by unfold p; positivity, ?_⟩
      unfold p
      rw [div_lt_one (by linarith)]
      linarith
    have hD_sub : D ⊆ I.powerset := Finset.filter_subset _ _
    have hD_ne : D.Nonempty := by
      refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset I, ?_⟩⟩
      simp
    have horth : ∀ R₁ ∈ D, ∀ R₂ ∈ D,
        ∑ L ∈ monics K m, (1 / (q : ℝ) ^ m) * (sieveZ X p R₁ L * sieveZ X p R₂ L) =
          if R₁ = R₂ then sieveV p R₁ else 0 := by
      intro R₁ hR₁ R₂ hR₂
      have h1 := Finset.mem_filter.mp hR₁
      have h2 := Finset.mem_filter.mp hR₂
      have hR₁I : R₁ ⊆ I := Finset.mem_powerset.mp h1.1
      have hR₂I : R₂ ⊆ I := Finset.mem_powerset.mp h2.1
      have hwt1 : weight R₁ ≤ Z := by
        have h : ((weight R₁ : ℕ) : ℝ) ≤ (Z : ℝ) := by
          unfold weight
          push_cast
          exact h1.2
        exact_mod_cast h
      have hwt2 : weight R₂ ≤ Z := by
        have h : ((weight R₂ : ℕ) : ℝ) ≤ (Z : ℝ) := by
          unfold weight
          push_cast
          exact h2.2
        exact_mod_cast h
      exact uniform_monics_exact_orthogonality K hI_props hR₁I hR₂I (by omega)
    have hsieve := orthogonal_square_upper_sieve (S := monics K m)
      (μ := fun _ => 1 / (q : ℝ) ^ m) (μ_mod := fun _ => 1 / (q : ℝ) ^ m)
      (X := X) (p := p) (err := 0)
      hD_sub hD_ne hp_bounds (fun _ _ => by positivity)
      (fun R₁ hR₁ R₂ hR₂ => by convert horth R₁ hR₁ R₂ hR₂) (by simp)
    rw [add_zero] at hsieve
    have hexp_deg : ∑ P ∈ I, deg P * p P < (Z : ℝ) / 2 := by
      have hsum : ∑ P ∈ I, deg P * p P =
          ∑ h ∈ Finset.Icc 1 H, (h : ℝ) * (primePolyCount K h : ℝ) * (1 / (q : ℝ) ^ h) := by
        have h1 := sum_irreduciblesUpTo_by_deg K H (fun h => (h : ℝ) * (1 / (q : ℝ) ^ h))
        refine h1.trans (Finset.sum_congr rfl fun h _ => by ring)
      rw [hsum]
      have hleH := expected_degree_single_color_le K H
      have hH_le : (H : ℝ) ≤ (Z : ℝ) / 4 := by
        have h4 : 4 * H ≤ Z := Nat.mul_div_le Z 4
        have h4r : 4 * (H : ℝ) ≤ (Z : ℝ) := by exact_mod_cast h4
        linarith
      have hZ_real : (1 : ℝ) ≤ (Z : ℝ) := by exact_mod_cast hZ_pos
      linarith
    have hmarkov := (sieveB0_markov_truncation_half hp_bounds
      (fun _ _ => Nat.cast_nonneg _) hexp_deg).2
    have hrough_sub : roughMonics K Z m ⊆
        (monics K m).filter (fun L => ∀ P ∈ I, X P L = 0) := by
      intro L hL
      rw [roughMonics, Finset.mem_filter] at hL
      rw [Finset.mem_filter]
      refine ⟨hL.1, fun P hP => ?_⟩
      have hPm := mem_irreduciblesUpTo.mp hP
      have hdegZ : P.natDegree ≤ Z := le_trans hPm.2.2.2 (Nat.div_le_self Z 4)
      have hndvd : ¬ P ∣ L := hL.2 P hPm.1 hPm.2.1 hdegZ
      simp [X, hndvd]
    have hleft_le : ((roughMonics K Z m).card : ℝ) / (q : ℝ) ^ m ≤
        ∑ L ∈ monics K m, (1 / (q : ℝ) ^ m) * (if ∀ P ∈ I, X P L = 0 then (1 : ℝ) else 0) := by
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hrough_sub) hqm_pos.le
    have hEuler := euler_prod_single_color_le K H
    have hZ_H : ((Z : ℝ) + 1) ≤ 4 * ((H : ℝ) + 1) := by
      have hnat : Z + 1 ≤ 4 * (Z / 4 + 1) := by omega
      exact_mod_cast hnat
    have hH1_pos : (0 : ℝ) < (H : ℝ) + 1 := by positivity
    have hZ1_pos : (0 : ℝ) < (Z : ℝ) + 1 := by positivity
    have hratio : 1 / ((H : ℝ) + 1) ≤ 4 / ((Z : ℝ) + 1) := by
      rw [div_le_div_iff₀ hH1_pos hZ1_pos]
      linarith
    calc
      ((roughMonics K Z m).card : ℝ) / (q : ℝ) ^ m
          ≤ 1 / sieveB0 p D := le_trans hleft_le hsieve
      _ ≤ 2 * ∏ P ∈ I, (1 - p P) := hmarkov
      _ ≤ 2 * (Real.exp 4 / ((H : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hEuler (by norm_num)
      _ = 2 * Real.exp 4 * (1 / ((H : ℝ) + 1)) := by ring
      _ ≤ 2 * Real.exp 4 * (4 / ((Z : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 8 * Real.exp 4 / ((Z : ℝ) + 1) := by ring

/-- **`Z`-粗糙无平方因子多项式在全空间中的密度上界**：
对 `2 * Z ≤ m`，`|(roughSqfMonics K Z m).card| / q^m ≤ 8 * exp(4) / (Z + 1)`。 -/
theorem rough_sqfMonics_density_le (K : Type) [Field K] [Fintype K] {Z m : ℕ}
    (hm : 2 * Z ≤ m) :
    ((roughSqfMonics K Z m).card : ℝ) / (Fintype.card K : ℝ) ^ m ≤
      8 * Real.exp 4 / ((Z : ℝ) + 1) := by
  have hsub : roughSqfMonics K Z m ⊆ roughMonics K Z m := by
    intro L hL
    simp only [roughSqfMonics, roughMonics, sqfMonics, Finset.mem_filter] at hL ⊢
    exact ⟨hL.1.1, hL.2⟩
  have hqm_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ m := by
    have : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.card_pos (α := K))
    positivity
  calc
    ((roughSqfMonics K Z m).card : ℝ) / (Fintype.card K : ℝ) ^ m
        ≤ ((roughMonics K Z m).card : ℝ) / (Fintype.card K : ℝ) ^ m :=
          div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) hqm_pos.le
    _ ≤ 8 * Real.exp 4 / ((Z : ℝ) + 1) := rough_monics_proportion_le K hm

/-- **`Z`-粗糙无平方因子多项式在无平方因子集合中的比例上界（`CP20-Q4 §8`）**：
对 `2 * Z ≤ m`，`|(roughSqfMonics K Z m).card| / |(sqfMonics K m).card| ≤ 16 * exp(4) / (Z + 1)`。 -/
theorem rough_sqfMonics_proportion_le (K : Type) [Field K] [Fintype K] {Z m : ℕ}
    (hm : 2 * Z ≤ m) :
    ((roughSqfMonics K Z m).card : ℝ) / ((sqfMonics K m).card : ℝ) ≤
      16 * Real.exp 4 / ((Z : ℝ) + 1) := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.card_pos (α := K))
  have hqm_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ m := pow_pos hq_pos m
  have hhalf := half_pow_le_card_sqfMonics K m
  have hsqf_pos : (0 : ℝ) < ((sqfMonics K m).card : ℝ) := lt_of_lt_of_le (by positivity) hhalf
  calc
    ((roughSqfMonics K Z m).card : ℝ) / ((sqfMonics K m).card : ℝ)
        ≤ ((roughSqfMonics K Z m).card : ℝ) / ((Fintype.card K : ℝ) ^ m / 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hhalf
    _ = 2 * (((roughSqfMonics K Z m).card : ℝ) / (Fintype.card K : ℝ) ^ m) := by ring
    _ ≤ 2 * (8 * Real.exp 4 / ((Z : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (rough_sqfMonics_density_le K hm) (by norm_num)
    _ = 16 * Real.exp 4 / ((Z : ℝ) + 1) := by ring

/-- **`CP20-Q4 §8` `b_e = O_q(1/Z)` 精确上界（`rough_mobius_mean_bound`）**：
对任意有限域 `K` 与 `2 * Z ≤ m`，
`|(1 / q^m) * ∑_{V ∈ roughMonics K Z m} μ(V)| ≤ 8 * exp(4) / (Z + 1)`。 -/
theorem rough_mobius_mean_bound (K : Type) [Field K] [Fintype K] {Z m : ℕ}
    (hm : 2 * Z ≤ m) :
    |(1 / (Fintype.card K : ℝ) ^ m) * ∑ V ∈ roughMonics K Z m, (CP20.mobius V : ℝ)| ≤
      8 * Real.exp 4 / ((Z : ℝ) + 1) := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.card_pos (α := K))
  have hqm_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ m := pow_pos hq_pos m
  have hsum_eq : ∑ V ∈ roughMonics K Z m, (CP20.mobius V : ℝ) =
      ∑ V ∈ roughSqfMonics K Z m, (CP20.mobius V : ℝ) := by
    have hfilt : roughSqfMonics K Z m = (roughMonics K Z m).filter Squarefree := by
      ext V
      simp only [roughSqfMonics, roughMonics, sqfMonics, Finset.mem_filter]
      tauto
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun V _ => ?_
    by_cases hsq : Squarefree V
    · simp [hsq]
    · simp [hsq, CP20.mobius_of_not_squarefree hsq]
  have habs_le : |∑ V ∈ roughSqfMonics K Z m, (CP20.mobius V : ℝ)| ≤
      ((roughSqfMonics K Z m).card : ℝ) := by
    calc
      |∑ V ∈ roughSqfMonics K Z m, (CP20.mobius V : ℝ)|
          ≤ ∑ V ∈ roughSqfMonics K Z m, |(CP20.mobius V : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _V ∈ roughSqfMonics K Z m, (1 : ℝ) := by
            refine Finset.sum_le_sum fun V _ => ?_
            unfold CP20.mobius
            split_ifs <;> simp
      _ = ((roughSqfMonics K Z m).card : ℝ) := by simp
  rw [hsum_eq, abs_mul, abs_of_pos (one_div_pos.mpr hqm_pos)]
  calc
    (1 / (Fintype.card K : ℝ) ^ m) * |∑ V ∈ roughSqfMonics K Z m, (CP20.mobius V : ℝ)|
        ≤ (1 / (Fintype.card K : ℝ) ^ m) * ((roughSqfMonics K Z m).card : ℝ) :=
          mul_le_mul_of_nonneg_left habs_le (by positivity)
    _ = ((roughSqfMonics K Z m).card : ℝ) / (Fintype.card K : ℝ) ^ m := by ring
    _ ≤ 8 * Real.exp 4 / ((Z : ℝ) + 1) := rough_sqfMonics_density_le K hm

end RoughSieve

end BHQ4

-- 公理核验：仅允许标准 3 公理（propext, Classical.choice, Quot.sound）
#print axioms BHQ4.sum_divisors_mul_prime_count
#print axioms BHQ4.prime_poly_count_exact
#print axioms BHQ4.prime_poly_count_bounds
#print axioms BHQ4.prime_poly_count_bounds_real
#print axioms BHQ4.mertens_two_color_sum
#print axioms BHQ4.mertens_two_color_log_bound
#print axioms BHQ4.mertens_single_color_sum
#print axioms BHQ4.expected_degree_two_color_le
#print axioms BHQ4.expected_degree_single_color_le
#print axioms BHQ4.euler_prod_single_color_le
#print axioms BHQ4.exists_unique_sqf_mul_sq
#print axioms BHQ4.card_sqfMonics
#print axioms BHQ4.card_sqfMultiples_mul_prime_add
#print axioms BHQ4.card_sqfMultiples_approx
#print axioms BHQ4.uniform_monics_exact_orthogonality
#print axioms BHQ4.rough_monics_proportion_le
#print axioms BHQ4.rough_sqfMonics_density_le
#print axioms BHQ4.rough_sqfMonics_proportion_le
#print axioms BHQ4.rough_mobius_mean_bound
