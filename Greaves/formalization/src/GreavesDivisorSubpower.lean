import GreavesDyadicTwoOrder
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Field.GeomSum

namespace GreavesFinite

open Finset Filter
open scoped BigOperators

/-- A geometric sum bounds the linear exponent multiplicity uniformly. -/
private theorem exponent_count_le_geom (t : ℝ) (ht : 1 < t) (a : ℕ) :
    (↑(a + 1) : ℝ) ≤ (t / (t - 1)) * t ^ a := by
  have h0 : 0 < t - 1 := by linarith
  calc
    _ = ∑ _i ∈ Finset.range (a+1), (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ Finset.range (a+1), t^i :=
      Finset.sum_le_sum (fun i _ => one_le_pow₀ ht.le)
    _ = (t^(a+1)-1)/(t-1) := geom_sum_eq ht.ne' _
    _ ≤ (t^(a+1))/(t-1) :=
      div_le_div_of_nonneg_right (sub_le_self _ (by norm_num)) h0.le
    _ = _ := by rw [pow_succ']; ring

/-- A completely uniform power-saving bound on the number of divisors.
    Only finitely many small primes receive the geometric-series constant. -/
theorem divisor_card_subpower {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
      (q.divisors.card : ℝ) ≤ C * (q : ℝ)^ε := by
  classical
  let t : ℝ := (2 : ℝ)^ε
  have ht : 1 < t := Real.one_lt_rpow (by norm_num) hε
  let D := t / (t - 1)
  have hD1 : 1 ≤ D := by
    dsimp [D]
    apply (le_div_iff₀ (by linarith)).2
    linarith
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hε).eventually (eventually_ge_atTop (2 : ℝ)))
  obtain ⟨K, hK⟩ := exists_nat_ge T
  have hDpos : 0 < D := by linarith
  refine ⟨D^K, pow_pos hDpos _, ?_⟩
  intro q hq
  let S := q.primeFactors
  let k (p : ℕ) := q.factorization p
  let f (p : ℕ) : ℝ := ((p : ℝ)^k p)^ε
  let g (p : ℕ) : ℝ := if p < K then D else 1
  have hBase : ∀ (p a : ℕ), ((p : ℝ)^ε)^a = ((p : ℝ)^a)^ε := by
    intro p a
    have hp : (0 : ℝ) ≤ p := by positivity
    rw [← Real.rpow_natCast ((p : ℝ)^ε) a, ← Real.rpow_mul hp ε (a : ℝ),
      ← Real.rpow_natCast (p : ℝ) a, ← Real.rpow_mul hp (a : ℝ) ε, mul_comm ε]
  have hLocal : ∀ p ∈ S, (↑(k p + 1) : ℝ) ≤ g p * f p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hpPow : t ≤ (p : ℝ)^ε := Real.rpow_le_rpow (by norm_num) hp2 hε.le
    by_cases hsmall : p < K
    · have hh := exponent_count_le_geom t ht (k p)
      calc
        _ ≤ D * t ^ k p := hh
        _ ≤ D * ((p : ℝ) ^ ε) ^ k p :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hpPow _) (by linarith)
        _ = _ := by simp [g, hsmall, f, hBase]
    · have hLarge : T ≤ (p : ℝ) := hK.trans (by exact_mod_cast Nat.le_of_not_gt hsmall)
      have h2pow : (2 : ℝ) ≤ (p : ℝ)^ε := hT p hLarge
      have h2 : (↑(k p + 1) : ℝ) ≤ (2 : ℝ)^k p := by
        exact_mod_cast (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := k p)))
      calc
        _ ≤ (2 : ℝ)^k p := h2
        _ ≤ ((p : ℝ)^ε)^k p := pow_le_pow_left₀ (by norm_num) h2pow _
        _ = _ := by simp [g, hsmall, f, hBase]
  have hG : (∏ p ∈ S, g p) ≤ D^K := by
    simp only [g]
    rw [Finset.prod_ite, Finset.prod_const]
    simp only [Finset.prod_const_one, mul_one]
    apply pow_right_mono₀ hD1
    have hSub : S.filter (fun p => p < K) ⊆ Finset.range K :=
      fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hSub
  have hF : (∏ p ∈ S, f p) = (q : ℝ)^ε := by
    dsimp [f]
    rw [Real.finsetProd_rpow]
    · congr 1
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hq.ne').symm
    · intros
      positivity
  calc
    _ = ∏ p ∈ S, (↑(k p + 1) : ℝ) := by
      exact_mod_cast Nat.card_divisors hq.ne'
    _ ≤ ∏ p ∈ S, g p * f p := Finset.prod_le_prod₀ (fun _ _ => by positivity) hLocal
    _ = (∏ p ∈ S, g p) * ∏ p ∈ S, f p := Finset.prod_mul_distrib
    _ ≤ _ := by rw [hF]; exact mul_le_mul_of_nonneg_right hG (by positivity)

#print axioms divisor_card_subpower

/-- A direct logarithmic telescoping bound, avoiding any additional
    imported analytic number theory. -/
theorem recip_nat_harmonic_le_log (M : ℕ) (hM : 0 < M) :
    (∑ q ∈ Finset.Icc 1 M, (1 : ℝ) / (q : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => norm_num
  | succ M hM ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, Nat.cast_one]
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hMp : (0 : ℝ) < (M : ℝ)+1 := by linarith
    have hLog := Real.log_le_sub_one_of_pos (div_pos hM' hMp)
    rw [Real.log_div hM'.ne' hMp.ne'] at hLog
    have he : (M : ℝ) / ((M : ℝ) + 1) - 1 = -(1 / ((M : ℝ) + 1)) := by field_simp; ring
    rw [he] at hLog
    linarith

/-- For fixed n the reciprocal-LCM weighted divisor-power sum is
    subpolynomial, uniformly for all sufficiently large cutoffs. -/
theorem divisor_power_harmonic_subpower (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T C : ℝ, 0 < C ∧ ∀ M : ℕ, T ≤ (M : ℝ) →
      (∑ q ∈ Finset.Icc 1 M, (q.divisors.card : ℝ)^n / (q : ℝ)) ≤ C * (M : ℝ)^ε := by
  let η := ε / (2 * ((n : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C, hC, hDiv⟩ := divisor_card_subpower hη
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop (show 0 < ε/2 by positivity)).bound (show 0 < (1 : ℝ) by norm_num))
  refine ⟨max 1 T, 2 * C^n, by positivity, ?_⟩
  intro M hM
  have hM1 : (1 : ℝ) ≤ M := (le_max_left ..).trans hM
  have hMT : T ≤ (M : ℝ) := (le_max_right ..).trans hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hMnat : 0 < M := by exact_mod_cast hMpos
  have hMhalf : (1 : ℝ) ≤ (M : ℝ) ^ (ε / 2) :=
    Real.one_le_rpow hM1 (by positivity)
  have hLog := hT M hMT
  rw [Real.norm_of_nonneg (Real.log_nonneg hM1),
    Real.norm_of_nonneg (Real.rpow_nonneg hMpos.le _), one_mul] at hLog
  have hHarmonic : (∑ q ∈ Finset.Icc 1 M, (1 : ℝ) / (q : ℝ)) ≤ 2 * (M : ℝ) ^ (ε / 2) := by
    have hh := recip_nat_harmonic_le_log M hMnat
    linarith
  have hEtaExp : η * n ≤ ε/2 := calc
    _ ≤ η * ((n : ℝ)+1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
    _ = _ := by dsimp [η]; field_simp
  have hTerm : ∀ q ∈ Finset.Icc 1 M, (q.divisors.card : ℝ)^n / (q : ℝ) ≤
      (C^n * (M : ℝ) ^ (ε / 2)) * ((1 : ℝ) / (q : ℝ)) := by
    intro q hq
    obtain ⟨hq1, hqM⟩ := Finset.mem_Icc.mp hq
    have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqP : (0 : ℝ) < q := by linarith
    have hqMR : (q : ℝ) ≤ M := by exact_mod_cast hqM
    have hh := pow_le_pow_left₀ (show (0 : ℝ) ≤ q.divisors.card by positivity)
      (hDiv q hq1) n
    rw [mul_pow, ← Real.rpow_natCast ((q : ℝ)^η) n, ← Real.rpow_mul hqP.le] at hh
    have hp : (q : ℝ) ^ (η*(n : ℝ)) ≤ (M : ℝ) ^ (ε/2) :=
      (Real.rpow_le_rpow_of_exponent_le hq1R hEtaExp).trans
        (Real.rpow_le_rpow hqP.le hqMR (by positivity))
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right
      (hh.trans (mul_le_mul_of_nonneg_left hp (by positivity))) hqP.le
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 M, (C^n * (M : ℝ) ^ (ε / 2)) * ((1 : ℝ) / (q : ℝ)) :=
      Finset.sum_le_sum hTerm
    _ = (C^n * (M : ℝ) ^ (ε / 2)) * (∑ q ∈ Finset.Icc 1 M, (1 : ℝ) / (q : ℝ)) := by
      rw [Finset.mul_sum]
    _ ≤ (C^n * (M : ℝ) ^ (ε / 2)) * (2 * (M : ℝ)^(ε/2)) :=
      mul_le_mul_of_nonneg_left hHarmonic (by positivity)
    _ = _ := by
      calc
        _ = (2 * C^n) * ((M : ℝ)^(ε/2) * (M : ℝ)^(ε/2)) := by ring
        _ = _ := by rw [← Real.rpow_add hMpos]; congr 2; ring

#print axioms recip_nat_harmonic_le_log
#print axioms divisor_power_harmonic_subpower

end GreavesFinite

#print axioms GreavesFinite.exponent_count_le_geom
