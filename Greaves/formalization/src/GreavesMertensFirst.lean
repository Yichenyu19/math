import GreavesPrimeSquareTail
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic

/-!
# Elementary Mertens bounds on actual primes

This uses no prime number theorem. The factorial valuation is trapped
between floor(n/p) and floor(n/(p-1)), then Chebyshev controls the
rounding error. This is also sufficient for all fixed rough bands.
-/

open Finset Real Filter
open scoped BigOperators Nat.Prime Topology

namespace GreavesMertens

/-- The real-cutoff version of the logarithmically weighted prime sum. -/
noncomputable def logPrimeSum (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, log (p : ℝ) / (p : ℝ)

private theorem div_le_factorization_factorial {p n : ℕ} (hp : p.Prime) :
    n / p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.le_succ (Nat.log p n)) : Nat.log p n < Nat.log p n + 2)]
  have h := Finset.single_le_sum (s := Finset.Ico 1 (Nat.log p n + 2))
    (f := fun i => n/p^i) (fun i _ => Nat.zero_le _) (a := 1)
    (by simp)
  simpa only [pow_one] using h

private theorem primeFactors_factorial_eq (n : ℕ) : n.factorial.primeFactors = Nat.primesLE n := by
  ext p
  rw [Nat.mem_primeFactors_of_ne_zero (Nat.factorial_ne_zero n), Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.dvd_factorial.mp h.2,h.1⟩,
    fun h => ⟨h.2,h.2.dvd_factorial.mpr h.1⟩⟩

theorem log_factorial_eq_sum_primes (n : ℕ) :
    log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (n.factorial.factorization p : ℝ) * log (p : ℝ) := by
  rw [← primeFactors_factorial_eq]
  have hp := Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero n)
  conv_lhs =>
    rw [hp, Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [log_prod]
  · simp_rw [log_pow]
  · exact fun p hp' => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp').ne_zero)

theorem log_factorial_simple_bounds {n : ℕ} (hn : 0 < n) :
    (n : ℝ)*log n - n ≤ log (n.factorial : ℝ) ∧
      log (n.factorial : ℝ) ≤ (n : ℝ)*log n := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnF : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  constructor
  · have he := Real.pow_div_factorial_le_exp (n : ℝ) hnR.le n
    have ht := log_le_log (div_pos (pow_pos hnR _) hnF) he
    rw [log_exp, log_div (pow_ne_zero _ hnR.ne') hnF.ne', log_pow] at ht
    linarith only [ht]
  · have he : (n.factorial : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast n.factorial_le_pow
    simpa only [log_pow] using log_le_log hnF he

private theorem real_div_lt_nat_div_add_one {n p : ℕ} (hp : 0 < p) :
    (n : ℝ)/(p : ℝ) < ((n/p : ℕ) : ℝ)+1 := by
  have hd := Nat.div_add_mod n p
  have hr := Nat.mod_lt n hp
  have hd' : (p : ℝ) * ((n/p : ℕ) : ℝ) + ((n%p : ℕ) : ℝ) = n := by exact_mod_cast hd
  have hr' : ((n%p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hr
  apply (div_lt_iff₀ (Nat.cast_pos.mpr hp)).mpr
  linarith only [hd',hr']

private theorem upper_mertens_first_nat {n : ℕ} (hn : 0 < n) :
    logPrimeSum (n : ℝ) ≤ log n + log 4 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hθ := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at hθ
  have hfac := (log_factorial_simple_bounds hn).2
  have hterm :
      (n : ℝ) * logPrimeSum n ≤ log (n.factorial : ℝ) +
        ∑ p ∈ Nat.primesLE n, log (p : ℝ) := by
    rw [log_factorial_eq_sum_primes, logPrimeSum, Nat.floor_natCast, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hP := Nat.prime_of_mem_primesLE hp
    have hd := (real_div_lt_nat_div_add_one (n := n) hP.pos).le.trans
      (add_le_add (Nat.cast_le.mpr (div_le_factorization_factorial (n := n) hP)) (show (1:ℝ) ≤ 1 by rfl))
    have hm := mul_le_mul_of_nonneg_right hd (log_natCast_nonneg p)
    calc
      _ = ((n : ℝ)/(p : ℝ))*log p := by ring
      _ ≤ ((n.factorial.factorization p : ℝ)+1)*log p := hm
      _ = _ := by ring
  have ht : (n : ℝ)*logPrimeSum n ≤ (n : ℝ)*(log n+log 4) := by
    linarith only [hterm,hθ,hfac]
  exact (mul_le_mul_iff_right₀ hnR).mp ht

private theorem log_factorial_upper_pred (n : ℕ) :
    log (n.factorial : ℝ) ≤
      (n : ℝ) * ∑ p ∈ Nat.primesLE n, log (p : ℝ) / ((p : ℝ)-1) := by
  rw [log_factorial_eq_sum_primes, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hP := Nat.prime_of_mem_primesLE hp
  have h1 : 1 ≤ p := hP.one_lt.le
  have hh :=
    (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred hP n) :
      (n.factorial.factorization p : ℝ) ≤ ((n/(p-1) : ℕ) : ℝ))
  have hd := hh.trans (Nat.cast_div_le (α := ℝ) (m := n) (n := p-1))
  rw [Nat.cast_sub h1, Nat.cast_one] at hd
  have he := mul_le_mul_of_nonneg_right hd (log_natCast_nonneg p)
  calc
    _ ≤ ((n : ℝ) / ((p : ℝ)-1)) * log p := he
    _ = _ := by ring

theorem log_prime_pred_sub_le (n : ℕ) :
    (∑ p ∈ Nat.primesLE n, log (p : ℝ)/((p : ℝ)-1)) -
      ∑ p ∈ Nat.primesLE n, log (p : ℝ)/(p : ℝ) ≤ 4*log 4 := by
  have hSq := prime_log_sq_tail (Nat.primesLE n) (w := (2:ℝ))
    (by norm_num) (fun p hp => Nat.prime_of_mem_primesLE hp)
    (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le)
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ Nat.primesLE n, 2 * (log (p : ℝ)/(p : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro p hp
      have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
      have hp₀ : (0 : ℝ) < p := by linarith
      have hp₁ : (0 : ℝ) < (p : ℝ)-1 := by linarith
      have hh : 1 / ((p : ℝ)-1) - 1/(p : ℝ) ≤ 2 / (p : ℝ)^2 := by
        field_simp [hp₀.ne', hp₁.ne']
        nlinarith only [hp₂, mul_nonneg hp₀.le (show 0 ≤ (p : ℝ)-2 by linarith)]
      have hmul := mul_le_mul_of_nonneg_left hh (log_natCast_nonneg p)
      calc
        _ = log (p : ℝ) * (1 / ((p : ℝ)-1) - 1/(p : ℝ)) := by ring
        _ ≤ log (p : ℝ) * (2 / (p : ℝ)^2) := hmul
        _ = _ := by ring
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [hSq]

/-- Mertens' first estimate for integer cutoffs, with explicit constants. -/
theorem mertens_first_nat {n : ℕ} (hn : 0 < n) :
    log n - (1+4*log 4) ≤ logPrimeSum (n : ℝ) ∧
    logPrimeSum (n : ℝ) ≤ log n + log 4 := by
  refine ⟨?_,upper_mertens_first_nat hn⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hh := (log_factorial_simple_bounds hn).1.trans (log_factorial_upper_pred n)
  have hg : log n - 1 ≤ ∑ p ∈ Nat.primesLE n, log (p : ℝ)/((p : ℝ)-1) := by
    apply (mul_le_mul_iff_right₀ hnR).mp
    linarith only [hh]
  rw [logPrimeSum,Nat.floor_natCast]
  linarith only [hg,log_prime_pred_sub_le n]

noncomputable def mertensConstant : ℝ := 1 + 4*log 4 + log 2

/-- Strong enough to drive both the rough bands and the full Mertens
reciprocal estimate. Uniform in all real cutoffs x≥2. -/
theorem mertens_first {x : ℝ} (hx : 2 ≤ x) :
    |logPrimeSum x - log x| ≤ mertensConstant := by
  let n := Nat.floor x
  have hx0 : 0 ≤ x := by linarith
  have hn : (1 : ℕ) ≤ n := Nat.le_floor (by simp; linarith)
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := zero_lt_one.trans_le hnR
  have h₁ := Nat.floor_le hx0
  have h₂ : x ≤ 2*(n : ℝ) := by
    have hh : x < (n : ℝ)+1 := Nat.lt_floor_add_one x
    linarith
  have hlog₁ : log (n : ℝ) ≤ log x := log_le_log hnp h₁
  have hlog₂ : log x ≤ log 2 + log (n : ℝ) := by
    have hh := log_le_log (show 0 < x by linarith) h₂
    rwa [log_mul (by norm_num) hnp.ne'] at hh
  have hnpos : 0 < n := hn
  have hm₁ := (mertens_first_nat hnpos).1
  have hm₂ := (mertens_first_nat hnpos).2
  rw [logPrimeSum,Nat.floor_natCast] at hm₁ hm₂
  change |((∑ p ∈ Nat.primesLE n, log (p : ℝ)/(p : ℝ)) - log x)| ≤ _
  rw [abs_le]
  unfold mertensConstant
  constructor <;> linarith only [hm₁,hm₂,hlog₁,hlog₂, log_nonneg (show (1:ℝ) ≤ 2 by norm_num),
    log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]

#print axioms log_factorial_eq_sum_primes
#print axioms log_factorial_simple_bounds
#print axioms log_prime_pred_sub_le
#print axioms mertens_first_nat
#print axioms mertens_first

end GreavesMertens


#print axioms GreavesMertens.div_le_factorization_factorial

#print axioms GreavesMertens.primeFactors_factorial_eq

#print axioms GreavesMertens.real_div_lt_nat_div_add_one

#print axioms GreavesMertens.upper_mertens_first_nat

#print axioms GreavesMertens.log_factorial_upper_pred
