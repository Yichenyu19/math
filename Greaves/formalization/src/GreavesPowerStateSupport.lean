import GreavesPowerStateEncode

/-! Deterministic retained support estimates. In particular a
h(t) ≤ D⁸ cutoff permits full deletion of its primes under the
prime-law D⁴ exception budget. -/

open Finset Finsupp
open scoped BigOperators

namespace GreavesPowerState

def primeRad (t : ℕ) : ℕ := ∏ p ∈ t.primeFactors, p

theorem h_primeFactors (t : ℕ) : (h t).primeFactors = t.primeFactors := by
  ext p
  change p ∈ (h t).factorization.support ↔ p ∈ t.factorization.support
  rw [Finsupp.mem_support_iff,Finsupp.mem_support_iff,factorization_h]
  by_cases hh : t.factorization p = 0
  · simp [liftedExponent,hh]
  · simp [liftedExponent,hh]

theorem primeRad_h_sq_dvd (t : ℕ) : (primeRad (h t))^2 ∣ h t := by
  unfold primeRad
  rw [h_primeFactors,pow_two,h]
  exact Nat.mul_dvd_mul (Nat.prod_primeFactors_dvd t) dvd_rfl

theorem exception_product_cap {D t : ℕ} (ht : t ≠ 0) (hcap : h t ≤ D^8) :
    primeRad (h t) ≤ D^4 := by
  have hs : (primeRad (h t))^2 ≤ (D^4)^2 := by
    calc
      _ ≤ h t := Nat.le_of_dvd (h_pos ht) (primeRad_h_sq_dvd t)
      _ ≤ D^8 := hcap
      _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by norm_num : (2:ℕ) ≠ 0)).mp hs

theorem state_primeFactors_le {D t : ℕ} (ht : t ∣ Q D) :
    (h t).primeFactors ⊆ Nat.primesLE D := by
  rw [h_primeFactors]
  exact (Nat.primeFactors_mono ht (Q_ne_zero D)).trans (Q_primeFactors_subset D)

theorem state_le_D_pow_omega {D t : ℕ} (hD : D ≠ 0) (ht : t ∣ Q D) :
    h t ≤ D^((h t).primeFactors.card) := by
  have ht₀ := ne_zero_of_dvd_ne_zero (Q_ne_zero D) ht
  rw [h_primeFactors,h_as_prime_power_product ht₀ (dvd_rfl : t ∣ t)]
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod fun p hp => by
    rw [← factorization_h]
    exact state_exponent_cap_of_dvd_Q hD ht (Nat.prime_of_mem_primeFactors hp)

#print axioms h_primeFactors
#print axioms exception_product_cap
#print axioms state_primeFactors_le
#print axioms state_le_D_pow_omega
end GreavesPowerState
