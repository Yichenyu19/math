import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Prime-exponent parametrization of squarefull states. -/

open Finset
open scoped BigOperators

namespace GreavesPowerState

def liftedExponent (e : ℕ) : ℕ := if e = 0 then 0 else e+1

def h (t : ℕ) : ℕ := t * ∏ p ∈ t.primeFactors, p

theorem h_ne_zero {t : ℕ} (ht : t ≠ 0) : h t ≠ 0 :=
  mul_ne_zero ht (Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem h_pos {t : ℕ} (ht : t ≠ 0) : 0 < h t := Nat.pos_of_ne_zero (h_ne_zero ht)

theorem factorization_prime_power_product (S : Finset ℕ) (f : ℕ → ℕ) (p : ℕ)
    (hS : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q ^ f q).factorization p = if p ∈ S then f p else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hS q hq).ne_zero)]
  have he (q : ℕ) (hq : q ∈ S) : (q^f q).factorization p = if q=p then f q else 0 := by
    by_cases h : q = p
    · subst q; rw [if_pos rfl,Nat.factorization_pow_self (hS p hq)]
    · rw [if_neg h,Nat.factorization_pow,Finsupp.smul_apply,Nat.Prime.factorization (hS q hq)]
      simp [Finsupp.single_apply,h]
  rw [Finset.sum_congr rfl he,Finset.sum_ite_eq']

theorem factorization_h (t p : ℕ) : (h t).factorization p = liftedExponent (t.factorization p) := by
  by_cases ht : t = 0
  · simp [ht,h,liftedExponent]
  have hR : (∏ q ∈ t.primeFactors, q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  unfold h
  rw [Nat.factorization_mul ht hR,Finsupp.add_apply]
  have hr := factorization_prime_power_product t.primeFactors (fun _ => 1) p
    (fun q hq => Nat.prime_of_mem_primeFactors hq)
  simp only [pow_one] at hr
  rw [hr]
  change t.factorization p + (if p ∈ t.factorization.support then 1 else 0) = liftedExponent (t.factorization p)
  simp only [Finsupp.mem_support_iff,liftedExponent]
  split_ifs <;> omega

theorem liftedExponent_le_iff {a b : ℕ} : liftedExponent a ≤ liftedExponent b ↔ a ≤ b := by
  unfold liftedExponent
  split_ifs <;> omega

theorem h_dvd_h_iff {u t : ℕ} (hu : u ≠ 0) (ht : t ≠ 0) : h u ∣ h t ↔ u ∣ t := by
  rw [← Nat.factorization_le_iff_dvd (h_ne_zero hu) (h_ne_zero ht),← Nat.factorization_le_iff_dvd hu ht]
  simp only [Finsupp.le_def,factorization_h,liftedExponent_le_iff]

theorem h_injective_of_ne_zero {u t : ℕ} (hu : u ≠ 0) (ht : t ≠ 0) (he : h u = h t) : u = t :=
  Nat.dvd_antisymm ((h_dvd_h_iff hu ht).mp (he ▸ dvd_rfl)) ((h_dvd_h_iff ht hu).mp (he ▸ dvd_rfl))

theorem h_as_prime_power_product {t Q : ℕ} (hQ : Q ≠ 0) (ht : t ∣ Q) :
    h t = ∏ p ∈ Q.primeFactors, p ^ (liftedExponent (t.factorization p)) := by
  have ht₀ : t ≠ 0 := fun h => hQ (by simpa [h] using ht)
  have hR : (∏ p ∈ Q.primeFactors, p ^ (liftedExponent (t.factorization p))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  apply Nat.eq_of_factorization_eq (h_ne_zero ht₀) hR
  intro p
  rw [factorization_h,factorization_prime_power_product _ _ _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
  by_cases hp : p ∈ Q.primeFactors
  · simp [hp]
  · have hfQ : Q.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    have hf := (Nat.factorization_le_iff_dvd ht₀ hQ).mpr ht p
    simp [hp,liftedExponent,show t.factorization p = 0 by omega]

#print axioms factorization_h
#print axioms h_dvd_h_iff
#print axioms h_as_prime_power_product
end GreavesPowerState
