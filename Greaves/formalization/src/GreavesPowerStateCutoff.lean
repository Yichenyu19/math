import GreavesPowerStateProbability
import GreavesMertensProduct
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt

/-! Actual state cap Q(D) and the elementary uniform Euler reserve. -/

open Finset Finsupp Real
open scoped BigOperators Nat.Prime

namespace GreavesPowerState

def Q (D : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE (Nat.sqrt D), p^(Nat.log p D-1)

theorem Q_ne_zero (D : ℕ) : Q D ≠ 0 := by
  unfold Q
  exact Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero

theorem Q_factorization (D p : ℕ) :
    (Q D).factorization p = if p ∈ Nat.primesLE (Nat.sqrt D) then Nat.log p D-1 else 0 :=
  factorization_prime_power_product _ _ _ (fun _ h => Nat.prime_of_mem_primesLE h)

theorem Q_primeFactors_subset (D : ℕ) :
    (Q D).primeFactors ⊆ Nat.primesLE D := by
  intro p hp
  have hfp : (Q D).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  by_cases hP : p ∈ Nat.primesLE (Nat.sqrt D)
  · obtain ⟨hpD,hprime⟩ := Nat.mem_primesLE.mp hP
    exact Nat.mem_primesLE.mpr ⟨hpD.trans (Nat.sqrt_le_self _),hprime⟩
  · exact (hfp (by simp [Q_factorization,hP])).elim

theorem state_exponent_cap_of_dvd_Q {D t p : ℕ} (hD : D ≠ 0) (ht : t ∣ Q D) (hp : p.Prime) :
    p^((h t).factorization p) ≤ D := by
  have ht₀ := ne_zero_of_dvd_ne_zero (Q_ne_zero D) ht
  have hle := (Nat.factorization_le_iff_dvd ht₀ (Q_ne_zero D)).mpr ht p
  rw [factorization_h]
  by_cases hzero : t.factorization p = 0
  · simpa [hzero,liftedExponent] using (show 1 ≤ D by omega)
  · have hpS : p ∈ Nat.primesLE (Nat.sqrt D) := by
      by_contra hh
      rw [Q_factorization,if_neg hh] at hle
      exact hzero (Nat.eq_zero_of_le_zero hle)
    rw [Q_factorization,if_pos hpS] at hle
    have hstep : liftedExponent (t.factorization p) ≤ Nat.log p D := by
      unfold liftedExponent
      rw [if_neg hzero]
      omega
    exact (Nat.pow_le_pow_right hp.pos hstep).trans (Nat.pow_log_le_self p hD)

theorem state_prime_power_cap {D t p k : ℕ} (hD : D ≠ 0) (ht : t ∣ Q D) (hp : p.Prime)
    (hpk : p^k ∣ h t) : p^k ≤ D := by
  have ht₀ := ne_zero_of_dvd_ne_zero (Q_ne_zero D) ht
  exact (Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization (h_ne_zero ht₀)).mp hpk)).trans
    (state_exponent_cap_of_dvd_Q hD ht hp)

theorem dvd_Q_of_state_exponent_cap {D t : ℕ} (hD : D ≠ 0) (ht : t ≠ 0)
    (hcap : ∀ p, p.Prime → p^((h t).factorization p) ≤ D) : t ∣ Q D := by
  apply (Nat.factorization_le_iff_dvd ht (Q_ne_zero D)).mp
  intro p
  by_cases hzero : t.factorization p = 0
  · simp [hzero]
  · have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hzero)
    have hc := hcap p hp
    rw [factorization_h,liftedExponent,if_neg hzero] at hc
    have hs : p ≤ Nat.sqrt D :=
      Nat.le_sqrt'.mpr ((Nat.pow_le_pow_right hp.pos (show 2 ≤ t.factorization p+1 by omega)).trans hc)
    have hS : p ∈ Nat.primesLE (Nat.sqrt D) := Nat.mem_primesLE.mpr ⟨hs,hp⟩
    have hl := (Nat.le_log_iff_pow_le hp.one_lt hD).mpr hc
    rw [Q_factorization,if_pos hS]
    omega

noncomputable def reserveConstant : ℝ :=
  Real.exp (-(GreavesMertens.reciprocalConstant + 2*((2*Real.log 4)/Real.log 2)))

theorem reserveConstant_pos : 0 < reserveConstant := Real.exp_pos _

theorem euler_reserve_lower {D : ℕ} (hD : 2 ≤ D) :
    reserveConstant / Real.log (D:ℝ) ≤ residueReserve (Q D) := by
  have hD' : (2:ℝ) ≤ D := by exact_mod_cast hD
  refine (GreavesMertens.smallPrimeProduct_mertens hD').1.trans ?_
  unfold GreavesMertens.smallPrimeProduct GreavesMertens.primeProduct residueReserve
  rw [Nat.floor_natCast]
  have hs := Q_primeFactors_subset D
  apply Finset.prod_le_prod_of_subset_of_le_one₀ hs
  · intro p hp
    have hP := Nat.prime_of_mem_primesLE hp
    have hp' : 0 < (p:ℝ) := by exact_mod_cast hP.pos
    have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hP.pos
    exact sub_nonneg.mpr ((div_le_one hp').mpr hp1)
  · intro p _ _
    exact sub_le_self _ (by positivity)

theorem state_probability_uniform_reserve {D t : ℕ} (hD : 2 ≤ D) (ht : t ∣ Q D) :
    reserveConstant / ((h t:ℝ) * Real.log (D:ℝ)) ≤ W (Q D) t := by
  have hh : (1/(h t:ℝ)) * (reserveConstant / Real.log (D:ℝ)) =
      reserveConstant / ((h t:ℝ) * Real.log (D:ℝ)) := by ring
  rw [← hh]
  exact (mul_le_mul_of_nonneg_left (euler_reserve_lower hD) (by positivity)).trans
    (prob_lower (Q_ne_zero D) ht)

#print axioms Q_primeFactors_subset
#print axioms state_prime_power_cap
#print axioms dvd_Q_of_state_exponent_cap
#print axioms state_probability_uniform_reserve
end GreavesPowerState
