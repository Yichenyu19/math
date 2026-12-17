import GreavesPowerStateCutoff

/-! Every positive squarefull test with prime powers capped at D
has a unique genuine exponent state dividing Q(D). -/

open Finset Finsupp
open scoped BigOperators

namespace GreavesPowerState

def squarefull (d : ℕ) : Prop :=
  d ≠ 0 ∧ ∀ p ∈ d.primeFactors, 2 ≤ d.factorization p

def encodeSquarefull (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, p^(d.factorization p-1)

theorem encodeSquarefull_ne_zero (d : ℕ) : encodeSquarefull d ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem squarefull_h {t : ℕ} (ht : t ≠ 0) : squarefull (h t) := by
  refine ⟨h_ne_zero ht,?_⟩
  intro p hp
  have hp' : (h t).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [factorization_h,liftedExponent] at hp' ⊢
  split_ifs at hp' ⊢ <;> omega

theorem h_encodeSquarefull {d : ℕ} (hd : squarefull d) : h (encodeSquarefull d) = d := by
  apply Nat.eq_of_factorization_eq (h_ne_zero (encodeSquarefull_ne_zero d)) hd.1
  intro p
  rw [factorization_h]
  unfold encodeSquarefull
  rw [factorization_prime_power_product _ _ _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
  by_cases hp : p ∈ d.primeFactors
  · rw [if_pos hp,liftedExponent]
    have hf := hd.2 p hp
    split_ifs <;> omega
  · rw [if_neg hp,Finsupp.notMem_support_iff.mp hp]
    rfl

theorem squarefull_cap_state_exists {D d : ℕ} (hD : D ≠ 0) (hd : squarefull d)
    (hcap : ∀ p, p.Prime → p^(d.factorization p) ≤ D) :
    ∃! t : ℕ, t ∣ Q D ∧ h t = d := by
  let t := encodeSquarefull d
  have ht := h_encodeSquarefull hd
  have htD : t ∣ Q D := dvd_Q_of_state_exponent_cap hD (encodeSquarefull_ne_zero d)
    (fun p hp => by rw [ht]; exact hcap p hp)
  exact ⟨t,⟨htD,ht⟩,fun u hu =>
    h_injective_of_ne_zero (ne_zero_of_dvd_ne_zero (Q_ne_zero D) hu.1)
        (encodeSquarefull_ne_zero d) (hu.2.trans ht.symm)⟩

theorem squarefull_test_moment {D d : ℕ} (hD : D ≠ 0) (hd : squarefull d)
    (hcap : ∀ p, p.Prime → p^(d.factorization p) ≤ D) :
    (∑ t ∈ (Q D).divisors.filter (fun t => d ∣ h t), W (Q D) t) = 1/(d:ℝ) := by
  obtain ⟨u,⟨hu,hud⟩,_⟩ := squarefull_cap_state_exists hD hd hcap
  have hu₀ := ne_zero_of_dvd_ne_zero (Q_ne_zero D) hu
  have hs : (Q D).divisors.filter (fun t => d ∣ h t) = (Q D).divisors.filter (fun t => u ∣ t) := by
    ext t
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨ht,hht⟩
      rw [← hud] at hht
      exact ⟨ht,(h_dvd_h_iff hu₀ (ne_zero_of_dvd_ne_zero (Q_ne_zero D) (Nat.dvd_of_mem_divisors ht))).mp hht⟩
    · rintro ⟨ht,hut⟩
      rw [← hud]
      exact ⟨ht,(h_dvd_h_iff hu₀ (ne_zero_of_dvd_ne_zero (Q_ne_zero D) (Nat.dvd_of_mem_divisors ht))).mpr hut⟩
  rw [hs,prob_divisibility_moment (Q_ne_zero D) hu,hud]

#print axioms h_encodeSquarefull
#print axioms squarefull_cap_state_exists
#print axioms squarefull_test_moment
end GreavesPowerState
