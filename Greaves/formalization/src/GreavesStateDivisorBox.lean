import GreavesPowerState

/-! The upper divisibility interval of positive Q is exactly a
Cartesian box of prime exponents. -/

open Finset Finsupp
open scoped BigOperators

namespace GreavesPowerState

def stateOf (Q : ℕ) (z : Q.primeFactors → ℕ) : ℕ :=
  ∏ p : Q.primeFactors, p.val ^ z p

theorem stateOf_ne_zero (Q : ℕ) (z : Q.primeFactors → ℕ) : stateOf Q z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.property).ne_zero

theorem stateOf_factorization (Q : ℕ) (z : Q.primeFactors → ℕ) (p : ℕ) :
    (stateOf Q z).factorization p = if hp : p ∈ Q.primeFactors then z ⟨p,hp⟩ else 0 := by
  classical
  let f (q : ℕ) := if hq : q ∈ Q.primeFactors then z ⟨q,hq⟩ else 0
  have he : stateOf Q z = ∏ q ∈ Q.primeFactors, q ^ f q := by
    unfold stateOf
    rw [← Finset.prod_coe_sort Q.primeFactors (fun q => q ^ f q)]
    exact Finset.prod_congr rfl fun q _ => by simp only [f,dif_pos q.property]
  rw [he,factorization_prime_power_product _ _ _ (fun _ hq => Nat.prime_of_mem_primeFactors hq)]
  split_ifs with hp
  · simp only [f,dif_pos hp]
  · rfl

theorem stateOf_injective (Q : ℕ) : Function.Injective (stateOf Q) := by
  intro a b h
  funext p
  have hp := congrArg (fun n : ℕ => n.factorization p.val) h
  simpa only [stateOf_factorization,dif_pos p.property] using hp

theorem stateOf_self_of_dvd {Q t : ℕ} (hQ : Q ≠ 0) (ht : t ∣ Q) :
    stateOf Q (fun p => t.factorization p.val) = t := by
  have ht₀ := ne_zero_of_dvd_ne_zero hQ ht
  apply Nat.eq_of_factorization_eq (stateOf_ne_zero Q _) ht₀
  intro p
  rw [stateOf_factorization]
  split_ifs with hp
  · rfl
  · have hQp : Q.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    exact (Nat.eq_zero_of_le_zero ((Nat.factorization_le_iff_dvd ht₀ hQ).mpr ht p |>.trans (le_of_eq hQp))).symm

def divisorExponentBox (Q u : ℕ) : Finset (Q.primeFactors → ℕ) :=
  Fintype.piFinset (fun p : Q.primeFactors => Finset.Icc (u.factorization p.val) (Q.factorization p.val))

theorem mem_divisorExponentBox {Q u : ℕ} {z : Q.primeFactors → ℕ} :
    z ∈ divisorExponentBox Q u ↔ ∀ p, u.factorization p.val ≤ z p ∧ z p ≤ Q.factorization p.val := by
  simp [divisorExponentBox,Fintype.mem_piFinset]

theorem divisorBox_image {Q u : ℕ} (hQ : Q ≠ 0) (hu : u ∣ Q) :
    (divisorExponentBox Q u).image (stateOf Q) = Q.divisors.filter (fun t => u ∣ t) := by
  have hu₀ := ne_zero_of_dvd_ne_zero hQ hu
  ext t
  rw [Finset.mem_image,Finset.mem_filter,Nat.mem_divisors]
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hz' := mem_divisorExponentBox.mp hz
    refine ⟨⟨?_,hQ⟩,?_⟩
    · apply (Nat.factorization_le_iff_dvd (stateOf_ne_zero Q z) hQ).mp
      intro p
      by_cases hp : p ∈ Q.primeFactors
      · simpa only [stateOf_factorization,dif_pos hp] using (hz' ⟨p,hp⟩).2
      · simp only [stateOf_factorization,dif_neg hp,Nat.zero_le]
    · apply (Nat.factorization_le_iff_dvd hu₀ (stateOf_ne_zero Q z)).mp
      intro p
      by_cases hp : p ∈ Q.primeFactors
      · simpa only [stateOf_factorization,dif_pos hp] using (hz' ⟨p,hp⟩).1
      · have hQp : Q.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        simpa only [stateOf_factorization,dif_neg hp,hQp] using
          (Nat.factorization_le_iff_dvd hu₀ hQ).mpr hu p
  · rintro ⟨⟨ht,_⟩,hut⟩
    have ht₀ := ne_zero_of_dvd_ne_zero hQ ht
    refine ⟨fun p => t.factorization p.val,mem_divisorExponentBox.mpr (fun p => ⟨?_,?_⟩),stateOf_self_of_dvd hQ ht⟩
    · exact (Nat.factorization_le_iff_dvd hu₀ ht₀).mpr hut p.val
    · exact (Nat.factorization_le_iff_dvd ht₀ hQ).mpr ht p.val

#print axioms stateOf_injective
#print axioms divisorBox_image
end GreavesPowerState
