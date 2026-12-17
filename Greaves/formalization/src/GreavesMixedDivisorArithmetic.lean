import GreavesPowerStateMixedMoments

/-! The canonical squarefull/squarefree split of an actual modulus. -/

open Finset Finsupp
open scoped BigOperators Nat.Prime

namespace GreavesPowerState

def simplePrimes (d : ℕ) : Finset ℕ :=
  d.primeFactors.filter (fun p => d.factorization p = 1)

def higherPart (d : ℕ) : ℕ :=
  ∏ p ∈ d.primeFactors, p^(if 2 ≤ d.factorization p then d.factorization p else 0)

def simpleProduct (R : Finset ℕ) : ℕ := ∏ p ∈ R, p

def mixedTest (d : ℕ) (T : Finset ℕ) : ℕ :=
  higherPart d * ∏ p ∈ T, p^2

theorem mem_simplePrimes {d p : ℕ} : p ∈ simplePrimes d ↔ d.factorization p = 1 := by
  rw [simplePrimes,Finset.mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨Finsupp.mem_support_iff.mpr (show d.factorization p ≠ 0 by simp [h]),h⟩⟩

theorem simple_primes_prime {d p : ℕ} (hp : p ∈ simplePrimes d) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

theorem higherPart_ne_zero (d : ℕ) : higherPart d ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem higherPart_factorization (d p : ℕ) :
    (higherPart d).factorization p = if 2 ≤ d.factorization p then d.factorization p else 0 := by
  unfold higherPart
  rw [factorization_prime_power_product _ _ _ (fun _ hp => Nat.prime_of_mem_primeFactors hp)]
  by_cases hp : p ∈ d.primeFactors
  · rw [if_pos hp]
  · have hh : d.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hp,hh]

theorem simpleProduct_ne_zero {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) : simpleProduct R ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => (hR p hp).ne_zero

theorem simpleProduct_factorization {R : Finset ℕ} (hR : ∀ p ∈ R, p.Prime) (p : ℕ) :
    (simpleProduct R).factorization p = if p ∈ R then 1 else 0 := by
  simpa only [simpleProduct,pow_one] using factorization_prime_power_product R (fun _ => 1) p hR

theorem d_eq_higher_mul_simple {d : ℕ} (hd : d ≠ 0) :
    d = higherPart d * simpleProduct (simplePrimes d) := by
  have hp := simpleProduct_ne_zero (R:=simplePrimes d) (fun _ h => simple_primes_prime h)
  apply Nat.eq_of_factorization_eq hd (mul_ne_zero (higherPart_ne_zero d) hp)
  intro p
  rw [Nat.factorization_mul (higherPart_ne_zero d) hp,Finsupp.add_apply,
    higherPart_factorization,simpleProduct_factorization (fun _ h => simple_primes_prime h)]
  simp only [mem_simplePrimes]
  split_ifs <;> omega

theorem mixedTest_ne_zero {d : ℕ} {T : Finset ℕ} (hT : T ⊆ simplePrimes d) :
    mixedTest d T ≠ 0 :=
  mul_ne_zero (higherPart_ne_zero d)
    (Finset.prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (simple_primes_prime (hT hp)).ne_zero)

theorem mixedTest_factorization {d : ℕ} {T : Finset ℕ} (hT : T ⊆ simplePrimes d) (p : ℕ) :
    (mixedTest d T).factorization p = ((higherPart d).factorization p + if p ∈ T then 2 else 0) := by
  unfold mixedTest
  rw [Nat.factorization_mul (higherPart_ne_zero d)
    (Finset.prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (simple_primes_prime (hT hp)).ne_zero),
    Finsupp.add_apply,factorization_prime_power_product _ _ _ (fun _ hp => simple_primes_prime (hT hp))]

theorem mixedTest_squarefull {d : ℕ} {T : Finset ℕ} (hT : T ⊆ simplePrimes d) :
    squarefull (mixedTest d T) := by
  refine ⟨mixedTest_ne_zero hT,?_⟩
  intro p hp
  have hh : (mixedTest d T).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rw [mixedTest_factorization hT,higherPart_factorization] at hh ⊢
  split_ifs at hh ⊢ <;> omega

theorem mixedTest_dvd_d_sq {d : ℕ} (hd : d ≠ 0) {T : Finset ℕ} (hT : T ⊆ simplePrimes d) :
    mixedTest d T ∣ d^2 := by
  apply (Nat.factorization_le_iff_dvd (mixedTest_ne_zero hT) (pow_ne_zero _ hd)).mp
  intro p
  rw [mixedTest_factorization hT,higherPart_factorization,Nat.factorization_pow,Finsupp.smul_apply]
  by_cases hp : p ∈ T
  · have he := mem_simplePrimes.mp (hT hp)
    simp [he,hp]
  · rw [if_neg hp]
    simp only [add_zero,nsmul_eq_mul]
    split_ifs <;> omega

theorem mixedTest_prime_powers_cap {D d : ℕ} (hD : 0 < D) (hd : d ≠ 0) (hdD : d ≤ D)
    {T : Finset ℕ} (hT : T ⊆ (simplePrimes d).filter (fun p => p ≤ Nat.sqrt D)) :
    ∀ p, p.Prime → p^((mixedTest d T).factorization p) ≤ D := by
  have hsub : T ⊆ simplePrimes d := hT.trans (Finset.filter_subset _ _)
  intro p hp
  rw [mixedTest_factorization hsub,higherPart_factorization]
  by_cases hh : p ∈ T
  · have he := mem_simplePrimes.mp (hsub hh)
    have hpow := Nat.le_sqrt'.mp (Finset.mem_filter.mp (hT hh)).2
    simpa [he,hh] using hpow
  · rw [if_neg hh,add_zero]
    split_ifs
    · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hd)
        ((hp.pow_dvd_iff_le_factorization hd).mpr le_rfl)).trans hdD
    · simpa using (show 1 ≤ D by omega)

theorem mixedTest_dvd_iff {d H : ℕ} (hH : H ≠ 0) {T : Finset ℕ}
    (hT : T ⊆ simplePrimes d) :
    mixedTest d T ∣ H ↔ higherPart d ∣ H ∧ ∀ p ∈ T, p^2 ∣ H := by
  rw [← Nat.factorization_le_iff_dvd (mixedTest_ne_zero hT) hH,
    ← Nat.factorization_le_iff_dvd (higherPart_ne_zero d) hH]
  constructor
  · intro h
    refine ⟨fun p => ?_,fun p hp => ?_⟩
    · have hh := h p
      rw [mixedTest_factorization hT] at hh
      exact (Nat.le_add_right _ _).trans hh
    · rw [(simple_primes_prime (hT hp)).pow_dvd_iff_le_factorization hH]
      have hh := h p
      rw [mixedTest_factorization hT,if_pos hp] at hh
      omega
  · rintro ⟨h₁,h₂⟩ p
    rw [mixedTest_factorization hT]
    by_cases hp : p ∈ T
    · have he := mem_simplePrimes.mp (hT hp)
      rw [higherPart_factorization,he,if_pos hp]
      simpa using ((simple_primes_prime (hT hp)).pow_dvd_iff_le_factorization hH).mp (h₂ p hp)
    · simpa only [if_neg hp,add_zero] using h₁ p

#print axioms d_eq_higher_mul_simple
#print axioms mixedTest_squarefull
#print axioms mixedTest_dvd_d_sq
#print axioms mixedTest_prime_powers_cap
#print axioms mixedTest_dvd_iff
end GreavesPowerState
