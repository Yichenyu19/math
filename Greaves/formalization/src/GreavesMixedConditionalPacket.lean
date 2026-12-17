import GreavesMixedDivisorArithmetic

/-! Actual conditional squarefree packets on primes not already
present in the squarefull state. -/

open Finset Finsupp
open scoped BigOperators Nat.Prime

namespace GreavesPowerState

def available (D t : ℕ) : Finset ℕ :=
  Nat.primesLE D \ (h t).primeFactors

def packetInteger (t : ℕ) (B : Finset ℕ) : ℕ :=
  h t * simpleProduct B

def simpleNeeded (d t : ℕ) : Finset ℕ :=
  simplePrimes d \ (h t).primeFactors

theorem packet_integer_dvd_iff {D d t : ℕ} (hd : d ≠ 0) (ht : t ≠ 0) {B : Finset ℕ}
    (hB : B ⊆ available D t) :
    d ∣ packetInteger t B ↔ higherPart d ∣ h t ∧ simpleNeeded d t ⊆ B := by
  have hp (p : ℕ) (hp : p ∈ B) : p.Prime := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp (hB hp)).1
  have hs := simpleProduct_ne_zero hp
  have hh := h_ne_zero ht
  have hdis (p : ℕ) (hp : p ∈ B) : (h t).factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp (hB hp)).2
  have hfac (p : ℕ) : (packetInteger t B).factorization p =
      (h t).factorization p + if p ∈ B then 1 else 0 := by
    unfold packetInteger
    rw [Nat.factorization_mul hh hs,Finsupp.add_apply,simpleProduct_factorization hp]
  have hPkt : packetInteger t B ≠ 0 := mul_ne_zero hh hs
  rw [← Nat.factorization_le_iff_dvd hd hPkt,
      ← Nat.factorization_le_iff_dvd (higherPart_ne_zero d) hh]
  constructor
  · intro hdvd
    refine ⟨fun p => ?_,fun p hp => ?_⟩
    · have hl := hdvd p
      rw [hfac] at hl
      rw [higherPart_factorization]
      split_ifs with hh'
      · by_cases hpB : p ∈ B
        · rw [hdis p hpB,if_pos hpB] at hl
          omega
        · rw [if_neg hpB,add_zero] at hl
          exact hl
      · exact Nat.zero_le _
    · have hn := Finset.mem_sdiff.mp hp
      have hzero : (h t).factorization p = 0 := Finsupp.notMem_support_iff.mp hn.2
      have hl := hdvd p
      rw [hfac,hzero,zero_add,mem_simplePrimes.mp hn.1] at hl
      by_contra hh'
      simp [hh'] at hl
  · rintro ⟨hs',hneed⟩ p
    rw [hfac]
    by_cases hh' : 2 ≤ d.factorization p
    · have hl := hs' p
      rw [higherPart_factorization,if_pos hh'] at hl
      exact hl.trans (Nat.le_add_right _ _)
    · by_cases hh1 : d.factorization p = 1
      · by_cases hh0 : (h t).factorization p = 0
        · have hm : p ∈ simpleNeeded d t := Finset.mem_sdiff.mpr
             ⟨mem_simplePrimes.mpr hh1,Finsupp.notMem_support_iff.mpr hh0⟩
          simp [hh0,hh1,hneed hm]
        · omega
      · omega

theorem simpleNeeded_available {D d t : ℕ} (hdD : d ≤ D) :
    simpleNeeded d t ⊆ available D t := by
  intro p hp
  have hp' := Finset.mem_sdiff.mp hp
  have hpd := (Finset.mem_filter.mp hp'.1).1
  exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_mem_primeFactors hpd).trans hdD,Nat.prime_of_mem_primeFactors hpd⟩,hp'.2⟩

theorem simpleNeeded_product_le {D d t : ℕ} (hd : d ≠ 0) (hdD : d ≤ D) :
    simpleProduct (simpleNeeded d t) ≤ D := by
  have he : simpleNeeded d t ⊆ d.primeFactors := Finset.sdiff_subset.trans (Finset.filter_subset _ _)
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hd)
    ((Finset.prod_dvd_prod_of_subset _ _ _ he).trans (Nat.prod_primeFactors_dvd d))).trans hdD

theorem square_hit_iff_primeFactor {t p : ℕ} (ht : t ≠ 0) (hp : p.Prime) :
    p^2 ∣ h t ↔ p ∈ (h t).primeFactors := by
  rw [hp.pow_dvd_iff_le_factorization (h_ne_zero ht)]
  constructor
  · intro hdvd
    exact Finsupp.mem_support_iff.mpr (show (GreavesPowerState.h t).factorization p ≠ 0 by omega)
  · exact (squarefull_h ht).2 p

theorem square_hit_le_sqrt {D t p : ℕ} (hD : D ≠ 0) (ht : t ∣ Q D) (hp : p.Prime)
    (hhit : p^2 ∣ h t) : p ≤ Nat.sqrt D :=
  Nat.le_sqrt'.mpr (state_prime_power_cap hD ht hp hhit)

theorem conditionalTheta_needed_product {D d t : ℕ} (hD : D ≠ 0) (ht : t ∣ Q D) :
    (∏ p ∈ simpleNeeded d t, conditionalTheta D p) =
      (∏ p ∈ simplePrimes d, conditionalTheta D p) *
      ∏ p ∈ (simplePrimes d).filter (fun p => p ≤ Nat.sqrt D),
        (1 + if p^2 ∣ h t then (p:ℝ) else 0) := by
  have ht₀ := ne_zero_of_dvd_ne_zero (Q_ne_zero D) ht
  unfold simpleNeeded
  have he : simplePrimes d \ (h t).primeFactors =
      (simplePrimes d).filter (fun p => p ∉ (h t).primeFactors) := by ext; simp
  rw [he,Finset.prod_filter,Finset.prod_filter,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := simple_primes_prime hp
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast hprime.pos
  by_cases hh : p^2 ∣ h t
  · have hm := (square_hit_iff_primeFactor ht₀ hprime).mp hh
    have hs := square_hit_le_sqrt hD ht hprime hh
    simp only [hh,hs,hm,not_true_eq_false,if_false,if_true,conditionalTheta]
    field_simp
    ring
  · have hm := mt (square_hit_iff_primeFactor ht₀ hprime).mpr hh
    simp [hh,hm]

#print axioms packet_integer_dvd_iff
#print axioms simpleNeeded_product_le
#print axioms conditionalTheta_needed_product
end GreavesPowerState
