import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-! Transfer from the deterministic codegree bound to the long-divisor count
for the product of a finite set of actual prime labels. -/

namespace GreavesLabels

open Finset
open scoped BigOperators

private lemma prime_product_squarefree (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (hS p hp).squarefree)
  simp only [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq

/-- A long divisor of an augmented squarefree row must use a free label
and at least one other label, both from its own fixed prime factor set. -/
theorem long_divisor_uses_free_pair (S free : Finset ℕ) (X d : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ X)
    (hbase : (∏ p ∈ S \ free, p) ≤ X) (hd : X < d)
    (h : d ∣ ∏ p ∈ S, p) :
    ∃ p ∈ d.primeFactors, ∃ q ∈ d.primeFactors,
      p ∈ free ∧ p ≠ q ∧ d.primeFactors ⊆ S := by
  classical
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hSq := prime_product_squarefree S hSp
  have hdsq := hSq.squarefree_of_dvd h
  have hsub : d.primeFactors ⊆ S := by
    simpa [Nat.primeFactors_prod hSp] using Nat.primeFactors_mono h hSq.ne_zero
  have hfree : ∃ p ∈ d.primeFactors, p ∈ free := by
    by_contra! hn
    have hsb : d.primeFactors ⊆ S \ free :=
      fun p hp => mem_sdiff.mpr ⟨hsub hp, hn p hp⟩
    have hdvd : d ∣ ∏ p ∈ S \ free, p := by
      rw [← Nat.prod_primeFactors_of_squarefree hdsq]
      exact prod_dvd_prod_of_subset _ _ _ hsb
    have hpos : 0 < ∏ p ∈ S \ free, p :=
      Nat.pos_of_ne_zero (prime_product_squarefree (S \ free)
        (fun p hp => hSp p (mem_sdiff.mp hp).1)).ne_zero
    exact (not_le_of_gt hd) ((Nat.le_of_dvd hpos hdvd).trans hbase)
  obtain ⟨p, hp, hf⟩ := hfree
  have hother : ∃ q ∈ d.primeFactors, p ≠ q := by
    by_contra! hn
    have he : d.primeFactors = {p} := by
      ext q
      exact ⟨fun hq => mem_singleton.mpr (hn q hq).symm,
        fun hq => (mem_singleton.mp hq).symm ▸ hp⟩
    have hdp : d = p := by
      calc
        d = ∏ a ∈ d.primeFactors, a := (Nat.prod_primeFactors_of_squarefree hdsq).symm
        _ = p := by simp [he]
    exact (not_le_of_gt hd) (hdp.symm ▸ (hS p (hsub hp)).2)
  obtain ⟨q, hq, hpq⟩ := hother
  exact ⟨p, hp, q, hq, hf, hpq, hsub⟩

/-- Maximum free-label codegree one implies at most one occurrence of
every fixed long modulus among the newly labeled rows at this threshold.
This is the precise local improvement to the O_t(1) bound in R37. -/
theorem long_divisor_at_most_one {ι : Type*} [Fintype ι] (A : ι → Finset ℕ)
    (free : Finset ℕ) (X : ℕ)
    (hA : ∀ i p, p ∈ A i → p.Prime ∧ p ≤ X)
    (hbase : ∀ i, (∏ p ∈ A i \ free, p) ≤ X)
    (hcodeg : ∀ i j p q, p ≠ q → (p ∈ free ∨ q ∈ free) →
      p ∈ A i → q ∈ A i → p ∈ A j → q ∈ A j → i = j)
    (d : ℕ) (hd : X < d) :
    ((univ : Finset ι).filter fun i => d ∣ ∏ p ∈ A i, p).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro i hi j hj
  have hdi := (mem_filter.mp hi).2
  have hdj := (mem_filter.mp hj).2
  obtain ⟨p, hp, q, hq, hf, hpq, his⟩ :=
    long_divisor_uses_free_pair (A i) free X d (hA i) (hbase i) hd hdi
  have hJ : ∀ p ∈ A j, Nat.Prime p := fun p hp => (hA j p hp).1
  have hsub : d.primeFactors ⊆ A j := by
    simpa [Nat.primeFactors_prod hJ] using
      Nat.primeFactors_mono hdj (prime_product_squarefree (A j) hJ).ne_zero
  exact hcodeg i j p q hpq (Or.inl hf) (his hp) (his hq) (hsub hp) (hsub hq)

#print axioms long_divisor_uses_free_pair
#print axioms long_divisor_at_most_one

/-- Short divisors either see just the original base or are a single free prime.
The separation hypothesis is precisely that any free prime multiplied with
any other label is already larger than the threshold. -/
theorem short_divisor_hit_iff (S free : Finset ℕ) (X d : ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hfree : ∀ p ∈ free, Nat.Prime p)
    (hsep : ∀ p ∈ S, p ∈ free → ∀ q ∈ S, p ≠ q → X < p * q)
    (hdX : d ≤ X) :
    (d ∣ ∏ p ∈ S, p) ↔
      if d ∈ free then d ∈ S else d ∣ ∏ p ∈ S \ free, p := by
  classical
  have hs := prime_product_squarefree S hS
  by_cases hd : d ∈ free
  · rw [ite_eq_left hd]
    refine ⟨fun h => ?_, fun h => dvd_prod_of_mem id h⟩
    have hh : d ∈ (∏ p ∈ S, p).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hfree d hd, h, hs.ne_zero⟩
    simpa [Nat.primeFactors_prod hS] using hh
  · rw [ite_eq_right hd]
    refine ⟨fun hh => ?_, fun hh => hh.trans (prod_dvd_prod_of_subset _ _ _ sdiff_subset)⟩
    have hds := hs.squarefree_of_dvd hh
    have hsub : d.primeFactors ⊆ S := by
      simpa [Nat.primeFactors_prod hS] using Nat.primeFactors_mono hh hs.ne_zero
    have hsf : d.primeFactors ⊆ S \ free := by
      intro p hp
      refine mem_sdiff.mpr ⟨hsub hp, ?_⟩
      intro hpf
      have hu : ∀ q ∈ d.primeFactors, p = q := by
        intro q hq
        by_contra hpq
        have hPQ : ({p,q} : Finset ℕ) ⊆ d.primeFactors := by
          intro r hr
          simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl|rfl <;> assumption
        have hdvdPQ : p*q ∣ d := by
          have h := prod_dvd_prod_of_subset _ _ id hPQ
          simpa [Nat.prod_primeFactors_of_squarefree hds, prod_insert, hpq] using h
        exact (not_le_of_gt (hsep p (hsub hp) hpf q (hsub hq) hpq))
          ((Nat.le_of_dvd (Nat.pos_of_ne_zero hds.ne_zero) hdvdPQ).trans hdX)
      have he : d.primeFactors = {p} := by
        ext q
        exact ⟨fun h => mem_singleton.mpr (hu q h).symm, fun h => (mem_singleton.mp h).symm ▸ hp⟩
      have hd' : d = p := by
        calc
          d = ∏ q ∈ d.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hds).symm
          _ = p := by simp [he]
      exact hd (hd'.symm ▸ hpf)
    rw [← Nat.prod_primeFactors_of_squarefree hds]
    exact prod_dvd_prod_of_subset _ _ _ hsf

#print axioms short_divisor_hit_iff

end GreavesLabels

#print axioms GreavesLabels.prime_product_squarefree
