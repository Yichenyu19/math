import GreavesReconstruction
import GreavesLongDivisors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

/-! Concrete finite rough-modulus geometry behind the reserve partition.
These lemmas do not use the packet law. -/

namespace GreavesReserves

open Finset
open scoped BigOperators

def Rough (P : Finset ℕ) (d : ℕ) : Prop := Squarefree d ∧ d.primeFactors ⊆ P

noncomputable def lowerRough (P free : Finset ℕ) (Dst : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 Dst).filter (Rough (P \ free))

noncomputable def topRough (P : Finset ℕ) (Dst X : ℕ) : Finset ℕ := by
  classical
  exact (Ioc Dst X).filter (Rough P)

theorem mem_lowerRough {P free : Finset ℕ} {Dst d : ℕ} :
    d ∈ lowerRough P free Dst ↔ 0 < d ∧ d ≤ Dst ∧ Rough (P \ free) d := by
  classical simp [lowerRough, and_assoc, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

theorem mem_topRough {P : Finset ℕ} {Dst X d : ℕ} :
    d ∈ topRough P Dst X ↔ Dst < d ∧ d ≤ X ∧ Rough P d := by
  classical simp [topRough, and_assoc]

/-- The actual selected lower family is a divisor-closed finite set; it
contains 1 and no free divisors. These are derived, not additional inputs. -/
theorem lower_geometry (P free : Finset ℕ) (Dst : ℕ) (hDst : 1 ≤ Dst) :
    GreavesRounding.DivisorClosed (lowerRough P free Dst) ∧
      1 ∈ lowerRough P free Dst ∧
      (∀ d ∈ lowerRough P free Dst, 0 < d ∧ d ≤ Dst) ∧
      (∀ p ∈ free, p.Prime → ∀ d ∈ lowerRough P free Dst, ¬ p ∣ d) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn e h
    obtain ⟨hn0, hnD, hsq, hsubset⟩ := mem_lowerRough.mp hn
    have heSq := hsq.squarefree_of_dvd h
    exact mem_lowerRough.mpr ⟨Nat.pos_of_ne_zero heSq.ne_zero,
      (Nat.le_of_dvd hn0 h).trans hnD, heSq, (Nat.primeFactors_mono h hsq.ne_zero).trans hsubset⟩
  · exact mem_lowerRough.mpr ⟨by decide, hDst, by simp [Rough]⟩
  · intro d hd
    have h := mem_lowerRough.mp hd
    exact ⟨h.1, h.2.1⟩
  · intro p hp hp' d hd hpd
    obtain ⟨hd0, _, _, hsubset⟩ := mem_lowerRough.mp hd
    exact (mem_sdiff.mp (hsubset (Nat.mem_primeFactors.mpr ⟨hp', hpd, hd0.ne'⟩))).2 hp

/-- If a short squarefree rough modulus contains a free prime, that prime
is the entire modulus. -/
theorem rough_with_free_is_prime (P free : Finset ℕ) {X d p : ℕ}
    (hs : ∀ p ∈ free, ∀ q ∈ P, p ≠ q → X < p*q)
    (hdX : d ≤ X) (hd : Rough P d) (hpF : p ∈ free) (hpd : p ∈ d.primeFactors) :
    d = p := by
  classical
  have h (q : ℕ) (hq : q ∈ d.primeFactors) : p = q := by
    by_contra hn
    have hsub : ({p,q} : Finset ℕ) ⊆ d.primeFactors := by
      intro n hn'
      simp only [mem_insert, mem_singleton] at hn'
      rcases hn' with rfl|rfl <;> assumption
    have hdiv : p*q ∣ d := by
      simpa [Nat.prod_primeFactors_of_squarefree hd.1, prod_insert, hn] using
        Finset.prod_dvd_prod_of_subset _ _ id hsub
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hd.1.ne_zero) hdiv
    exact (not_le_of_gt (hs p hpF q (hd.2 hq) hn)) (hle.trans hdX)
  have he : d.primeFactors = {p} := by
    ext q
    exact ⟨fun hq => mem_singleton.mpr (h q hq).symm, fun hq => (mem_singleton.mp hq).symm ▸ hpd⟩
  calc
    d = ∏ q ∈ d.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hd.1).symm
    _ = p := by simp [he]

/-- The top band is an antichain under divisibility because multiplying a
top-band divisor by any rough prime would already exceed X. -/
theorem top_antichain (P : Finset ℕ) (Dst X : ℕ)
    (hgap : ∀ p ∈ P, X ≤ Dst*p) :
    ∀ d ∈ topRough P Dst X, ∀ r ∈ topRough P Dst X, d ∣ r → r = d := by
  classical
  intro d hd r hr hdiv
  obtain ⟨hdL, _, _⟩ := mem_topRough.mp hd
  obtain ⟨_, hrX, hrsq, hrsub⟩ := mem_topRough.mp hr
  obtain ⟨k, hk⟩ := hdiv
  by_cases he : k = 1
  · simpa [he] using hk
  · obtain ⟨p, hp, hpk⟩ := Nat.exists_prime_and_dvd he
    have hpr : p ∣ r := hk.symm ▸ (hpk.trans (dvd_mul_left k d))
    have hpP := hrsub (Nat.mem_primeFactors.mpr ⟨hp, hpr, hrsq.ne_zero⟩)
    have hdiv' : d*p ∣ r := hk.symm ▸ Nat.mul_dvd_mul_left d hpk
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hrsq.ne_zero) hdiv'
    have hlt := Nat.mul_lt_mul_of_pos_right hdL hp.pos
    exact False.elim ((not_le_of_gt hlt) (hle.trans (hrX.trans (hgap p hpP))))

/-- One concrete package of the short-modulus partition, the top band geometry,
and free exclusion needed by the reserve bridge. -/
theorem rough_partition_geometry (P free : Finset ℕ) (Dst X : ℕ)
    (hfree : ∀ p ∈ free, p.Prime ∧ p ≤ Dst)
    (hsep : ∀ p ∈ free, ∀ q ∈ P, p ≠ q → X < p*q)
    (hgap : ∀ p ∈ P, X ≤ Dst*p) :
    (∀ p ∈ free, ∀ r ∈ topRough P Dst X, ¬ p ∣ r) ∧
    (∀ d ∈ topRough P Dst X, ∀ r ∈ topRough P Dst X, d ∣ r → r = d) ∧
    ∀ d, d ≤ X → Rough P d → d ∈ lowerRough P free Dst ∨ d ∈ topRough P Dst X ∨ d ∈ free := by
  classical
  refine ⟨?_, top_antichain P Dst X hgap, ?_⟩
  · intro p hp r hr hpr
    obtain ⟨hrL, hrX, hrsq, hrP⟩ := mem_topRough.mp hr
    have hpd := Nat.mem_primeFactors.mpr ⟨(hfree p hp).1, hpr, hrsq.ne_zero⟩
    have he := rough_with_free_is_prime P free hsep hrX ⟨hrsq, hrP⟩ hp hpd
    exact (not_le_of_gt hrL) (he.symm ▸ (hfree p hp).2)
  · intro d hdX hd
    by_cases hL : d ≤ Dst
    · by_cases hfreeHit : ∃ p ∈ d.primeFactors, p ∈ free
      · obtain ⟨p,hpd,hpF⟩ := hfreeHit
        exact Or.inr (Or.inr ((rough_with_free_is_prime P free hsep hdX hd hpF hpd).symm ▸ hpF))
      · apply Or.inl
        apply mem_lowerRough.mpr
        exact ⟨Nat.pos_of_ne_zero hd.1.ne_zero, hL, hd.1, fun p hp =>
          mem_sdiff.mpr ⟨hd.2 hp, fun h => hfreeHit ⟨p,hp,h⟩⟩⟩
    · exact Or.inr (Or.inl (mem_topRough.mpr ⟨lt_of_not_ge hL, hdX, hd⟩))

#print axioms lower_geometry
#print axioms rough_with_free_is_prime
#print axioms top_antichain
#print axioms rough_partition_geometry
end GreavesReserves
