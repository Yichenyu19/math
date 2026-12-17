import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Second-order truncation of a level-one Möbius expansion on labelled
occurrences. The values y_i need not be distinct.
-/
namespace GreavesSecondOrder
open Finset
open scoped BigOperators

def orderedPairs {ι : Type*} [LinearOrder ι] (T : Finset ι) : Finset (ι × ι) :=
  (T ×ˢ T).filter (fun z => z.1 < z.2)

theorem card_orderedPairs {ι : Type*} [LinearOrder ι] (T : Finset ι) :
    (orderedPairs T).card = T.card.choose 2 :=
  T.card_product_filter_lt

private theorem sum_over_unordered_pairs {ι : Type*} [LinearOrder ι] (T : Finset ι)
    (f : Finset ι → ℝ) :
    ∑ S ∈ T.powersetCard 2, f S = ∑ z ∈ orderedPairs T, f {z.1,z.2} := by
  classical
  symm
  refine Finset.sum_bij (fun z _ => {z.1,z.2}) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    obtain ⟨⟨h1,h2⟩, ht⟩ := (Finset.mem_filter.mp hz).imp Finset.mem_product.mp id
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.insert_subset_iff.mpr ⟨h1,Finset.singleton_subset_iff.mpr h2⟩,
      Finset.card_pair_eq_two_iff.mpr ht.ne⟩
  · intro z hz w hw he
    have hza := (Finset.mem_filter.mp hz).2
    have hwa := (Finset.mem_filter.mp hw).2
    have h1 : z.1 = w.1 ∨ z.1 = w.2 := by
      have hh : z.1 ∈ ({w.1,w.2} : Finset ι) := he ▸ (by simp : z.1 ∈ ({z.1,z.2} : Finset ι))
      simpa using hh
    have h2 : z.2 = w.1 ∨ z.2 = w.2 := by
      have hh : z.2 ∈ ({w.1,w.2} : Finset ι) := he ▸ (by simp : z.2 ∈ ({z.1,z.2} : Finset ι))
      simpa using hh
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact False.elim (hza.ne (h1.trans h2.symm))
    · exact Prod.ext h1 h2
    · exact False.elim (lt_asymm (h1 ▸ h2 ▸ hza) hwa)
    · exact False.elim (hza.ne (h1.trans h2.symm))
  · intro S hS
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hS
    obtain ⟨i,j,hne,rfl⟩ := Finset.card_eq_two.mp hcard
    have hi : i ∈ T := hsub (by simp)
    have hj : j ∈ T := hsub (by simp)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hlt⟩, rfl⟩
    · exact ⟨(j,i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj,hi⟩,hgt⟩,
        Finset.pair_comm j i⟩

private theorem level_large_subset_zero {ι : Type*} [DecidableEq ι] {T S : Finset ι}
    (y : ι → ℝ) (lambda : Finset ι → ℝ)
    (hY : ∀ i ∈ T, (1:ℝ)/3 < y i)
    (hLevel : ∀ V ⊆ T, 1 < ∑ i ∈ V, y i → lambda V = 0)
    (hSub : S ⊆ T) (hCard : 3 ≤ S.card) : lambda S = 0 := by
  apply hLevel S hSub
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hh : (∑ _i ∈ S, (1:ℝ)/3) < ∑ i ∈ S, y i :=
    Finset.sum_lt_sum_of_nonempty hne (fun i hi => hY i (hSub hi))
  rw [Finset.sum_const, nsmul_eq_mul] at hh
  have hc : (3:ℝ) ≤ S.card := by exact_mod_cast hCard
  linarith

private theorem sum_low_degree {ι : Type*} [LinearOrder ι] (T : Finset ι)
    (lambda : Finset ι → ℝ)
    (hZero : ∀ S ⊆ T, 3 ≤ S.card → lambda S = 0) :
    ∑ S ∈ T.powerset, lambda S =
      lambda ∅ + (∑ i ∈ T, lambda {i}) + ∑ z ∈ orderedPairs T, lambda {z.1,z.2} := by
  classical
  let L := (T.powersetCard 0 ∪ T.powersetCard 1) ∪ T.powersetCard 2
  have hMem : ∀ S : Finset ι, S ∈ L ↔ S ⊆ T ∧ S.card ≤ 2 := by
    intro S
    simp only [L, Finset.mem_union, Finset.mem_powersetCard]
    constructor
    · rintro ((⟨h,hc⟩ | ⟨h,hc⟩) | ⟨h,hc⟩) <;> exact ⟨h,by omega⟩
    · rintro ⟨h,hc⟩
      have hs : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
      rcases hs with h0|h1|h2
      · exact Or.inl (Or.inl ⟨h,h0⟩)
      · exact Or.inl (Or.inr ⟨h,h1⟩)
      · exact Or.inr ⟨h,h2⟩
  have hSub : L ⊆ T.powerset := fun S hS => Finset.mem_powerset.mpr ((hMem S).mp hS).1
  have hSum := Finset.sum_subset hSub (fun S hS hn =>
    hZero S (Finset.mem_powerset.mp hS) (by
      by_contra h
      exact hn ((hMem S).mpr ⟨Finset.mem_powerset.mp hS,by omega⟩)))
  rw [← hSum]
  have hd1 : Disjoint (T.powersetCard 0) (T.powersetCard 1) := by
    apply Finset.disjoint_left.mpr
    intro S h0 h1
    have e0 := (Finset.mem_powersetCard.mp h0).2
    have e1 := (Finset.mem_powersetCard.mp h1).2
    omega
  have hd2 : Disjoint (T.powersetCard 0 ∪ T.powersetCard 1) (T.powersetCard 2) := by
    apply Finset.disjoint_left.mpr
    intro S h01 h2
    have e2 := (Finset.mem_powersetCard.mp h2).2
    rcases Finset.mem_union.mp h01 with h0|h1
    · have e0 := (Finset.mem_powersetCard.mp h0).2
      omega
    · have e1 := (Finset.mem_powersetCard.mp h1).2
      omega
  change ∑ S ∈ (T.powersetCard 0 ∪ T.powersetCard 1) ∪ T.powersetCard 2, lambda S = _
  rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.powersetCard_zero,
    Finset.sum_singleton, Finset.powersetCard_one, Finset.sum_map, sum_over_unordered_pairs]
  rfl

/-- Explicit labelled quadratic expansion, with no injectivity
restriction on the real-value function y. -/
theorem labelled_quadratic_expansion {ι : Type*} [LinearOrder ι] (T : Finset ι)
    (y : ι → ℝ) (C lambda : Finset ι → ℝ)
    (hEmpty : C ∅ = 1)
    (hExp : ∀ S ⊆ T, C S = ∑ V ∈ S.powerset, lambda V)
    (hLevel : ∀ S ⊆ T, 1 < ∑ i ∈ S, y i → lambda S = 0)
    (hY : ∀ i ∈ T, (1:ℝ)/3 < y i) :
    C T = 1 + (∑ i ∈ T, (C {i} - 1)) +
      ∑ z ∈ orderedPairs T, (C {z.1,z.2} - C {z.1} - C {z.2} + 1) := by
  classical
  have hL0 : lambda ∅ = 1 := by
    have h := hExp ∅ (Finset.empty_subset T)
    simpa [hEmpty] using h.symm
  have hL1 : ∀ i ∈ T, lambda {i} = C {i} - 1 := by
    intro i hi
    have hh := hExp {i} (Finset.singleton_subset_iff.mpr hi)
    have hsum := Finset.sum_powerset_insert (s := (∅ : Finset ι))
      (a := i) (by simp) lambda
    simp at hsum
    rw [hsum, hL0] at hh
    linarith
  have hL2 : ∀ z ∈ orderedPairs T, lambda {z.1,z.2} =
      C {z.1,z.2} - C {z.1} - C {z.2} + 1 := by
    intro z hz
    obtain ⟨⟨h1,h2⟩, ht⟩ := (Finset.mem_filter.mp hz).imp Finset.mem_product.mp id
    have hh := hExp {z.1,z.2} (Finset.insert_subset_iff.mpr ⟨h1,Finset.singleton_subset_iff.mpr h2⟩)
    rw [Finset.sum_powerset_insert (by simp [ht.ne])] at hh
    rw [show ({z.2} : Finset ι) = insert z.2 ∅ from rfl] at hh
    rw [Finset.sum_powerset_insert (by simp), Finset.sum_powerset_insert (by simp)] at hh
    simp [hL0, hL1 _ h1, hL1 _ h2] at hh
    linarith
  rw [hExp T (Finset.Subset.refl T), sum_low_degree T lambda
    (fun S hS hc => level_large_subset_zero y lambda hY hLevel hS hc), hL0,
    Finset.sum_congr rfl hL1, Finset.sum_congr rfl hL2]

theorem labelled_quadratic_expansion_values {ι : Type*} [LinearOrder ι] (T : Finset ι)
    (y : ι → ℝ) (C lambda : Finset ι → ℝ) (c : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (hEmpty : C ∅ = 1)
    (hExp : ∀ S ⊆ T, C S = ∑ V ∈ S.powerset, lambda V)
    (hLevel : ∀ S ⊆ T, 1 < ∑ i ∈ S, y i → lambda S = 0)
    (hY : ∀ i ∈ T, (1:ℝ)/3 < y i)
    (hc : ∀ i ∈ T, C {i} = c (y i))
    (hg : ∀ i j, i ∈ T → j ∈ T → i < j → C {i,j} = g (y i) (y j)) :
    C T = 1 + (∑ i ∈ T, (c (y i) - 1)) +
      ∑ z ∈ orderedPairs T, (g (y z.1) (y z.2) - c (y z.1) - c (y z.2) + 1) := by
  rw [labelled_quadratic_expansion T y C lambda hEmpty hExp hLevel hY]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl (fun i hi => by rw [hc i hi])
  · apply Finset.sum_congr rfl
    intro z hz
    obtain ⟨⟨h1,h2⟩, hl⟩ := (Finset.mem_filter.mp hz).imp Finset.mem_product.mp id
    rw [hg z.1 z.2 h1 h2 hl, hc _ h1, hc _ h2]

#print axioms card_orderedPairs
#print axioms sum_over_unordered_pairs
#print axioms level_large_subset_zero
#print axioms sum_low_degree
#print axioms labelled_quadratic_expansion
#print axioms labelled_quadratic_expansion_values
end GreavesSecondOrder

#print axioms GreavesSecondOrder.sum_over_unordered_pairs

#print axioms GreavesSecondOrder.level_large_subset_zero

#print axioms GreavesSecondOrder.sum_low_degree
