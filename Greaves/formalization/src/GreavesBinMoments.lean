import GreavesPacketLaw
import GreavesResampling
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Joint bin factorial moments

The combinatorial consequence of the exact short moments in R37 law.tex,
proved without any limit or probability independence of the original
bin occupancy counts. The only geometric input is that every test with
the prescribed profile is short.
-/

open scoped BigOperators
open GreavesPacketLaw

namespace GreavesResampling

variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

/-- One choice from each prescribed bin profile. -/
def profileChoices (bins : I → Finset P) (a : I → ℕ) : Finset (I → Finset P) :=
  Fintype.piFinset (fun i => (bins i).powersetCard (a i))

/-- Merge labelled bin choices into an actual packet. -/
def merge (C : I → Finset P) : Finset P := Finset.univ.biUnion C

omit [Fintype P] [DecidableEq I] in
theorem merge_subset_iff (C : I → Finset P) (T : Finset P) :
    merge C ⊆ T ↔ ∀ i, C i ⊆ T := by
  constructor
  · intro h i p hp
    exact h (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩)
  · intro h p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact h i hi

omit [Fintype P] [DecidableEq I] in
/-- An inclusion event for the merged packet is the product of the
indicators in the individual bins. -/
theorem incidence_merge_eq_prod (C : I → Finset P) (T : Finset P) :
    incidence (merge C) T = ∏ i, incidence (C i) T := by
  classical
  by_cases h : ∀ i, C i ⊆ T
  · simp [incidence, merge_subset_iff, h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [incidence, ite_eq_right ((merge_subset_iff C T).not.mpr h)]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [incidence, hi]

omit [Fintype P] in
/-- Precisely choose(card(T∩S),k) tests of order k from S are true on T. -/
theorem incidence_bin_sum (S T : Finset P) (k : ℕ) :
    ∑ A ∈ S.powersetCard k, incidence A T = (Nat.choose (T ∩ S).card k : ℝ) := by
  have he : (S.powersetCard k).filter (· ⊆ T) = (T ∩ S).powersetCard k := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_inter_iff]
    tauto
  calc
    _ = ∑ _A ∈ (S.powersetCard k).filter (· ⊆ T), (1:ℝ) := by
      rw [Finset.sum_filter]
      rfl
    _ = _ := by rw [he, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]

/-- Exact simultaneous binomial moments for a fixed profile, from exact
inclusion moments on its merged packets. Multiplication by factorials
gives the corresponding falling-factorial moments. -/
theorem joint_binomial_moment
    (bins : I → Finset P) (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    (a : I → ℕ) (ν : Finset P → ℝ) (w : P → ℝ)
    (hshort : ∀ C ∈ profileChoices bins a,
      ∑ T : Finset P, ν T * incidence (merge C) T = ∏ p ∈ merge C, w p) :
    (∑ T : Finset P, ν T * ∏ i, (Nat.choose (T ∩ bins i).card (a i) : ℝ)) =
      ∏ i, elementary w (bins i) (a i) := by
  classical
  have hevent (T : Finset P) :
      (∏ i, (Nat.choose (T ∩ bins i).card (a i) : ℝ)) =
        ∑ C ∈ profileChoices bins a, incidence (merge C) T := by
    simp_rw [← incidence_bin_sum, Finset.prod_univ_sum, profileChoices, incidence_merge_eq_prod]
  have hweight (C : I → Finset P) (hC : C ∈ profileChoices bins a) :
      (∏ p ∈ merge C, w p) = ∏ i, ∏ p ∈ C i, w p := by
    have hsubset (i : I) : C i ⊆ bins i :=
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hC i)).1
    unfold merge
    exact Finset.prod_biUnion (fun i _ j _ hij =>
      Finset.disjoint_of_subset_left (hsubset i)
        (Finset.disjoint_of_subset_right (hsubset j) (hdis hij)))
  calc
    _ = ∑ T : Finset P, ν T * ∑ C ∈ profileChoices bins a, incidence (merge C) T := by
      simp only [hevent]
    _ = ∑ C ∈ profileChoices bins a, ∑ T : Finset P, ν T * incidence (merge C) T := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ C ∈ profileChoices bins a, ∏ p ∈ merge C, w p := by
      exact Finset.sum_congr rfl hshort
    _ = ∑ C ∈ profileChoices bins a, ∏ i, ∏ p ∈ C i, w p := Finset.sum_congr rfl hweight
    _ = _ := by
      unfold profileChoices elementary
      exact (Finset.prod_univ_sum (fun i => (bins i).powersetCard (a i))
        (fun _ C => ∏ p ∈ C, w p)).symm

/-- Applying the simultaneous identity to the R36 law. Weighting and
conditioning are done on genuine finite packets. -/
theorem joint_binomial_moment_of_packetLaw
    (bins : I → Finset P) (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    (a : I → ℕ) {ν : Finset P → ℝ} {x θ : P → ℝ} {B δ α : ℝ}
    (hν : PacketLaw x θ B δ α ν)
    (hshort : ∀ C ∈ profileChoices bins a, packetSize x (merge C) ≤ 1) :
    (∑ T : Finset P, ν T * ∏ i, (Nat.choose (T ∩ bins i).card (a i) : ℝ)) =
      ∏ i, elementary θ (bins i) (a i) :=
  joint_binomial_moment bins hdis a ν θ
    (fun C hC => hν.2.2.2.2 (merge C) (hshort C hC))

#print axioms merge_subset_iff
#print axioms incidence_merge_eq_prod
#print axioms incidence_bin_sum
#print axioms joint_binomial_moment
#print axioms joint_binomial_moment_of_packetLaw

end GreavesResampling

