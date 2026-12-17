import GreavesRelativeError

/-! Exact preservation of pointwise lower densities under the
occupancy-resampling kernel, with no limiting argument. -/
noncomputable section
namespace GreavesResampling
open Finset
open GreavesPacketLaw
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

def components (bins : I → Finset P) (U : Finset P) : I → Finset P :=
  fun i => U ∩ bins i

theorem components_valid (bins : I → Finset P) (U : Finset P) :
    components bins U ∈ profileChoices bins (occupancy bins U) :=
  Fintype.mem_piFinset.mpr (fun _ => mem_powersetCard.mpr ⟨inter_subset_right,rfl⟩)

theorem components_merge (bins : I → Finset P) (U : Finset P)
    (hU : U ⊆ merge bins) : merge (components bins U) = U := by
  ext p
  simp only [merge,mem_biUnion,mem_univ,true_and,components,mem_inter]
  exact ⟨fun ⟨i,hp,_⟩ => hp,fun hp => by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (hU hp)
    exact ⟨i,hp,hi⟩⟩

theorem merge_components_inverse (bins C : I → Finset P)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j))) (hC : ∀ i, C i ⊆ bins i) :
    components bins (merge C) = C := by
  funext i
  ext p
  constructor
  · intro hp
    obtain ⟨hM,hi⟩ := mem_inter.mp hp
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hM
    by_cases h : j = i
    · exact h ▸ hj
    · exact False.elim (disjoint_left.mp (hdis h) (hC j hj) hi)
  · intro hp
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ i,hp⟩,hC i hp⟩

theorem merge_inj_profile (bins : I → Finset P) (k : I → ℕ)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j))) :
    Set.InjOn merge (↑(profileChoices bins k) : Set (I → Finset P)) := by
  intro C hC D hD he
  have h₁ := merge_components_inverse bins C hdis
    (fun i => (mem_powersetCard.mp (Fintype.mem_piFinset.mp hC i)).1)
  have h₂ := merge_components_inverse bins D hdis
    (fun i => (mem_powersetCard.mp (Fintype.mem_piFinset.mp hD i)).1)
  exact h₁.symm.trans ((congrArg (components bins) he).trans h₂)

theorem occupancy_merge_of_profile (bins C : I → Finset P) (k : I → ℕ)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    (hC : C ∈ profileChoices bins k) : occupancy bins (merge C) = k := by
  have hC' (i : I) := mem_powersetCard.mp (Fintype.mem_piFinset.mp hC i)
  have h := merge_components_inverse bins C hdis (fun i => (hC' i).1)
  funext i
  exact (congrArg Finset.card (congrFun h i)).trans ((hC' i).2)

theorem merge_product_weights (bins C : I → Finset P)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j))) (hC : ∀ i, C i ⊆ bins i)
    (w : P → ℝ) : ∏ p ∈ merge C,w p = ∏ i, ∏ p ∈ C i,w p := by
  apply Finset.prod_biUnion
  intro i _ j _ hij
  exact Disjoint.mono (hC i) (hC j) (hdis hij)

theorem profile_positive_elementary (bins : I → Finset P) (U : Finset P) (w : P → ℝ)
    (hw : ∀ p, 0 < w p) (i : I) : 0 < elementary w (bins i) (occupancy bins U i) :=
  elementary_pos w (card_le_card inter_subset_right) (fun p _ => hw p)

theorem resampled_profile_reserve (bins : I → Finset P) (ν : Finset P → ℝ) (w : P → ℝ)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j))) (hn : ∀ T, 0 ≤ ν T)
    (hw : ∀ p, 0 < w p) (U : Finset P) (hU : U ⊆ merge bins) (c : ℝ) (hc : 0 ≤ c)
    (hReserve : ∀ T, T ⊆ merge bins → occupancy bins T = occupancy bins U →
      c*(∏ p ∈ T,w p) ≤ ν T) :
    c*(∏ p ∈ U,w p) ≤ resampledLaw bins ν w U := by
  classical
  let k := occupancy bins U
  let G := profileChoices bins k
  let A := components bins U
  let E := ∏ i, elementary w (bins i) (k i)
  let J := ∏ i, drawWeight w (bins i) (k i) (A i)
  have hA : A ∈ G := components_valid bins U
  have hUA : merge A = U := components_merge bins U hU
  have hE : 0 < E := Finset.prod_pos (fun i _ => profile_positive_elementary bins U w hw i)
  have hJ : 0 ≤ J := prod_nonneg fun i _ =>
    div_nonneg (prod_nonneg fun p _ => (hw p).le) (profile_positive_elementary bins U w hw i).le
  have heq : E*J = ∏ p ∈ U,w p := by
    dsimp [E,J]
    rw [← prod_mul_distrib,← hUA,merge_product_weights bins A hdis (fun _ => inter_subset_right)]
    apply prod_congr rfl
    intro i hi
    unfold drawWeight
    rw [mul_comm,div_mul_cancel₀ _ (profile_positive_elementary bins U w hw i).ne']
  have hInside (T : Finset P) : 0 ≤ ν T * ∑ C ∈ profileChoices bins (occupancy bins T),
      if merge C = U then ∏ i, drawWeight w (bins i) (occupancy bins T i) (C i) else 0 := by
    apply mul_nonneg (hn T)
    apply sum_nonneg
    intro C hC
    split_ifs
    · apply prod_nonneg
      intro i _
      apply div_nonneg (prod_nonneg fun p _ => (hw p).le)
      exact (profile_positive_elementary bins T w hw i).le
    · exact le_rfl
  have hProfile (C : I → Finset P) (hC : C ∈ G) : ∀ i, C i ⊆ bins i :=
    fun i => (mem_powersetCard.mp (Fintype.mem_piFinset.mp hC i)).1
  have hSub (C : I → Finset P) (hC : C ∈ G) : merge C ⊆ merge bins := by
    intro p hp
    obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hp
    exact mem_biUnion.mpr ⟨i,hi,hProfile C hC i hpi⟩
  have hOne (C : I → Finset P) (hC : C ∈ G) :
      J ≤ ∑ R ∈ profileChoices bins (occupancy bins (merge C)),
        if merge R = U then ∏ i, drawWeight w (bins i) (occupancy bins (merge C) i) (R i) else 0 := by
    rw [occupancy_merge_of_profile bins C k hdis hC]
    have h := single_le_sum
      (s := G) (f := fun R => if merge R = U then ∏ i, drawWeight w (bins i) (k i) (R i) else 0)
      (fun R hR => by
        split_ifs
        · exact prod_nonneg (fun i _ => div_nonneg (prod_nonneg fun p _ => (hw p).le)
            (profile_positive_elementary bins U w hw i).le)
        · exact le_rfl) hA
    rw [ite_eq_left hUA] at h
    exact h
  calc
    _ = (c*E)*J := by rw [mul_assoc,heq]
    _ = (∑ C ∈ G, c*(∏ i, ∏ p ∈ C i,w p))*J := by
      rw [← mul_sum]
      have hh : E = ∑ C ∈ G, ∏ i, ∏ p ∈ C i,w p :=
        prod_univ_sum (fun i => (bins i).powersetCard (k i)) (fun _ C => ∏ p ∈ C,w p)
      rw [hh]
    _ ≤ ∑ C ∈ G, ν (merge C)*∑ R ∈ profileChoices bins (occupancy bins (merge C)),
        if merge R = U then ∏ i,drawWeight w (bins i) (occupancy bins (merge C) i) (R i) else 0 := by
      rw [sum_mul]
      apply sum_le_sum
      intro C hC
      rw [← merge_product_weights bins C hdis (hProfile C hC)]
      exact mul_le_mul (hReserve (merge C) (hSub C hC) (occupancy_merge_of_profile bins C k hdis hC))
        (hOne C hC) hJ (hn _)
    _ ≤ _ := by
      let reach (T : Finset P) := ν T * ∑ C ∈ profileChoices bins (occupancy bins T),
        if merge C = U then ∏ i, drawWeight w (bins i) (occupancy bins T i) (C i) else 0
      change (∑ C ∈ G, reach (merge C)) ≤ ∑ T, reach T
      rw [← sum_image (f := reach) (merge_inj_profile bins k hdis)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun T _ _ => hInside T)

end GreavesResampling
#print axioms GreavesResampling.merge_inj_profile
#print axioms GreavesResampling.occupancy_merge_of_profile
#print axioms GreavesResampling.resampled_profile_reserve
