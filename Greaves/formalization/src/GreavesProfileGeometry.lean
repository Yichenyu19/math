import GreavesProfileReserve

/-! Actual support and geometric drift of the resampling kernel. -/
noncomputable section
namespace GreavesResampling
open Finset GreavesPacketLaw
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

theorem resampled_support_witness (bins : I → Finset P) (ν : Finset P → ℝ) (w : P → ℝ)
    (U : Finset P) (hn : resampledLaw bins ν w U ≠ 0) :
    ∃ T, ν T ≠ 0 ∧ ∃ C ∈ profileChoices bins (occupancy bins T), merge C = U := by
  classical
  by_contra h
  apply hn
  unfold resampledLaw
  apply sum_eq_zero
  intro T hT
  by_cases he : ν T = 0
  · simp [he]
  · rw [show (∑ C ∈ profileChoices bins (occupancy bins T),
          if merge C = U then ∏ i, drawWeight w (bins i) (occupancy bins T i) (C i) else 0) = 0 by
      apply sum_eq_zero
      intro C hC
      have hne : merge C ≠ U := fun hcu => h ⟨T,he,C,hC,hcu⟩
      simp [hne]]
    simp

theorem resampled_supported_within (bins : I → Finset P) (ν : Finset P → ℝ) (w : P → ℝ)
    (U : Finset P) (hn : resampledLaw bins ν w U ≠ 0) : U ⊆ merge bins := by
  obtain ⟨T,_,C,hC,rfl⟩ := resampled_support_witness bins ν w U hn
  intro p hp
  obtain ⟨i,hi,hpi⟩ := mem_biUnion.mp hp
  have hSub := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hC i)).1
  exact mem_biUnion.mpr ⟨i,hi,hSub hpi⟩

theorem component_size_formula (bins : I → Finset P) (U : Finset P)
    (hU : U ⊆ merge bins)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j))) (x : P → ℝ) :
    packetSize x U = ∑ i, ∑ p ∈ U ∩ bins i, x p := by
  unfold packetSize
  calc
    _ = ∑ p ∈ merge (components bins U), x p := by rw [components_merge bins U hU]
    _ = _ := by
      unfold merge
      apply sum_biUnion
      intro i hi j hj hij
      exact Disjoint.mono inter_subset_right inter_subset_right (hdis hij)

theorem component_card_formula (bins : I → Finset P) (U : Finset P)
    (hU : U ⊆ merge bins)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j))) :
    U.card = ∑ i, occupancy bins U i := by
  have hh := component_size_formula bins U hU hdis (fun _ => (1 : ℝ))
  unfold packetSize at hh
  simp only [sum_const,nsmul_eq_mul,mul_one,occupancy] at *
  exact_mod_cast hh

theorem profile_drift
    (bins : I → Finset P) (x : P → ℝ) (low : I → ℝ) (ξ : ℝ)
    (hwidth : ∀ i p, p ∈ bins i → low i ≤ x p ∧ x p ≤ low i+ξ)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    (T U : Finset P) (hT : T ⊆ merge bins) (hU : U ⊆ merge bins)
    (hOcc : occupancy bins T = occupancy bins U) :
    T.card = U.card ∧ |packetSize x U-packetSize x T| ≤ ξ*(T.card : ℝ) := by
  have hTc := component_card_formula bins T hT hdis
  have hUc := component_card_formula bins U hU hdis
  have he : T.card = U.card := by rw [hTc,hUc,hOcc]
  have hb (A : Finset P) (i : I) :
      ((occupancy bins A i) : ℝ)*low i ≤ (∑ p ∈ A ∩ bins i, x p) ∧
        (∑ p ∈ A ∩ bins i, x p) ≤ ((occupancy bins A i) : ℝ)*(low i+ξ) := by
    constructor
    · simp only [occupancy,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun p hp => (hwidth i p (mem_inter.mp hp).2).1
    · simp only [occupancy,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum fun p hp => (hwidth i p (mem_inter.mp hp).2).2
  have hOne (A B : Finset P) (hA : A ⊆ merge bins) (hB : B ⊆ merge bins)
      (hh : occupancy bins A = occupancy bins B) :
      packetSize x A-packetSize x B ≤ ξ*(B.card : ℝ) := by
    rw [component_size_formula bins A hA hdis x,component_size_formula bins B hB hdis x,
      ← sum_sub_distrib,component_card_formula bins B hB hdis]
    push_cast
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have h₁ := (hb A i).2
    have h₂ := (hb B i).1
    rw [hh] at h₁
    nlinarith only [h₁,h₂]
  exact ⟨he,abs_le.mpr ⟨by have h := hOne T U hT hU hOcc; rw [← he] at h; linarith,
    hOne U T hU hT hOcc.symm⟩⟩

/-- Transfer both upper logarithmic size and lower combinatorial margin
to every output in the support. The displayed deterioration is ≤ ξM. -/
theorem resampled_support_margin
    (bins : I → Finset P) (ν : Finset P → ℝ) (w x : P → ℝ)
    (low : I → ℝ) (ξ B H : ℝ) (M : ℕ) (hξ : 0 ≤ ξ)
    (hwidth : ∀ i p, p ∈ bins i → low i ≤ x p ∧ x p ≤ low i+ξ)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    (hin : ∀ T, ν T ≠ 0 → T ⊆ merge bins ∧ T.card ≤ M ∧
        packetSize x T ≤ B ∧ H ≤ (T.card : ℝ)-packetSize x T)
    (U : Finset P) (hU : resampledLaw bins ν w U ≠ 0) :
    U ⊆ merge bins ∧ U.card ≤ M ∧ packetSize x U ≤ B+ξ*M ∧
      H-ξ*M ≤ (U.card : ℝ)-packetSize x U := by
  obtain ⟨T,hT,C,hC,hCU⟩ := resampled_support_witness bins ν w U hU
  obtain ⟨hTs,hTn,hTB,hTH⟩ := hin T hT
  have hUs := resampled_supported_within bins ν w U hU
  have hOcc := occupancy_merge_of_profile bins C (occupancy bins T) hdis hC
  rw [hCU] at hOcc
  obtain ⟨he,hΔ⟩ := profile_drift bins x low ξ hwidth hdis T U hTs hUs hOcc.symm
  have hCard := mul_le_mul_of_nonneg_left (show (T.card : ℝ) ≤ M by exact_mod_cast hTn) hξ
  have hΔ' := (abs_le.mp hΔ).2
  refine ⟨hUs,he ▸ hTn,by linarith,?_⟩
  rw [← he]
  linarith

end GreavesResampling
#print axioms GreavesResampling.resampled_support_witness
#print axioms GreavesResampling.profile_drift
#print axioms GreavesResampling.resampled_support_margin
