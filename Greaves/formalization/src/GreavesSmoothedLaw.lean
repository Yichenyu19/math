import GreavesBinMoments

/-!
# The finite resampling law itself

Conditional draws are independent *after* specifying the occupancy
vector, even though the input occupancies need not be independent.
-/

open scoped BigOperators
open GreavesPacketLaw

namespace GreavesResampling

variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

/-- On eligible draws, the product weight divided by the normalizer. -/
noncomputable def drawWeight (w : P → ℝ) (S : Finset P) (k : ℕ) (T : Finset P) :=
  (∏ p ∈ T, w p) / elementary w S k

omit [Fintype P] [DecidableEq P] in
theorem drawWeight_sum (w : P → ℝ) (S : Finset P) (k : ℕ) (hk : k ≤ S.card)
    (hw : ∀ p ∈ S, 0 < w p) :
    ∑ T ∈ S.powersetCard k, drawWeight w S k T = 1 := by
  simp only [drawWeight, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (elementary_pos w hk hw).ne'

omit [Fintype P] in
theorem drawWeight_hit_sum (w : P → ℝ) (S A : Finset P) (k : ℕ) :
    (∑ T ∈ S.powersetCard k, drawWeight w S k T * incidence A T) = hitProbability w S A k := by
  unfold hitProbability hitMass
  rw [Finset.sum_filter]
  simp only [drawWeight, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : A ⊆ T <;> simp [incidence, h]

/-- Occupancy vector for the input packet. -/
def occupancy (bins : I → Finset P) (T : Finset P) (i : I) : ℕ := (T ∩ bins i).card

/-- Push forward each independent conditional bin law through merge, and
then mix using the old packet distribution ν. -/
noncomputable def resampledLaw (bins : I → Finset P) (ν : Finset P → ℝ) (w : P → ℝ)
    (U : Finset P) : ℝ :=
  ∑ T : Finset P, ν T * ∑ C ∈ profileChoices bins (occupancy bins T),
    if merge C = U then ∏ i, drawWeight w (bins i) (occupancy bins T i) (C i) else 0

theorem resampledLaw_expectation (bins : I → Finset P)
    (ν : Finset P → ℝ) (w : P → ℝ) (F : Finset P → ℝ) :
    (∑ U : Finset P, resampledLaw bins ν w U * F U) =
      ∑ T : Finset P, ν T * ∑ C ∈ profileChoices bins (occupancy bins T),
        F (merge C) * ∏ i, drawWeight w (bins i) (occupancy bins T i) (C i) := by
  classical
  unfold resampledLaw
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro C _
  simp [mul_comm]

theorem resampledLaw_nonneg (bins : I → Finset P)
    (ν : Finset P → ℝ) (w : P → ℝ)
    (hν : ∀ T, 0 ≤ ν T) (hw : ∀ p, 0 ≤ w p) (U : Finset P) :
    0 ≤ resampledLaw bins ν w U := by
  unfold resampledLaw
  apply Finset.sum_nonneg
  intro T _
  apply mul_nonneg (hν T)
  apply Finset.sum_nonneg
  intro C _
  split_ifs
  · apply Finset.prod_nonneg
    intro i _
    exact div_nonneg (Finset.prod_nonneg fun p _ => hw p)
      (Finset.sum_nonneg fun V _ => Finset.prod_nonneg fun p _ => hw p)
  · exact le_rfl

theorem resampledLaw_total (bins : I → Finset P)
    (ν : Finset P → ℝ) (w : P → ℝ) (hν : ∑ T : Finset P, ν T = 1)
    (hw : ∀ p, 0 < w p) :
    ∑ U : Finset P, resampledLaw bins ν w U = 1 := by
  have h := resampledLaw_expectation bins ν w (fun _ => 1)
  simp only [mul_one, one_mul] at h
  rw [h, ← hν]
  apply Finset.sum_congr rfl
  intro T _
  unfold profileChoices
  rw [← Finset.prod_univ_sum (fun i => (bins i).powersetCard (occupancy bins T i))
    (fun i C => drawWeight w (bins i) (occupancy bins T i) C)]
  have h1 (i : I) : ∑ C ∈ (bins i).powersetCard (occupancy bins T i),
      drawWeight w (bins i) (occupancy bins T i) C = 1 :=
    drawWeight_sum _ _ _ (Finset.card_le_card Finset.inter_subset_right) (fun p _ => hw p)
  simp only [h1, Finset.prod_const_one, mul_one]

omit [Fintype P] [DecidableEq I] in
/-- For disjoint bins and valid choices, inclusion of a merged packet is
equivalent to inclusion in each matching bin. -/
theorem merge_subset_iff_component (bins A C : I → Finset P)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    (hA : ∀ i, A i ⊆ bins i) (hC : ∀ i, C i ⊆ bins i) :
    merge A ⊆ merge C ↔ ∀ i, A i ⊆ C i := by
  constructor
  · intro h i p hp
    have hm : p ∈ merge C := h (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩)
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hm
    by_cases he : i = j
    · rwa [he]
    · exact False.elim (Finset.disjoint_left.mp (hdis he) (hA i hp) (hC j hj))
  · intro h p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h i hi⟩

set_option maxHeartbeats 1000000 in
/-- Exact divisibility/inclusion marginal of the new law: average the
product of the exact one-bin hit probabilities against the old law. -/
theorem resampledLaw_profile_hit (bins A : I → Finset P)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    (hA : ∀ i, A i ⊆ bins i) (ν : Finset P → ℝ) (w : P → ℝ) :
    (∑ U : Finset P, resampledLaw bins ν w U * incidence (merge A) U) =
      ∑ T : Finset P, ν T * ∏ i,
        hitProbability w (bins i) (A i) (occupancy bins T i) := by
  classical
  rw [resampledLaw_expectation]
  apply Finset.sum_congr rfl
  intro T _
  congr 1
  have hI (C : I → Finset P) (hC : C ∈ profileChoices bins (occupancy bins T)) :
      incidence (merge A) (merge C) = ∏ i, incidence (A i) (C i) := by
    have hsub (i : I) : C i ⊆ bins i :=
      (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hC i)).1
    have hh := merge_subset_iff_component bins A C hdis hA hsub
    by_cases h : ∀ i, A i ⊆ C i
    · simp [incidence, hh, h]
    · obtain ⟨i, hi⟩ := not_forall.mp h
      rw [incidence, ite_eq_right (hh.not.mpr h)]
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [incidence, hi]
  calc
    _ = ∑ C ∈ profileChoices bins (occupancy bins T), ∏ i,
        drawWeight w (bins i) (occupancy bins T i) (C i) * incidence (A i) (C i) := by
      apply Finset.sum_congr rfl
      intro C hC
      rw [hI C hC, Finset.prod_mul_distrib, mul_comm]
    _ = ∏ i, ∑ U ∈ (bins i).powersetCard (occupancy bins T i),
        drawWeight w (bins i) (occupancy bins T i) U * incidence (A i) U := by
      unfold profileChoices
      exact (Finset.prod_univ_sum (fun i => (bins i).powersetCard (occupancy bins T i))
        (fun i V => drawWeight w (bins i) (occupancy bins T i) V * incidence (A i) V)).symm
    _ = _ := by simp only [drawWeight_hit_sum]

#print axioms drawWeight_sum
#print axioms drawWeight_hit_sum
#print axioms resampledLaw_expectation
#print axioms resampledLaw_nonneg
#print axioms resampledLaw_total
#print axioms resampledLaw_profile_hit

end GreavesResampling

