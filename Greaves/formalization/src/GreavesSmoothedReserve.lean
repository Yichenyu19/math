import GreavesBinGeometry

/-!
# Exact preservation of a reserve on a complete bin-profile fiber

The bounded lower reserve of R37 law.tex follows by exact cancellation of
the profile normalizers, once the old law is reserved on all packets with
the prospective output profile. The analytic support and lower Bernoulli
mass on that whole fiber are separate inputs.
-/

open scoped BigOperators
open GreavesPacketLaw

namespace GreavesResampling

variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

omit [Fintype P] in
/-- The same profile after merging disjoint eligible bins. -/
theorem occupancy_merge_choice (bins : I → Finset P) (a : I → ℕ)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    {C : I → Finset P} (hC : C ∈ profileChoices bins a) :
    occupancy bins (merge C) = a := by
  have hp (i : I) := Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hC i)
  funext i
  unfold occupancy
  rw [merge_inter_bin bins C hdis (fun i => (hp i).1), (hp i).2]

omit [Fintype P] in
/-- Different eligible bin selections really do represent different old
packets. Critical for summing the old reserves without overcounting. -/
theorem merge_injOn_choices (bins : I → Finset P) (a : I → ℕ)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j))) :
    Set.InjOn (fun C : I → Finset P => merge C) (↑(profileChoices bins a) : Set (I → Finset P)) := by
  intro C hC V hV h
  change C ∈ profileChoices bins a at hC
  change V ∈ profileChoices bins a at hV
  have hsC (i : I) := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hC i)).1
  have hsV (i : I) := (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hV i)).1
  funext i
  change merge C = merge V at h
  rw [← merge_inter_bin bins C hdis hsC i, h, merge_inter_bin bins V hdis hsV i]

/-- If every old packet with exactly this occupancy profile has mass at
least c times its atom product, the new output retains that very bound.
No approximation of the profile counts or bin denominators is needed. -/
theorem resampledLaw_profile_reserve
    (bins A : I → Finset P) (ν : Finset P → ℝ) (w : P → ℝ) (c : ℝ)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    (hA : ∀ i, A i ⊆ bins i) (hν : ∀ T, 0 ≤ ν T) (hw : ∀ p, 0 < w p)
    (hreserve : ∀ C ∈ profileChoices bins (fun i => (A i).card),
      c * markedWeight C w ≤ ν (merge C)) :
    c * markedWeight A w ≤ resampledLaw bins ν w (merge A) := by
  classical
  let a (i : I) := (A i).card
  let F := profileChoices bins a
  let W (C : I → Finset P) := markedWeight C w
  let D : ℝ := ∏ i, elementary w (bins i) (a i)
  let qA : ℝ := ∏ i, drawWeight w (bins i) (a i) (A i)
  let K (T : Finset P) : ℝ := ∑ V ∈ profileChoices bins (occupancy bins T),
    if merge V = merge A then ∏ i, drawWeight w (bins i) (occupancy bins T i) (V i) else 0
  have hAin : A ∈ F := Fintype.mem_piFinset.mpr fun i =>
    Finset.mem_powersetCard.mpr ⟨hA i, rfl⟩
  have hDpos (i : I) : 0 < elementary w (bins i) (a i) :=
    elementary_pos w (Finset.card_le_card (hA i)) (fun p _ => hw p)
  have hD : 0 < D := Finset.prod_pos fun i _ => hDpos i
  have hqA : qA = W A / D := by simp only [qA, W, D, drawWeight, markedWeight, Finset.prod_div_distrib]
  have hq0 : 0 ≤ qA := by
    rw [hqA]
    exact div_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun p _ => (hw p).le) hD.le
  have ht_nonneg (T : Finset P) (V : I → Finset P) :
      0 ≤ if merge V = merge A then
        ∏ i, drawWeight w (bins i) (occupancy bins T i) (V i) else 0 := by
    split_ifs
    · apply Finset.prod_nonneg
      intro i _
      unfold drawWeight
      exact div_nonneg (Finset.prod_nonneg fun p _ => (hw p).le)
        (Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun p _ => (hw p).le)
    · exact le_rfl
  have hK0 (T : Finset P) : 0 ≤ K T := Finset.sum_nonneg fun V _ => ht_nonneg T V
  have hK (C : I → Finset P) (hC : C ∈ F) : qA ≤ K (merge C) := by
    have ho := occupancy_merge_choice bins a hdis hC
    unfold K
    rw [ho]
    have hv := Finset.single_le_sum (fun V _ => by
      simpa only [ho] using ht_nonneg (merge C) V) hAin
    simpa only [ite_true, qA] using hv
  have hsum : ∑ C ∈ F, W C = D := by
    exact (Finset.prod_univ_sum (fun i => (bins i).powersetCard (a i))
      (fun _ C => ∏ p ∈ C, w p)).symm
  change c*W A ≤ ∑ T : Finset P, ν T * K T
  calc
    _ = (∑ C ∈ F, c*W C) * qA := by
      rw [← Finset.mul_sum, hsum, hqA]
      field_simp [hD.ne']
    _ = ∑ C ∈ F, (c * W C) * qA := Finset.sum_mul _ _ _
    _ ≤ ∑ C ∈ F, ν (merge C) * K (merge C) := by
      apply Finset.sum_le_sum
      intro C hC
      exact (mul_le_mul_of_nonneg_right (hreserve C hC) hq0).trans
        (mul_le_mul_of_nonneg_left (hK C hC) (hν _))
    _ = ∑ T ∈ F.image merge, ν T * K T := by
      symm
      apply Finset.sum_image
      exact merge_injOn_choices bins a hdis
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun T _ _ => mul_nonneg (hν T) (hK0 T))

#print axioms occupancy_merge_choice
#print axioms merge_injOn_choices
#print axioms resampledLaw_profile_reserve

end GreavesResampling

