import GreavesMarkedCoarea
import Mathlib.MeasureTheory.Integral.Prod

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace GreavesMarkedBudget
open GreavesSecondOrder
noncomputable section

def rawRealSlice (D : (Fin 3 → ℝ) → ℝ) (t : ℝ) :=
  ∫ p in triangle t, D (sliceInput p t) ∂plane

lemma sliceInput_mem_slab {ε t : ℝ} (he : ε < 1) (ht : t ∈ Ioo 1 (1+ε))
    (p : ℝ × ℝ) : sliceInput p t ∈ slab ε ↔ p ∈ triangle t := by
  have htot : total (sliceInput p t) = t := by
    change total (coords (pullback (t,p))) = t
    rw [total_coords]
    unfold pullback; ring
  simp only [slab, mem_inter_iff, cube, mem_univ_pi, mem_preimage, htot]
  constructor
  · rintro ⟨h,_⟩
    exact ⟨(h 0).1,(h 1).1,by have hh := (h 2).1; change 0 < t-p.1-p.2 at hh; linarith⟩
  · intro h
    rcases h with ⟨hy,hz,hs⟩
    refine ⟨?_, ht⟩
    intro i
    fin_cases i
    · change p.1 ∈ Ioo 0 2; exact ⟨hy, by linarith [ht.2]⟩
    · change p.2 ∈ Ioo 0 2; exact ⟨hz, by linarith [ht.2]⟩
    · change t-p.1-p.2 ∈ Ioo 0 2; exact ⟨by linarith, by linarith [ht.2]⟩

lemma simplexMass_congr {ε : ℝ} {D F : (Fin 3 → ℝ) → ℝ≥0∞}
    (h : D =ᵐ[box 3] F) : simplexMass ε D = simplexMass ε F := by
  unfold simplexMass
  apply lintegral_congr_ae
  filter_upwards [h] with z hz
  rw [hz]

lemma integral_comp_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} {g : β → ℝ}
    (hf : MeasurePreserving f μ ν) (hg : AEStronglyMeasurable g ν) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hf.map_eq] at hg ⊢
  exact (integral_map hf.measurable.aemeasurable hg).symm

theorem simplexMass_eq_ofReal_integral_slice {ε : ℝ} (he : ε < 1)
    {D : (Fin 3 → ℝ) → ℝ} (hI : Integrable D (box 3))
    (hN : ∀ᵐ z ∂box 3, 0 ≤ D z) :
    simplexMass ε (fun z => ENNReal.ofReal (D z)) =
      ENNReal.ofReal (∫ t in Ioo 1 (1+ε), rawRealSlice D t ∂(volume : Measure ℝ)) := by
  classical
  let V := Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))
  have hc : box 3 = V.restrict cube := by
    exact (Measure.restrict_pi_pi (fun _ : Fin 3 => (volume : Measure ℝ)) (fun _ => Ioo 0 2)).symm
  have hlo : V.restrict (slab ε) ≤ box 3 := by
    rw [hc]
    exact Measure.restrict_mono (inter_subset_left) le_rfl
  have hiSlab : Integrable D (V.restrict (slab ε)) := hI.mono_measure hlo
  have hi : Integrable ((slab ε).indicator D) V := (integrable_indicator_iff (measurableSet_slab ε)).mpr hiSlab
  have hiC := coords_volume_preserving.integrable_comp_of_integrable hi
  have hF := pullback_volume_preserving.integrable_comp_of_integrable hiC
  change Integrable (fun z => (slab ε).indicator D (coords (pullback z))) ((volume : Measure ℝ).prod plane) at hF
  have hfub := integral_prod (μ := (volume : Measure ℝ)) (ν := plane)
    (fun z => (slab ε).indicator D (coords (pullback z))) hF
  have heq : (∫ z, (slab ε).indicator D z ∂V) =
      ∫ t in Ioo 1 (1+ε), rawRealSlice D t ∂(volume : Measure ℝ) := by
    have h1 := integral_comp_ae coords_volume_preserving hi.aestronglyMeasurable
    have h2 := integral_comp_ae pullback_volume_preserving hiC.aestronglyMeasurable
    simp only [Function.comp_apply] at h1 h2
    rw [← h1, ← h2, hfub, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    refine ae_of_all _ (fun t => ?_)
    by_cases ht : t ∈ Ioo 1 (1+ε)
    · rw [Set.indicator_of_mem ht, rawRealSlice, ← integral_indicator (measurableSet_triangle t)]
      apply integral_congr_ae
      refine ae_of_all _ (fun p => ?_)
      change (slab ε).indicator D (sliceInput p t) =
        (triangle t).indicator (fun p => D (sliceInput p t)) p
      by_cases hp : p ∈ triangle t
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem ((sliceInput_mem_slab he ht p).mpr hp)]
      · rw [Set.indicator_of_notMem hp,
          Set.indicator_of_notMem (fun h => hp ((sliceInput_mem_slab he ht p).mp h))]
    · rw [Set.indicator_of_notMem ht]
      have hh (p : ℝ × ℝ) : coords (pullback (t,p)) ∉ slab ε := by
        intro h
        apply ht
        have htot : total (coords (pullback (t,p))) = t := by
          rw [total_coords]; unfold pullback; ring
        exact htot ▸ h.2
      simp only [Set.indicator_of_notMem (hh _), integral_zero]
  rw [simplexMass_as_indicator, lintegral_indicator (measurableSet_slab ε), ← heq,
    integral_indicator (measurableSet_slab ε)]
  exact (ofReal_integral_eq_lintegral_ofReal hiSlab (ae_mono hlo hN)).symm

theorem marked_budget_real_of_ae {a b ε d L : ℝ} (ha : 2 ≤ a) (hb : b ≤ 2)
    (he : 0 < ε) (he' : ε < 1) (hd : 0 ≤ d) (hL : 0 ≤ L)
    (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞)
    (hC : ∀ n, Measurable (C n))
    (hSym : ∀ n (e : Equiv.Perm (Fin n)) z, C n (z ∘ e) = C n z)
    (hLoss : (∑' n, evenOrderLoss a b ε n (C n)) ≤ ENNReal.ofReal L)
    (hD₁ : ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioo 1 (1+ε))),
      depletedKernel a b (C 2) (fun _ => y) = ENNReal.ofReal d)
    (D₃ : (Fin 3 → ℝ) → ℝ) (hI : Integrable D₃ (box 3))
    (hN : ∀ᵐ z ∂box 3, 0 ≤ D₃ z)
    (hD₃ : ∀ᵐ z ∂box 3, depletedKernel a b (C 4) z = ENNReal.ofReal (D₃ z)) :
    d * keep a 1 * Real.log (1+ε) +
      (1/162 : ℝ) * (∫ t in Ioo 1 (1+ε), rawRealSlice D₃ t ∂(volume : Measure ℝ)) ≤ L := by
  have h₁ := first_budget_lower (show 0 ≤ a by linarith) he he' hd (C 2) hD₁
  have h₃ := third_budget_lower (b := b) (ε := ε) ha (C 4) (hC 4)
  rw [simplexMass_congr hD₃, simplexMass_eq_ofReal_integral_slice he' hI hN,
    ← ENNReal.ofReal_mul (by norm_num)] at h₃
  have h := (add_le_add h₁ h₃).trans
    (marked_budget_of_even_loss (show 0 ≤ a by linarith) hb C hC hSym hLoss)
  exact (ENNReal.ofReal_le_ofReal_iff hL).mp (ENNReal.ofReal_add_le.trans h)

#print axioms integral_comp_ae
#print axioms sliceInput_mem_slab
#print axioms simplexMass_congr
#print axioms simplexMass_eq_ofReal_integral_slice
#print axioms marked_budget_real_of_ae

end
end GreavesMarkedBudget
