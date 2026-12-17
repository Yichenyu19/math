import GreavesOddSpectrum
import GreavesSlice

open Filter MeasureTheory Set GreavesSecondOrder
open scoped Topology ENNReal BigOperators
namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 800000

def weightedTriple (K : GreavesQuadratic.Kernel) (z : Fin 3 → ℝ) : ℝ :=
  K 3 z / ∏ i, z i

def testedCube (I : Set ℝ) : Set (Fin 3 → ℝ) := cube ∩ total ⁻¹' I

def pulledTriple (I : Set ℝ) (D : (Fin 3 → ℝ) → ℝ) (q : ℝ × (ℝ × ℝ)) :=
  (testedCube I).indicator D (coords (pullback q))

lemma weightedTriple_nonneg {K : GreavesQuadratic.Kernel} (hN : GreavesQuadratic.boxNonneg K 2) :
    ∀ᵐ z ∂box 3, 0 ≤ weightedTriple K z := by
  filter_upwards [hN 3,box_ae_mem 3] with z hz hn
  exact div_nonneg hz (Finset.prod_nonneg (fun i _ => (hn i).1.le))

lemma cube_measure : box 3 =
    (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict cube :=
  (Measure.restrict_pi_pi _ _).symm

lemma testedCube_measure {I : Set ℝ} (hI : MeasurableSet I) :
    (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict (testedCube I) =
      (box 3).restrict (total ⁻¹' I) := by
  rw [cube_measure, Measure.restrict_restrict (measurable_total hI)]
  unfold testedCube
  rw [inter_comm]

lemma measurableSet_testedCube {I : Set ℝ} (hI : MeasurableSet I) : MeasurableSet (testedCube I) :=
  (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)).inter (measurable_total hI)

lemma pulledTriple_eq (I : Set ℝ) (hSub : I ⊆ oddWindow) (D : (Fin 3 → ℝ) → ℝ)
    (t : ℝ) (p : ℝ × ℝ) :
    pulledTriple I D (t,p) =
      I.indicator (fun t => (triangle t).indicator (fun p => D (sliceInput p t)) p) t := by
  have ht : total (sliceInput p t) = t := by
    change total (coords (pullback (t,p))) = t
    rw [total_coords]; unfold pullback; ring
  change (testedCube I).indicator D (sliceInput p t) = _
  by_cases htI : t ∈ I
  · rw [Set.indicator_of_mem htI]
    have hE : sliceInput p t ∈ testedCube I ↔ p ∈ triangle t := by
      simp only [testedCube, mem_inter_iff, cube, mem_univ_pi, mem_preimage, ht, htI, and_true]
      constructor
      · intro h
        exact ⟨(h 0).1,(h 1).1,by have h3 := (h 2).1; change 0 < t-p.1-p.2 at h3; linarith⟩
      · rintro ⟨hy,hz,hs⟩ i
        have ht₂ : t < 2 := (hSub htI).2
        fin_cases i
        · change p.1 ∈ Ioo 0 2; exact ⟨hy,by linarith⟩
        · change p.2 ∈ Ioo 0 2; exact ⟨hz,by linarith⟩
        · change t-p.1-p.2 ∈ Ioo 0 2; exact ⟨by linarith,by linarith⟩
    by_cases hp : p ∈ triangle t
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (hE.mpr hp)]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem (fun h => hp (hE.mp h))]
  · have hh : sliceInput p t ∉ testedCube I := by
      intro h
      apply htI
      have hi : total (sliceInput p t) ∈ I := h.2
      rwa [ht] at hi
    rw [Set.indicator_of_notMem htI,Set.indicator_of_notMem hh]

lemma pulledTriple_integrable {I : Set ℝ} (hI : MeasurableSet I) {D : (Fin 3 → ℝ) → ℝ}
    (hD : Integrable D (box 3)) :
    Integrable (pulledTriple I D) ((volume : Measure ℝ).prod plane) := by
  have hi : Integrable ((testedCube I).indicator D)
      (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) := by
    apply (integrable_indicator_iff (measurableSet_testedCube hI)).mpr
    unfold IntegrableOn
    rw [testedCube_measure hI]
    exact hD.mono_measure Measure.restrict_le_self
  exact pullback_volume_preserving.integrable_comp_of_integrable
    (coords_volume_preserving.integrable_comp_of_integrable hi)

lemma pulledTriple_nonneg {I : Set ℝ} (hI : MeasurableSet I) {D : (Fin 3 → ℝ) → ℝ}
    (hD : ∀ᵐ z ∂box 3, 0 ≤ D z) :
    ∀ᵐ q ∂((volume : Measure ℝ).prod plane), 0 ≤ pulledTriple I D q := by
  have hi : ∀ᵐ z ∂(Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict (testedCube I),
      0 ≤ D z := by rw [testedCube_measure hI]; exact ae_mono Measure.restrict_le_self hD
  have hj : ∀ᵐ z ∂(Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))),
      0 ≤ (testedCube I).indicator D z := by
    filter_upwards [ae_imp_of_ae_restrict hi] with z hz
    by_cases hZ : z ∈ testedCube I
    · rw [Set.indicator_of_mem hZ]; exact hz hZ
    · rw [Set.indicator_of_notMem hZ]
  exact (coords_volume_preserving.comp pullback_volume_preserving).quasiMeasurePreserving.ae hj

lemma rawRealSlice_integrable_window {D : (Fin 3 → ℝ) → ℝ} (hI : Integrable D (box 3)) :
    Integrable (rawRealSlice D) oddMeasure := by
  have hi := (pulledTriple_integrable measurableSet_oddWindow hI).integral_prod_left
  apply (integrable_indicator_iff measurableSet_oddWindow).mp
  apply hi.congr
  refine ae_of_all _ (fun t => ?_)
  by_cases ht : t ∈ oddWindow
  · rw [Set.indicator_of_mem ht,rawRealSlice,← integral_indicator (measurableSet_triangle t)]
    apply integral_congr_ae
    exact ae_of_all _ (fun p => (pulledTriple_eq oddWindow Subset.rfl D t p).trans
      (Set.indicator_of_mem ht _) )
  · rw [Set.indicator_of_notMem ht]
    have heq (p : ℝ × ℝ) : pulledTriple oddWindow D (t,p) = 0 :=
      (pulledTriple_eq oddWindow Subset.rfl D t p).trans (Set.indicator_of_notMem ht _)
    simp [heq]

lemma rawRealSlice_fiber_ae {D : (Fin 3 → ℝ) → ℝ}
    (hI : Integrable D (box 3)) (hN : ∀ᵐ z ∂box 3, 0 ≤ D z) :
    ∀ᵐ t ∂oddMeasure, IntegrableOn (fun p => D (sliceInput p t)) (triangle t) plane ∧
      (∀ᵐ p ∂plane.restrict (triangle t), 0 ≤ D (sliceInput p t)) := by
  have hi := (pulledTriple_integrable measurableSet_oddWindow hI).prod_right_ae
  have hN' := Measure.ae_ae_of_ae_prod (pulledTriple_nonneg measurableSet_oddWindow hN)
  filter_upwards [ae_restrict_of_ae hi,ae_restrict_of_ae hN',
    ae_restrict_mem (μ := volume) measurableSet_oddWindow] with t hti htn ht
  have heq (p : ℝ × ℝ) : pulledTriple oddWindow D (t,p) =
      (triangle t).indicator (fun p => D (sliceInput p t)) p :=
    (pulledTriple_eq oddWindow Subset.rfl D t p).trans (Set.indicator_of_mem ht _)
  refine ⟨(integrable_indicator_iff (measurableSet_triangle t)).mp
    (hti.congr (ae_of_all _ heq)), ?_⟩
  filter_upwards [ae_restrict_of_ae htn,ae_restrict_mem (μ := plane) (measurableSet_triangle t)]
    with p hp htp
  rwa [heq,Set.indicator_of_mem htp] at hp

lemma integral_testedCube_eq_slice {I : Set ℝ} (hI : MeasurableSet I) (hSub : I ⊆ oddWindow)
    {D : (Fin 3 → ℝ) → ℝ} (hD : Integrable D (box 3)) :
    (∫ z in total ⁻¹' I, D z ∂box 3) =
      ∫ t in I, rawRealSlice D t ∂(volume : Measure ℝ) := by
  let V := Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))
  have hi : Integrable ((testedCube I).indicator D) V := by
    apply (integrable_indicator_iff (measurableSet_testedCube hI)).mpr
    unfold IntegrableOn
    rw [testedCube_measure hI]
    exact hD.mono_measure Measure.restrict_le_self
  have hComp := integral_comp_ae (coords_volume_preserving.comp pullback_volume_preserving)
    hi.aestronglyMeasurable
  change (∫ q, pulledTriple I D q ∂(volume : Measure ℝ).prod plane) =
     ∫ z, (testedCube I).indicator D z ∂V at hComp
  rw [← testedCube_measure hI, ← integral_indicator (measurableSet_testedCube hI), ← hComp,
    integral_prod _ (pulledTriple_integrable hI hD), ← integral_indicator hI]
  apply integral_congr_ae
  refine ae_of_all _ (fun t => ?_)
  by_cases ht : t ∈ I
  · rw [Set.indicator_of_mem ht,rawRealSlice,← integral_indicator (measurableSet_triangle t)]
    apply integral_congr_ae
    exact ae_of_all _ (fun p => (pulledTriple_eq I hSub D t p).trans (Set.indicator_of_mem ht _) )
  · rw [Set.indicator_of_notMem ht]
    have heq (p : ℝ × ℝ) : pulledTriple I D (t,p) = 0 :=
      (pulledTriple_eq I hSub D t p).trans (Set.indicator_of_notMem ht _)
    simp [heq]

theorem cubicBandOrder_eq_slice {I : Set ℝ} (hI : MeasurableSet I) (hSub : I ⊆ oddWindow)
    {K : GreavesQuadratic.Kernel} (hi : GreavesQuadratic.weightedBoxIntegrable K 2)
    (hN : GreavesQuadratic.boxNonneg K 2) :
    bandOrder I 3 (GreavesQuadratic.ennKernel K 3) (undampedWeight 3) =
      ENNReal.ofReal ((1/6 : ℝ) * ∫ t in I, rawRealSlice (weightedTriple K) t ∂(volume : Measure ℝ)) := by
  rw [bandOrder_as_box hI hSub, ← integral_testedCube_eq_slice hI hSub (D := weightedTriple K) (hi 3),
    ENNReal.ofReal_mul (by norm_num)]
  have hc : (↑(Nat.factorial 3) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/6 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one]
    norm_num [Nat.factorial]
  rw [hc,ofReal_integral_eq_lintegral_ofReal ((show Integrable (weightedTriple K) (box 3) from hi 3).mono_measure Measure.restrict_le_self)
    (ae_mono Measure.restrict_le_self (weightedTriple_nonneg hN))]
  apply congrArg (fun x => ENNReal.ofReal (1/6 : ℝ) * x)
  apply lintegral_congr_ae
  filter_upwards [ae_mono (μ := (box 3).restrict (total ⁻¹' I)) Measure.restrict_le_self (hN 3),
    ae_mono (μ := (box 3).restrict (total ⁻¹' I)) Measure.restrict_le_self (box_ae_mem 3)] with z hz hpos
  unfold GreavesQuadratic.ennKernel weightedTriple undampedWeight
  rw [mul_one, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (hpos i).1.le),
    ← ENNReal.ofReal_mul hz, Finset.prod_inv_distrib, div_eq_mul_inv]

lemma rawRealSlice_nonneg_ae {D : (Fin 3 → ℝ) → ℝ}
    (hI : Integrable D (box 3)) (hN : ∀ᵐ z ∂box 3, 0 ≤ D z) :
    ∀ᵐ t ∂oddMeasure, 0 ≤ rawRealSlice D t := by
  filter_upwards [rawRealSlice_fiber_ae hI hN] with t ht
  exact integral_nonneg_of_ae ht.2

lemma weightedTriple_eq_triWeight {K : GreavesQuadratic.Kernel}
    (hSym : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z)
    (t : ℝ) (p : ℝ × ℝ) :
    weightedTriple K (sliceInput p t) = GreavesQuadratic.triWeight (kernelTriple K) t p := by
  let e : Equiv.Perm (Fin 3) := (Equiv.swap (0:Fin 3) 1).trans (Equiv.swap 1 2)
  have h₀ : e 0 = 2 := by decide
  have h₁ : e 1 = 0 := by decide
  have h₂ : e 2 = 1 := by decide
  have hc : sliceInput p t ∘ e = tripleCoordinates (t-p.1-p.2) p.1 p.2 := by
    funext i
    fin_cases i
    · change sliceInput p t (e 0) = _
      rw [h₀]; rfl
    · change sliceInput p t (e 1) = _
      rw [h₁]; rfl
    · change sliceInput p t (e 2) = _
      rw [h₂]; rfl
  unfold weightedTriple GreavesQuadratic.triWeight kernelTriple
  rw [← hc, hSym 3 e, Fin.prod_univ_three]
  congr 1
  change p.1*p.2*(t-p.1-p.2) = (t-p.1-p.2)*p.1*p.2
  ring

theorem cubic_slice_bound_from_odd_density {K : GreavesQuadratic.Kernel}
    (h0 : K 0 Fin.elim0 = 1) (hLevel : GreavesQuadratic.boxLevel K 2)
    (hi : GreavesQuadratic.weightedBoxIntegrable K 2) (hN : GreavesQuadratic.boxNonneg K 2)
    (hO : ∀ I, MeasurableSet I → I ⊆ oddWindow →
      oddBandMass I (GreavesQuadratic.ennKernel K) undampedWeight = (volume : Measure ℝ) I) :
    ∀ᵐ t ∂oddMeasure, rawRealSlice (weightedTriple K) t ≤ 6*(1-1/t) := by
  let C := GreavesQuadratic.ennKernel K
  let r := rawRealSlice (weightedTriple K)
  have hRI : Integrable r oddMeasure := rawRealSlice_integrable_window (hi 3)
  have hRN : ∀ᵐ t ∂oddMeasure, 0 ≤ r t := rawRealSlice_nonneg_ae (hi 3) (weightedTriple_nonneg hN)
  have hSet (I : Set ℝ) (hI : MeasurableSet I) (hSub : I ⊆ oddWindow) :
      (∫⁻ t in I, ENNReal.ofReal ((1/6 : ℝ) * r t) ∂(volume : Measure ℝ)) +
        (∫⁻ t in I, ENNReal.ofReal t⁻¹ ∂(volume : Measure ℝ)) ≤ (volume : Measure ℝ) I := by
    have him : (volume : Measure ℝ).restrict I ≤ oddMeasure :=
      Measure.restrict_mono hSub le_rfl
    have hnr : ∀ᵐ t ∂((volume : Measure ℝ).restrict I), 0 ≤ r t := ae_mono him hRN
    have h := ofReal_integral_eq_lintegral_ofReal ((hRI.mono_measure him).const_mul (1/6 : ℝ))
      (hnr.mono (fun t ht => mul_nonneg (by norm_num) ht))
    change ENNReal.ofReal (∫ t in I, ((1/6 : ℝ) * r t) ∂(volume : Measure ℝ)) = _ at h
    rw [integral_const_mul] at h
    rw [← h, ← cubicBandOrder_eq_slice hI hSub hi hN,
      ← oddSingletonBand_undamped hI hSub (level_one_singleton h0 hLevel),
      ← hO I hI hSub, oddBandMass_decompose]
    rw [add_comm (bandOrder I 3 (C 3) (undampedWeight 3))]
    exact add_le_add_right (bandOrder_three_le_oddOther I C undampedWeight) _
  have hMeas : AEMeasurable (fun t => ENNReal.ofReal ((1/6 : ℝ) * r t)) oddMeasure := by
    exact (hRI.const_mul (1/6 : ℝ)).aemeasurable.ennreal_ofReal
  have hAe : (fun t => ENNReal.ofReal ((1/6 : ℝ) * r t) + ENNReal.ofReal t⁻¹) ≤ᵐ[oddMeasure]
      (fun _ => (1 : ℝ≥0∞)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ (hMeas.add (by fun_prop))
    intro I hI _
    simp_rw [setLIntegral_on_oddWindow hI, Pi.add_apply]
    have him : (volume : Measure ℝ).restrict (I ∩ oddWindow) ≤ oddMeasure :=
      Measure.restrict_mono inter_subset_right le_rfl
    rw [lintegral_add_left' (hMeas.mono_measure him),setLIntegral_one_on_oddWindow]
    exact hSet (I ∩ oddWindow) (hI.inter measurableSet_oddWindow) inter_subset_right
  filter_upwards [hAe,hRN,ae_restrict_mem (μ := volume) measurableSet_oddWindow] with t ha hn ht
  rw [← ENNReal.ofReal_add (mul_nonneg (by norm_num) hn)
    (inv_nonneg.mpr (zero_lt_one.trans ht.1).le), ← ENNReal.ofReal_one] at ha
  have hA := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp ha
  change (1/6 : ℝ) * r t + t⁻¹ ≤ 1 at hA
  change r t ≤ 6*(1-1/t)
  rw [one_div]
  linarith

theorem oddSlice_ae_from_odd_spectrum {K : GreavesQuadratic.Kernel}
    (h0 : K 0 Fin.elim0 = 1) (hLevel : GreavesQuadratic.boxLevel K 2)
    (hSym : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z)
    (hi : GreavesQuadratic.weightedBoxIntegrable K 2) (hN : GreavesQuadratic.boxNonneg K 2)
    (hO : ∀ I, MeasurableSet I → I ⊆ oddWindow →
      oddBandMass I (GreavesQuadratic.ennKernel K) undampedWeight = (volume : Measure ℝ) I) :
    ∀ᵐ t ∂oddMeasure, GreavesQuadratic.oddSlice (kernelTriple K) t := by
  have hFiber := rawRealSlice_fiber_ae (D := weightedTriple K) (hi 3) (weightedTriple_nonneg hN)
  filter_upwards [hFiber,cubic_slice_bound_from_odd_density h0 hLevel hi hN hO] with t hf hb
  have hEq := weightedTriple_eq_triWeight hSym t
  simp_rw [hEq] at hf
  unfold rawRealSlice at hb
  simp_rw [hEq] at hb
  exact ⟨hf.1,hf.2,hb⟩

#print axioms rawRealSlice_nonneg_ae
#print axioms weightedTriple_eq_triWeight
#print axioms cubic_slice_bound_from_odd_density
#print axioms oddSlice_ae_from_odd_spectrum

#print axioms weightedTriple_nonneg
#print axioms pulledTriple_eq
#print axioms pulledTriple_integrable
#print axioms pulledTriple_nonneg
#print axioms rawRealSlice_integrable_window
#print axioms rawRealSlice_fiber_ae
#print axioms integral_testedCube_eq_slice
#print axioms cubicBandOrder_eq_slice

end
end GreavesMarkedBudget
