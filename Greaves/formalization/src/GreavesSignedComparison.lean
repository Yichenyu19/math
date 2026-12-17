import GreavesCutoffIgnore
import GreavesVerifiedTailRules

open Filter MeasureTheory Set GreavesSecondOrder GreavesQuadratic
open scoped Topology BigOperators ENNReal

namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 850000

def subtractKernel (H D : Kernel) : Kernel := fun n z => H n z - D n z

def negKernel (D : Kernel) : Kernel := fun n z => -D n z

def halfCostDifference (H D : Kernel) : ℝ :=
  (cutoffCost (1/2) H).toReal - (cutoffCost (1/2) (subtractKernel H D)).toReal

lemma measurable_subtractKernel {H D : Kernel}
    (hH : ∀ n, Measurable (H n)) (hD : ∀ n, Measurable (D n)) :
    ∀ n, Measurable (subtractKernel H D n) := fun n => (hH n).sub (hD n)

lemma cutoffBox_le_positiveBox (b : ℝ) (n : ℕ) :
    GreavesSupport.tupleMeasure (cutoffAxis b) n ≤ positiveBox n := by
  rw [← restrict_cutoffTuple b n]
  exact Measure.restrict_le_self

lemma weightedSpectrum_ae_eq (μ : Measure ℝ) (w : ℝ → ℝ≥0∞)
    {C E : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞}
    (h : ∀ n, C n =ᵐ[GreavesSupport.tupleMeasure μ n] E n) :
    weightedSpectrum μ w C = weightedSpectrum μ w E := by
  apply tsum_congr
  intro n
  unfold weightedOrder
  apply congrArg (fun a : ℝ≥0∞ => (n.factorial : ℝ≥0∞)⁻¹ * a)
  apply lintegral_congr_ae
  filter_upwards [h n] with z hz
  rw [hz]

lemma weightedSpectrum_mono_ae (μ : Measure ℝ) (w : ℝ → ℝ≥0∞)
    {C E : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞}
    (h : ∀ n, C n ≤ᵐ[GreavesSupport.tupleMeasure μ n] E n) :
    weightedSpectrum μ w C ≤ weightedSpectrum μ w E := by
  apply ENNReal.tsum_le_tsum
  intro n
  unfold weightedOrder
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [h n] with z hz
  exact mul_le_mul_left hz _

lemma weightedSpectrum_add (μ : Measure ℝ) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {C E : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞} (hC : ∀ n, Measurable (C n)) :
    weightedSpectrum μ w (fun n z => C n z + E n z) =
      weightedSpectrum μ w C + weightedSpectrum μ w E := by
  unfold weightedSpectrum
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  unfold weightedOrder
  have hF : Measurable (fun z => C n z * tupleDensity n w z) :=
    (hC n).mul (measurable_tupleDensity hw n)
  simp_rw [add_mul]
  rw [lintegral_add_left hF, mul_add]

lemma evenBandMass_add {I : Set ℝ} (hI : MeasurableSet I)
    {C E : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞} (hC : ∀ n, Measurable (C n)) :
    evenBandMass I (fun n z => C n z + E n z) undampedWeight =
      evenBandMass I C undampedWeight + evenBandMass I E undampedWeight := by
  unfold evenBandMass
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  split_ifs with hn
  · unfold bandOrder
    have hF : Measurable (fun z => I.indicator (fun _ => (1:ℝ≥0∞)) (total z) *
        (C n z * ∏ i, ENNReal.ofReal (z i)⁻¹) * undampedWeight n z) :=
      measurable_bandOrderIntegrand hI (hC n) (show Measurable (undampedWeight n) from measurable_const)
    simp only [undampedWeight,mul_one] at hF ⊢
    simp_rw [add_mul,mul_add]
    rw [lintegral_add_left hF,mul_add]
  · simp

lemma evenBandMass_mono_ennae (I : Set ℝ)
    {C E : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞}
    (h : ∀ n, C n ≤ᵐ[positiveBox n] E n) :
    evenBandMass I C undampedWeight ≤ evenBandMass I E undampedWeight := by
  apply ENNReal.tsum_le_tsum
  intro n
  split_ifs
  · unfold bandOrder
    apply mul_le_mul_right
    apply lintegral_mono_ae
    filter_upwards [h n] with z hz
    exact mul_le_mul_left (mul_le_mul_right (mul_le_mul_left hz _) _) _
  · exact le_rfl

theorem common_density_normalization_of_ignores {F : Kernel} {b c L : ℝ}
    (hL : 0 < L) (hm : ∀ n, Measurable (F n))
    (hIgnore : ignoresLargeAE F L) (hf : cutoffCost L F < ∞)
    (hc : 0 ≤ c) (hd : commonTailDensity F b c) :
    ENNReal.ofReal (2*c) = ENNReal.ofReal (poissonConstant/L) * cutoffCost L F := by
  have hs := allLaplace_scaled_tendsto_common_tail hm hc hd
    (locally_finite_of_cutoffCost_and_ignores hL hm hIgnore hf b)
  have he := ENNReal.tendsto_ofReal (large_atom_limit hL)
  have ht := ENNReal.Tendsto.mul he (Or.inr hf.ne)
    (cutoffLaplace_tendsto_cost L hm hf) (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_nhds_unique hs
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s h
  have hp : 0 < s := h
  simp only [allLaplace_eq_cutoff_exp_of_ignores hL hp hm hIgnore, ENNReal.ofReal_mul hp.le, mul_assoc]

theorem half_cost_tail_density {F : Kernel}
    (hm : ∀ n, Measurable (F n)) (hn : positiveNonneg F) (hl : positiveLevel F 1)
    (hIgnore : ignoresLargeAE F (1/2)) (hFin : cutoffCost (1/2) F < ∞) :
    commonTailDensity F 1 (poissonConstant * (cutoffCost (1/2) F).toReal) := by
  let hL : LocalPositive F 1 := ⟨hm,hn,hl,
    locally_finite_of_cutoffCost_and_ignores (by norm_num : 0 < (1/2:ℝ)) hm hIgnore hFin⟩
  obtain ⟨c,hc,hTail⟩ := commonTailRule_verified F 1 zero_lt_one le_rfl hL
  have h := common_density_normalization_of_ignores (by norm_num : 0 < (1/2:ℝ)) hm hIgnore hFin hc hTail
  have hh := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hc), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg poissonConstant_pos.le (by norm_num))] at hh
  have he : c = poissonConstant*(cutoffCost (1/2) F).toReal := by linarith only [hh]
  simpa only [← he] using hTail

lemma ofReal_signed_decompose {h d : ℝ} (hh : 0 ≤ h) (hg : 0 ≤ h-d) :
    ENNReal.ofReal h + ENNReal.ofReal (-d) =
      ENNReal.ofReal (h-d) + ENNReal.ofReal d := by
  by_cases hd : d ≥ 0
  · have he : ENNReal.ofReal (-d) = 0 := ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hd)
    rw [he,add_zero,← ENNReal.ofReal_add hg hd]
    congr 1; ring
  · have hd' := le_of_not_ge hd
    have he : ENNReal.ofReal d = 0 := ENNReal.ofReal_eq_zero.mpr hd'
    rw [he,add_zero,← ENNReal.ofReal_add hh (neg_nonneg.mpr hd'),sub_eq_add_neg]

theorem half_cost_difference_eq_signed_parts {H D : Kernel}
    (hmH : ∀ n, Measurable (H n)) (hmD : ∀ n, Measurable (D n))
    (hnH : positiveNonneg H) (hnG : positiveNonneg (subtractKernel H D))
    (hFinH : cutoffCost (1/2) H < ∞) (hFinG : cutoffCost (1/2) (subtractKernel H D) < ∞) :
    halfCostDifference H D =
      (cutoffCost (1/2) D).toReal - (cutoffCost (1/2) (negKernel D)).toReal := by
  let μ := cutoffAxis (1/2)
  let w := laplaceWeight 0
  have hc (n : ℕ) := cutoffBox_le_positiveBox (1/2) n
  have hD : cutoffCost (1/2) D ≤ cutoffCost (1/2) H := by
    apply weightedSpectrum_mono_ae
    intro n
    filter_upwards [ae_mono (hc n) (hnG n)] with z hz
    apply ENNReal.ofReal_le_ofReal
    exact sub_nonneg.mp hz
  have hN : cutoffCost (1/2) (negKernel D) ≤ cutoffCost (1/2) (subtractKernel H D) := by
    apply weightedSpectrum_mono_ae
    intro n
    filter_upwards [ae_mono (hc n) (hnH n)] with z hz
    apply ENNReal.ofReal_le_ofReal
    change -D n z ≤ H n z-D n z
    linarith
  have hEq : cutoffCost (1/2) H + cutoffCost (1/2) (negKernel D) =
      cutoffCost (1/2) (subtractKernel H D) + cutoffCost (1/2) D := by
    change weightedSpectrum μ w (ennKernel H) + weightedSpectrum μ w (ennKernel (negKernel D)) =
      weightedSpectrum μ w (ennKernel (subtractKernel H D)) + weightedSpectrum μ w (ennKernel D)
    have hW : Measurable w := measurable_laplaceWeight 0
    have hHm (n : ℕ) : Measurable (ennKernel H n) := (hmH n).ennreal_ofReal
    have hGm (n : ℕ) : Measurable (ennKernel (subtractKernel H D) n) :=
      (measurable_subtractKernel hmH hmD n).ennreal_ofReal
    rw [← weightedSpectrum_add μ hW hHm,← weightedSpectrum_add μ hW hGm]
    apply weightedSpectrum_ae_eq
    intro n
    filter_upwards [ae_mono (hc n) (hnH n),ae_mono (hc n) (hnG n)] with z hz hz'
    exact ofReal_signed_decompose hz hz'
  have h := congrArg ENNReal.toReal hEq
  rw [ENNReal.toReal_add hFinH.ne (hN.trans_lt hFinG).ne,
    ENNReal.toReal_add hFinG.ne (hD.trans_lt hFinH).ne] at h
  unfold halfCostDifference
  linarith

theorem signed_half_cost_lower_evenBand {H D : Kernel}
    (hmH : ∀ n, Measurable (H n)) (hmD : ∀ n, Measurable (D n))
    (hnH : positiveNonneg H) (hnG : positiveNonneg (subtractKernel H D))
    (hlH : positiveLevel H 1) (hlG : positiveLevel (subtractKernel H D) 1)
    (hiH : ignoresLargeAE H (1/2)) (hiG : ignoresLargeAE (subtractKernel H D) (1/2))
    (hfH : cutoffCost (1/2) H < ∞) (hfG : cutoffCost (1/2) (subtractKernel H D) < ∞)
    {h : ℝ} (hh : 0 < h) (hh' : h < 1/2) :
    ENNReal.ofReal (poissonConstant * halfCostDifference H D * h) ≤
      evenBandMass (Ioo 1 (1+h)) (ennKernel D) undampedWeight := by
  let G := subtractKernel H D
  let I := Ioo (1:ℝ) (1+h)
  have hi : MeasurableSet I := measurableSet_Ioo
  have h₁ : I ⊆ Ioi 1 := Ioo_subset_Ioi_self
  have h₂ : I ⊆ Iic (1+h) := fun _ ht => ht.2.le
  have hH := (half_cost_tail_density hmH hnH hlH hiH hfH I (1+h) hi h₁ h₂).1
  have hG := (half_cost_tail_density (measurable_subtractKernel hmH hmD) hnG hlG hiG hfG
    I (1+h) hi h₁ h₂).1
  have hM : evenBandMass I (ennKernel H) undampedWeight ≤
      evenBandMass I (ennKernel G) undampedWeight + evenBandMass I (ennKernel D) undampedWeight := by
    have hGm (n : ℕ) : Measurable (ennKernel G n) := (measurable_subtractKernel hmH hmD n).ennreal_ofReal
    rw [← evenBandMass_add hi hGm]
    apply evenBandMass_mono_ennae
    intro n
    exact ae_of_all _ (fun z => by
      change ENNReal.ofReal (H n z) ≤ ENNReal.ofReal (H n z-D n z) + ENNReal.ofReal (D n z)
      calc
        _ = ENNReal.ofReal (H n z-D n z+D n z) := by rw [sub_add_cancel]
        _ ≤ _ := ENNReal.ofReal_add_le)
  rw [hH,hG,show (volume : Measure ℝ) I = ENNReal.ofReal h from by
    rw [Real.volume_Ioo]; congr 1; ring,
    ← ENNReal.ofReal_mul (mul_nonneg poissonConstant_pos.le ENNReal.toReal_nonneg),
    ← ENNReal.ofReal_mul (mul_nonneg poissonConstant_pos.le ENNReal.toReal_nonneg)] at hM
  have hM' := tsub_le_iff_left.mpr hM
  rw [← ENNReal.ofReal_sub _ (mul_nonneg
    (mul_nonneg poissonConstant_pos.le ENNReal.toReal_nonneg) hh.le)] at hM'
  unfold halfCostDifference
  rw [show poissonConstant * ((cutoffCost (1/2) H).toReal -
      (cutoffCost (1/2) (subtractKernel H D)).toReal) * h =
      poissonConstant * (cutoffCost (1/2) H).toReal * h -
        poissonConstant * (cutoffCost (1/2) (subtractKernel H D)).toReal * h by ring]
  exact hM'

#print axioms common_density_normalization_of_ignores
#print axioms half_cost_tail_density
#print axioms half_cost_difference_eq_signed_parts
#print axioms signed_half_cost_lower_evenBand

end
end GreavesMarkedBudget
