import GreavesSeedConvolutionDensity

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators
noncomputable section
namespace GreavesSupport

def expMomentBelow (μ : Measure ℝ) (b c : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Iic b, ENNReal.ofReal (Real.exp (c*x)) ∂μ

def upperExpPart (μ : Measure ℝ) (a c b R : ℝ) (t : ℝ) : ℝ≥0∞ :=
  (μ.restrict (Ioc b R)).withDensity
    (fun x => shiftedExpDensity a c x t) univ

lemma expMomentBelow_finite (μ : Measure ℝ) (b c : ℝ) (hc : 0 ≤ c)
    (hμ : μ (Iic b) ≠ ∞) : expMomentBelow μ b c ≠ ∞ := by
  have hbound : expMomentBelow μ b c ≤ ENNReal.ofReal (Real.exp (c*b)) * μ (Iic b) := by
    unfold expMomentBelow
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Iic (a := b))] with x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hc))
  exact (hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.lt_top)).ne

theorem shiftedExpDensity_integral_lower (μ : Measure ℝ) (a c b t : ℝ)
    (ha : 0 ≤ a) (ht : b < t) :
    (∫⁻ x in Iic b, shiftedExpDensity a c x t ∂μ) =
      ENNReal.ofReal (a * Real.exp (-c*t)) * expMomentBelow μ b c := by
  unfold expMomentBelow
  rw [← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Iic (a := b))] with x hx
  have h : x < t := lt_of_le_of_lt hx ht
  unfold shiftedExpDensity
  rw [Set.indicator_of_mem (show t ∈ Ioi x from h),
    ← ENNReal.ofReal_mul (mul_nonneg ha (Real.exp_nonneg _))]
  congr 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem shiftedExpDensity_integral_cut (μ : Measure ℝ) (a c R t : ℝ) (ht : t ≤ R) :
    (∫⁻ x, shiftedExpDensity a c x t ∂μ) =
      ∫⁻ x in Iic R, shiftedExpDensity a c x t ∂μ := by
  rw [← lintegral_indicator measurableSet_Iic]
  apply lintegral_congr
  intro x
  by_cases hx : x ≤ R
  · rw [Set.indicator_of_mem (show x ∈ Iic R from hx)]
  · rw [Set.indicator_of_notMem (show x ∉ Iic R from hx), shiftedExpDensity,
      Set.indicator_of_notMem (show t ∉ Ioi x from not_lt.mpr (ht.trans (le_of_not_ge hx)))]

theorem restrict_Iic_split (μ : Measure ℝ) {b R : ℝ} (h : b ≤ R) :
    μ.restrict (Iic R) = μ.restrict (Iic b) + μ.restrict (Ioc b R) := by
  rw [← Measure.restrict_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, Iic_union_Ioc_eq_Iic h]

/-- On the tail, the part of the exponential convolution from x≤b
is exactly a constant times exp(-ct). All remaining dependence is on
the input measure restricted to (b,R], where the measures to be
subtracted agree. -/
theorem conv_expSeedTail_density_split (μ : Measure ℝ) [SFinite μ]
    (a c b R : ℝ) (ha : 0 ≤ a) {I : Set ℝ}
    (hI : MeasurableSet I) (hsub : I ⊆ Ioc b R) :
    (μ ∗ expSeedTail a c) I =
      (∫⁻ t in I, ENNReal.ofReal (a * Real.exp (-c*t)) * expMomentBelow μ b c) +
        ∫⁻ t in I, ∫⁻ x in Ioc b R, shiftedExpDensity a c x t ∂μ := by
  rw [conv_expSeedTail_density μ a c ha, withDensity_apply _ hI,
    ← lintegral_add_left (by unfold expMomentBelow; fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) hI] with t ht
  have hh := hsub ht
  rw [shiftedExpDensity_integral_cut μ a c R t hh.2,
    restrict_Iic_split μ (hh.1.le.trans hh.2), lintegral_add_measure,
    shiftedExpDensity_integral_lower _ _ _ _ _ ha hh.1]

theorem laplace_conv (μ ν : Measure ℝ) [SFinite ν] (s : ℝ) :
    laplace (μ ∗ ν) s = laplace μ s * laplace ν s := by
  let W (x : ℝ) := ENNReal.ofReal (Real.exp (-s*x))
  have hm : Measurable W := by unfold W; fun_prop
  change (∫⁻ t, W t ∂μ ∗ ν) = (∫⁻ t, W t ∂μ) * ∫⁻ t, W t ∂ν
  rw [Measure.lintegral_conv hm, ← lintegral_mul_const _ hm]
  apply lintegral_congr
  intro x
  rw [← lintegral_const_mul _ hm]
  apply lintegral_congr
  intro y
  unfold W
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

theorem positive_conv_of_positive (μ ν : Measure ℝ) [SFinite ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x) : ∀ᵐ x ∂μ ∗ ν, 0 ≤ x := by
  unfold Measure.conv
  rw [ae_map_iff (by fun_prop : AEMeasurable (fun p : ℝ × ℝ => p.1+p.2) (μ.prod ν))
    (p := fun t : ℝ => 0 ≤ t) (measurableSet_le measurable_const measurable_id)]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const (by fun_prop))).2
  filter_upwards [hμ] with _ h
  filter_upwards [hν] with _ h'
  exact add_nonneg h h'

/-- Resolvent identity for the explicit exponential kernel. -/
theorem expSeedTail_inverse (a : ℝ) (ha : 0 ≤ a) :
    expSeedTail a a + expSeedTail a a ∗ expSeedTail a 0 = expSeedTail a 0 := by
  have hpos := expSeedTail_nonnegative a a
  have hpos' := expSeedTail_nonnegative a 0
  have hl (s : ℝ) (hs : 0 < s) :
      laplace (expSeedTail a a + expSeedTail a a ∗ expSeedTail a 0) s =
        laplace (expSeedTail a 0) s := by
    have hs' : 0 < s+a := add_pos_of_pos_of_nonneg hs ha
    rw [laplace_add, laplace_conv, laplace_expSeedTail a a s ha hs',
      laplace_expSeedTail a 0 s ha (by simpa using hs), add_zero,
      ← ENNReal.ofReal_mul (div_nonneg ha hs'.le),
      ← ENNReal.ofReal_add (div_nonneg ha hs'.le)
        (mul_nonneg (div_nonneg ha hs'.le) (div_nonneg ha hs.le))]
    congr 1
    field_simp
  have hRf : laplace (expSeedTail a 0) 1 ≠ ∞ := by
    rw [laplace_expSeedTail a 0 1 ha (by norm_num)]
    exact ENNReal.ofReal_ne_top
  exact positive_eq_of_laplace_integer _ _
    (by rw [ae_add_measure_iff]; exact ⟨hpos,positive_conv_of_positive _ _ hpos hpos'⟩)
    hpos' (by rw [hl 1 (by norm_num)]; exact hRf) hRf (fun n => hl _ (by positivity))

#print axioms shiftedExpDensity_integral_lower
#print axioms conv_expSeedTail_density_split
#print axioms expSeedTail_inverse

end GreavesSupport
