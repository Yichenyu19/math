import GreavesTailProfiles

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators
noncomputable section
namespace GreavesSupport

def locallyFiniteBelow (μ : Measure ℝ) (R : ℝ) := μ (Iic R) ≠ ∞

theorem conv_expSeedTail_local_bound (μ : Measure ℝ) [SFinite μ]
    (a c R : ℝ) (hc : 0 ≤ c) {I : Set ℝ} (hI : MeasurableSet I) (hs : I ⊆ Iic R) :
    (μ ∗ expSeedTail a c) I ≤ ENNReal.ofReal a * μ (Iic R) * (volume : Measure ℝ) I := by
  by_cases ha : 0 ≤ a
  · rw [conv_expSeedTail_density μ a c ha, withDensity_apply _ hI, ← Measure.restrict_apply_univ (μ := volume),
      ← lintegral_const (μ := volume.restrict I)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) hI] with t ht
    rw [shiftedExpDensity_integral_cut μ a c R t (hs ht),
      ← Measure.restrict_apply_univ (μ := μ), ← lintegral_const (μ := μ.restrict (Iic R))]
    apply lintegral_mono
    intro x
    change shiftedExpDensity a c x t ≤ ENNReal.ofReal a
    by_cases hx : x < t
    · unfold shiftedExpDensity
      rw [Set.indicator_of_mem (show t ∈ Ioi x from hx)]
      apply ENNReal.ofReal_le_ofReal
      have he : Real.exp (-c*(t-x)) ≤ 1 := by
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sub_nonneg.mpr hx.le))
      simpa using mul_le_mul_of_nonneg_left he ha
    · unfold shiftedExpDensity
      rw [Set.indicator_of_notMem (show t ∉ Ioi x from hx)]
      exact bot_le
  · have h0 : ENNReal.ofReal a = 0 := ENNReal.ofReal_eq_zero.mpr (le_of_not_ge ha)
    simp [expSeedTail,h0]

theorem conv_expSeedTail_locallyFiniteBelow (μ : Measure ℝ) [SFinite μ]
    (hμ : ∀ᵐ t ∂μ, 0 ≤ t) (a c R : ℝ) (hc : 0 ≤ c)
    (hf : locallyFiniteBelow μ R) : locallyFiniteBelow (μ ∗ expSeedTail a c) R := by
  have hconvpos := positive_conv_of_positive μ _ hμ (expSeedTail_nonnegative a c)
  have he : (Iic R : Set ℝ) =ᵐ[μ ∗ expSeedTail a c] Icc 0 R := by
    filter_upwards [hconvpos] with t ht
    simp [ht]
  unfold locallyFiniteBelow at hf ⊢
  rw [measure_congr he]
  have hb := conv_expSeedTail_local_bound μ a c R hc (I := Icc 0 R) measurableSet_Icc
    (fun _ ht => ht.2)
  exact (hb.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.lt_top)
    (by simp [Real.volume_Icc]))).ne

def expProfileMass (a c : ℝ) (I : Set ℝ) :=
  ∫⁻ t in I, ENNReal.ofReal (a * Real.exp (-c*t))

/-- Universal two-positive-measure difference formula. If their high parts
agree, the convolution difference on a bounded tail window depends only on
the difference of low exponential moments. This can be used with positive
and negative parts of a signed kernel; every real-valued mass is finite. -/
theorem conv_expSeedTail_difference (μ ν : Measure ℝ) [SFinite μ] [SFinite ν]
    (a c b R : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hμ : locallyFiniteBelow μ R) (hν : locallyFiniteBelow ν R)
    (hAgree : μ.restrict (Ioc b R) = ν.restrict (Ioc b R))
    (I : Set ℝ) (hI : MeasurableSet I) (hs : I ⊆ Ioc b R) :
    ((μ ∗ expSeedTail a c) I).toReal - ((ν ∗ expSeedTail a c) I).toReal =
      (expMomentBelow μ b c).toReal * (expProfileMass a c I).toReal -
        (expMomentBelow ν b c).toReal * (expProfileMass a c I).toReal := by
  let L (m : Measure ℝ) := ∫⁻ t in I, ENNReal.ofReal (a * Real.exp (-c*t)) * expMomentBelow m b c
  let U (m : Measure ℝ) := ∫⁻ t in I, ∫⁻ x in Ioc b R, shiftedExpDensity a c x t ∂m
  have hu : U μ = U ν := by unfold U; rw [hAgree]
  have hm := conv_expSeedTail_density_split μ a c b R ha hI hs
  have hn := conv_expSeedTail_density_split ν a c b R ha hI hs
  change (μ ∗ expSeedTail a c) I = L μ + U μ at hm
  change (ν ∗ expSeedTail a c) I = L ν + U ν at hn
  have hfinite (m : Measure ℝ) [SFinite m] (hf : locallyFiniteBelow m R) :
      (m ∗ expSeedTail a c) I ≠ ∞ :=
    ((conv_expSeedTail_local_bound m a c R hc hI (fun _ ht => (hs ht).2)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.lt_top)
        ((measure_mono hs).trans_lt (by simp [Real.volume_Ioc])))).ne
  have hfa : L μ ≠ ∞ ∧ U μ ≠ ∞ :=
    ENNReal.add_ne_top.mp (hm ▸ hfinite μ hμ)
  have hfb : L ν ≠ ∞ ∧ U ν ≠ ∞ :=
    ENNReal.add_ne_top.mp (hn ▸ hfinite ν hν)
  have hL (m : Measure ℝ) :
      (L m).toReal = (expMomentBelow m b c).toReal * (expProfileMass a c I).toReal := by
    unfold L expProfileMass
    rw [lintegral_mul_const _ (by fun_prop), ENNReal.toReal_mul, mul_comm]
  rw [hm, hn, ENNReal.toReal_add hfa.1 hfa.2, ENNReal.toReal_add hfb.1 hfb.2, hu, hL, hL]
  ring

#print axioms conv_expSeedTail_locallyFiniteBelow
#print axioms conv_expSeedTail_difference

end GreavesSupport
