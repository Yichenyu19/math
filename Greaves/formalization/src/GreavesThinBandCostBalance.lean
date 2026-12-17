import GreavesThinBandPositiveBound
import GreavesBalance

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped Topology ENNReal BigOperators
noncomputable section
namespace GreavesQuadratic

def singletonThinRealCost (D : Kernel) (x : ℝ) : ℝ :=
  max (kernelSingleton D x) 0 / (x*(1-x))

lemma singletonThinRealCost_ae_nonneg (D : Kernel) :
    ∀ᵐ x ∂openWindowBase (1/2), 0 ≤ singletonThinRealCost D x := by
  filter_upwards [ae_restrict_mem (μ := volume)
    (show MeasurableSet (Ioo (0:ℝ) (1/2)) from measurableSet_Ioo)] with x hx
  unfold singletonThinRealCost
  exact div_nonneg (le_max_right _ _) (mul_nonneg hx.1.le (by linarith [hx.2]))

/-- The positive-part singleton cost is integrable when it is ac dominated
by the finite first-order balance density. -/
lemma singletonThinRealCost_integrable_of_upper {D : Kernel}
    (hD : ∀ n, Measurable (D n)) {g M : ℝ → ℝ}
    (hde : ∀ᵐ x ∂openWindowBase (1/2), kernelSingleton D x ≤ g x)
    (hg : ∀ᵐ x ∂openWindowBase (1/2),
      0 ≤ g x/x ∧ g x/x ≤ poissonConstant * M x)
    (hI : Integrable (fun x => M x/(1-x)) (openWindowBase (1/2))) :
    Integrable (singletonThinRealCost D) (openWindowBase (1/2)) := by
  have hc : Measurable (kernelSingleton D) := (hD 1).comp (by fun_prop)
  have hm : Measurable (singletonThinRealCost D) := by unfold singletonThinRealCost; fun_prop
  apply (hI.const_mul poissonConstant).mono' hm.aestronglyMeasurable
  have hmem : ∀ᵐ x ∂openWindowBase (1/2), x ∈ Ioo (0:ℝ) (1/2) :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hde,hg,hmem,singletonThinRealCost_ae_nonneg D] with x hd hx hmem hn
  have hgn : 0 ≤ g x := by simpa using (le_div_iff₀ hmem.1).mp hx.1
  have hMx : max (kernelSingleton D x) 0 ≤ g x := max_le hd hgn
  have hpos : 0 < 1-x := by linarith [hmem.2]
  rw [Real.norm_of_nonneg hn]
  unfold singletonThinRealCost
  calc
    _ = (max (kernelSingleton D x) 0 / x)/(1-x) := by field_simp [hmem.1.ne',hpos.ne']
    _ ≤ (g x/x)/(1-x) := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hMx hmem.1.le) hpos.le
    _ ≤ (poissonConstant * M x)/(1-x) := div_le_div_of_nonneg_right hx.2 hpos.le
    _ = _ := by ring

/-- Real signed half-cost upper bound from the exact common tail of two
positive comparison kernels and the thin positive-part band majorant.
The empty value of D is allowed to be negative. -/
theorem signed_half_cost_le_singletonThinRealCost {H D : Kernel}
    (hmH : ∀ n, Measurable (H n)) (hmD : ∀ n, Measurable (D n))
    (hnH : positiveNonneg H) (hnG : positiveNonneg (subtractKernel H D))
    (hlH : positiveLevel H 1) (hlG : positiveLevel (subtractKernel H D) 1)
    (hiH : ignoresLargeAE H (1/2)) (hiG : ignoresLargeAE (subtractKernel H D) (1/2))
    (hfH : cutoffCost (1/2) H < ∞) (hfG : cutoffCost (1/2) (subtractKernel H D) < ∞)
    (hiD : ignoresLargeAE D (1/2)) (hMany : nonpos_at_many_small D)
    (hInt : Integrable (singletonThinRealCost D) (openWindowBase (1/2))) :
    (cutoffCost (1/2) D).toReal - (cutoffCost (1/2) (negKernel D)).toReal ≤
      (∫ x, max (kernelSingleton D x) 0/(x*(1-x)) ∂openWindowBase (1/2)) / poissonConstant := by
  let M := ∫ x, singletonThinRealCost D x ∂openWindowBase (1/2)
  have hMn : 0 ≤ M := integral_nonneg_of_ae (singletonThinRealCost_ae_nonneg D)
  have hM : ENNReal.ofReal M =
      ∫⁻ x in thinSmall, singletonThinCost D x :=
    ofReal_integral_eq_lintegral_ofReal hInt (singletonThinRealCost_ae_nonneg D)
  have hSmall (h : ℝ) (hp : 0 < h) (hh : h < 1/2) :
      poissonConstant * halfCostDifference H D ≤ M + 2*h*emptyPositive D := by
    have hl := signed_half_cost_lower_evenBand hmH hmD hnH hnG hlH hlG hiH hiG hfH hfG hp hh
    have hu := evenBandMass_positive_thin_le hmD hiD hMany hp hh
    have hb := hl.trans hu
    have hQ : 0 ≤ M + 2*h*emptyPositive D := by unfold emptyPositive; positivity
    rw [← hM, ← ENNReal.ofReal_mul hp.le,
      ← ENNReal.ofReal_add (mul_nonneg hp.le hMn)
        (by unfold emptyPositive; positivity)] at hb
    have hR : 0 ≤ h*M + 2*h^2*emptyPositive D := by unfold emptyPositive; positivity
    have hR' := (ENNReal.ofReal_le_ofReal_iff hR).1 hb
    apply le_of_mul_le_mul_right _ hp
    calc
      _ ≤ _ := hR'
      _ = _ := by ring
  have hTc : Continuous (fun h : ℝ => M + 2*h*emptyPositive D) := by fun_prop
  have hT : Tendsto (fun h : ℝ => M + 2*h*emptyPositive D) (𝓝[>] (0:ℝ)) (𝓝 M) := by
    simpa using (hTc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hp : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
  have hh : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h < 1/2 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  have hFin : poissonConstant * halfCostDifference H D ≤ M := ge_of_tendsto hT
    (by filter_upwards [hp,hh] with h hp hh; exact hSmall h hp hh)
  rw [← half_cost_difference_eq_signed_parts hmH hmD hnH hnG hfH hfG]
  apply (le_div_iff₀ poissonConstant_pos).mpr
  simpa [mul_comm, M, singletonThinRealCost] using hFin

/-- Interface for the b-wise balance argument: the thin-band comparison
provides the missing direction, and the already proved balance lemma
turns the two scalar bounds into pointwise equality. -/
theorem balance_from_positive_thin_band {H D : Kernel}
    (hmH : ∀ n, Measurable (H n)) (hmD : ∀ n, Measurable (D n))
    (hnH : positiveNonneg H) (hnG : positiveNonneg (subtractKernel H D))
    (hlH : positiveLevel H 1) (hlG : positiveLevel (subtractKernel H D) 1)
    (hiH : ignoresLargeAE H (1/2)) (hiG : ignoresLargeAE (subtractKernel H D) (1/2))
    (hfH : cutoffCost (1/2) H < ∞) (hfG : cutoffCost (1/2) (subtractKernel H D) < ∞)
    (hiD : ignoresLargeAE D (1/2)) (hMany : nonpos_at_many_small D)
    {M g : ℝ → ℝ} (hgm : AEMeasurable g (openWindowBase (1/2)))
    (hM : ∀ᵐ x ∂openWindowBase (1/2), 0 ≤ M x)
    (hg : ∀ᵐ x ∂openWindowBase (1/2), 0 ≤ g x / x ∧ g x / x ≤ poissonConstant * M x)
    (hd : ∀ᵐ x ∂openWindowBase (1/2), kernelSingleton D x ≤ g x)
    (hInt : Integrable (fun x => M x/(1-x)) (openWindowBase (1/2)))
    (hUpper : (∫ x, M x/(1-x) ∂openWindowBase (1/2)) ≤
      (cutoffCost (1/2) D).toReal - (cutoffCost (1/2) (negKernel D)).toReal) :
    (∀ᵐ x ∂openWindowBase (1/2), g x = max (kernelSingleton D x) 0 ∧
      M x = g x/(poissonConstant*x)) ∧
      Integrable (fun x => g x/x) (openWindowBase (1/2)) ∧
      (∫ x, M x/(1-x) ∂openWindowBase (1/2)) =
        (cutoffCost (1/2) D).toReal - (cutoffCost (1/2) (negKernel D)).toReal := by
  have hdm : AEMeasurable (kernelSingleton D) (openWindowBase (1/2)) :=
    ((hmD 1).comp (by fun_prop)).aemeasurable
  have hIntD := singletonThinRealCost_integrable_of_upper hmD hd hg hInt
  have hLower := signed_half_cost_le_singletonThinRealCost
    hmH hmD hnH hnG hlH hlG hiH hiG hfH hfG hiD hMany hIntD
  exact balance_of_upper_lower poissonConstant_pos hgm hdm hM hg hd hInt hLower hUpper

#print axioms balance_from_positive_thin_band
#print axioms singletonThinRealCost_integrable_of_upper
#print axioms signed_half_cost_le_singletonThinRealCost

end GreavesQuadratic
