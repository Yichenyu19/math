import GreavesDampedVolterra
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod

open Filter MeasureTheory Set Real intervalIntegral
open scoped Topology
noncomputable section
namespace GreavesSupport

theorem damp_div_eq_integral (a x : ℝ) (hx : x ≠ 0) :
    damp a x / x = ∫ u in (0:ℝ)..a, exp (-x*u) := by
  let F (u : ℝ) := exp (-x*u) / (-x)
  have hF (u : ℝ) : HasDerivAt F (exp (-x*u)) u := by
    convert (deriv_exp_linear (-x) u).div_const (-x) using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF u)
    ((show Continuous (fun u : ℝ => exp (-x*u)) by fun_prop).intervalIntegrable 0 a)]
  simp [F, damp, mul_comm a x]
  ring

/-- The Laplace transform of the actual damped one-coordinate density on the
positive half-axis. All Fubini interchanges are justified by a product
integrable majorant. -/
theorem damp_density_laplace (a s : ℝ) (ha : 0 ≤ a) (hs : 0 < s) :
    (∫ x in Ioi (0:ℝ), exp (-s*x) * (damp a x / x)) = log ((s+a)/s) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 a)
  have hν : IsFiniteMeasure ν := by
    apply isFiniteMeasure_restrict.mpr
    simp [Real.volume_Ioc]
  let B (p : ℝ × ℝ) := exp (-(s+p.2)*p.1)
  have hmaj : Integrable (fun p : ℝ × ℝ => exp (-s*p.1)) (μ.prod ν) := by
    have h₁ : Integrable (fun x : ℝ => exp (-s*x)) μ :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0
    simpa using h₁.mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ => (1 : ℝ)) ν)
  have hxi : ∀ᵐ p : ℝ × ℝ ∂μ.prod ν, 0 < p.1 :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually
      (ae_restrict_mem (μ := volume) measurableSet_Ioi)
  have hui : ∀ᵐ p : ℝ × ℝ ∂μ.prod ν, 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually
      ((ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := a))).mono
        (fun _ hx => hx.1))
  have hBi : Integrable B (μ.prod ν) := by
    apply hmaj.mono' (by exact (show Measurable B by unfold B; fun_prop).aestronglyMeasurable)
    filter_upwards [hxi,hui] with p hxp hup
    change ‖exp (-(s+p.2)*p.1)‖ ≤ exp (-s*p.1)
    rw [Real.norm_eq_abs, abs_of_nonneg (exp_nonneg _)]
    exact exp_le_exp.mpr (by nlinarith)
  have hF :
      (∫ x, exp (-s*x) * (damp a x / x) ∂μ) = ∫ x, ∫ u, B (x,u) ∂ν ∂μ := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    rw [damp_div_eq_integral a x (mem_Ioi.mp hx).ne', intervalIntegral.integral_of_le ha,
      ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with u
    rw [← exp_add]
    congr 1
    change -s*x + -x*u = -(s+u)*x
    ring
  change (∫ x, exp (-s*x) * (damp a x / x) ∂μ) = _
  rw [hF, integral_integral_swap hBi]
  have hEval : (∫ u, ∫ x, B (x,u) ∂μ ∂ν) = ∫ u, (s+u)⁻¹ ∂ν := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := a))]
      with u hu
    have hsu : 0 < s+u := add_pos_of_pos_of_nonneg hs hu.1.le
    change (∫ x in Ioi (0:ℝ), exp (-(s+u)*x)) = (s+u)⁻¹
    rw [integral_exp_mul_Ioi (neg_neg_of_pos hsu)]
    rw [mul_zero, exp_zero]
    field_simp [hsu.ne']
  rw [hEval, ← intervalIntegral.integral_of_le ha]
  have hCont : ContinuousOn (fun u : ℝ => (s+u)⁻¹) (uIcc 0 a) := by
    refine (continuous_const.add continuous_id).continuousOn.inv₀ ?_
    intro u hu
    rw [uIcc_of_le ha] at hu
    exact (add_pos_of_pos_of_nonneg hs hu.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => log (s+u)) (fun u hu => ?_) hCont.intervalIntegrable]
  · rw [log_div (add_pos_of_pos_of_nonneg hs ha).ne' hs.ne', add_zero]
  · rw [uIcc_of_le ha] at hu
    convert (Real.hasDerivAt_log (add_pos_of_pos_of_nonneg hs hu.1).ne').comp u
      ((hasDerivAt_id u).const_add s) using 1 <;> simp [Function.comp_def]

#print axioms damp_div_eq_integral
#print axioms damp_density_laplace

end GreavesSupport
