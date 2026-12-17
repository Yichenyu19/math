import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

open Filter MeasureTheory Set
open scoped Topology ENNReal
noncomputable section
namespace GreavesSupport

abbrev UnitInterval := Icc (0 : ℝ) 1

private theorem continuousMap_integrable_finite {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (f : C(X,ℝ)) : Integrable (fun x => f x) μ :=
  (integrable_const ‖f‖).mono' f.continuous.aestronglyMeasurable
    (Eventually.of_forall f.norm_coe_le_norm)

private theorem continuous_integral_continuousMap {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] : Continuous (fun f : C(X,ℝ) => ∫ x, f x ∂μ) := by
  have hLip : LipschitzWith (Real.toNNReal (μ.real univ)) (fun f : C(X,ℝ) => ∫ x, f x ∂μ) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [dist_eq_norm, dist_eq_norm, ← integral_sub
      (continuousMap_integrable_finite μ f) (continuousMap_integrable_finite μ g)]
    have hcoef : ((μ.real univ).toNNReal : ℝ) = μ.real univ :=
      Real.coe_toNNReal _ (by positivity)
    rw [hcoef]
    rw [mul_comm]
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall (fun x => (f-g).norm_coe_le_norm x)
  exact hLip.continuous

/-- Real Hausdorff moment uniqueness on the closed unit interval. -/
theorem unitInterval_eq_of_moments (μ ν : Measure UnitInterval) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ n : ℕ, (∫ x : UnitInterval, (x : ℝ)^n ∂μ) = ∫ x : UnitInterval, (x : ℝ)^n ∂ν) :
    μ = ν := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let Cset : Set C(UnitInterval, ℝ) :=
    {g | (∫ x, g x ∂μ) = ∫ x, g x ∂ν}
  have hc : IsClosed Cset := isClosed_eq
    (continuous_integral_continuousMap μ) (continuous_integral_continuousMap ν)
  have hp : (polynomialFunctions (Icc (0:ℝ) 1) : Set C(UnitInterval,ℝ)) ⊆ Cset := by
    rw [polynomialFunctions_coe]
    rintro _ ⟨p,rfl⟩
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have h (m : Measure UnitInterval) [IsFiniteMeasure m] :
          (∫ x, (Polynomial.toContinuousMapOnAlgHom _ (p+q)) x ∂m) =
            (∫ x, (Polynomial.toContinuousMapOnAlgHom _ p) x ∂m) +
              ∫ x, (Polynomial.toContinuousMapOnAlgHom _ q) x ∂m := by
        rw [map_add]
        exact integral_add (continuousMap_integrable_finite m _) (continuousMap_integrable_finite m _)
      change (∫ x, (Polynomial.toContinuousMapOnAlgHom _ (p+q)) x ∂μ) = _
      rw [h μ, h ν]
      exact congrArg₂ (·+·) hp hq
    | monomial n c =>
      change (∫ x : UnitInterval, (Polynomial.monomial n c).eval (x : ℝ) ∂μ) =
        ∫ x : UnitInterval, (Polynomial.monomial n c).eval (x : ℝ) ∂ν
      simp only [Polynomial.eval_monomial, integral_const_mul]
      rw [h n]
  let fc : C(UnitInterval,ℝ) := ⟨f, f.continuous⟩
  have hfcl : fc ∈ closure (polynomialFunctions (Icc (0:ℝ) 1) : Set C(UnitInterval,ℝ)) :=
    continuousMap_mem_polynomialFunctions_closure 0 1 fc
  exact closure_minimal hp hc hfcl

def expClamp (t : ℝ) : UnitInterval :=
  ⟨Real.exp (-(max t 0)), Real.exp_nonneg _, by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr (le_max_right t 0))⟩

theorem measurable_expClamp : Measurable expClamp := by
  refine Measurable.subtype_mk ?_
  change Measurable (fun t : ℝ => Real.exp (-(max t 0)))
  fun_prop

/-- For finite measures supported on [0,∞), all real exponential moments
at nonnegative integers determine the measure. -/
theorem positive_finite_eq_of_exponential_moments (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμ : ∀ᵐ t ∂μ, 0 ≤ t) (hν : ∀ᵐ t ∂ν, 0 ≤ t)
    (h : ∀ n : ℕ, (∫ t, Real.exp (-(n:ℝ)*t) ∂μ) = ∫ t, Real.exp (-(n:ℝ)*t) ∂ν) : μ = ν := by
  have htrans (m : Measure ℝ) (hm : ∀ᵐ t ∂m, 0 ≤ t) (n : ℕ) :
      (∫ x : UnitInterval, (x : ℝ)^n ∂m.map expClamp) = ∫ t, Real.exp (-(n:ℝ)*t) ∂m := by
    rw [integral_map measurable_expClamp.aemeasurable (by fun_prop)]
    apply integral_congr_ae
    filter_upwards [hm] with t ht
    change (Real.exp (-(max t 0)))^n = _
    rw [max_eq_left ht, ← Real.exp_nat_mul]
    congr 1
    ring
  have hmapped : μ.map expClamp = ν.map expClamp := by
    apply unitInterval_eq_of_moments
    intro n
    rw [htrans μ hμ, htrans ν hν]
    exact h n
  let G (x : UnitInterval) : ℝ := -Real.log x
  have hG : Measurable G := by unfold G; fun_prop
  have hback (m : Measure ℝ) (hm : ∀ᵐ t ∂m, 0 ≤ t) : (m.map expClamp).map G = m := by
    rw [Measure.map_map hG measurable_expClamp]
    calc
      _ = m.map id := by
        apply Measure.map_congr
        filter_upwards [hm] with t ht
        simp [G, expClamp, max_eq_left ht]
      _ = _ := Measure.map_id
  rw [← hback μ hμ, hmapped, hback ν hν]

def laplace (μ : Measure ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (Real.exp (-s*t)) ∂μ

private def tiltWeight (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-t))

theorem laplace_of_tilt (μ : Measure ℝ) (s : ℝ) :
    laplace (μ.withDensity tiltWeight) s = laplace μ (s+1) := by
  unfold laplace tiltWeight
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  apply lintegral_congr
  intro t
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

/-- Real Laplace uniqueness, using only the integer arguments 1,2,… and
the finite exponential tilt. It applies to locally finite, infinite measures. -/
theorem positive_eq_of_laplace_integer (μ ν : Measure ℝ)
    (hμ : ∀ᵐ t ∂μ, 0 ≤ t) (hν : ∀ᵐ t ∂ν, 0 ≤ t)
    (hfμ : laplace μ 1 ≠ ∞) (hfν : laplace ν 1 ≠ ∞)
    (h : ∀ n : ℕ, laplace μ ((n:ℝ)+1) = laplace ν ((n:ℝ)+1)) : μ = ν := by
  have hfin (m : Measure ℝ) (hm : laplace m 1 ≠ ∞) :
      IsFiniteMeasure (m.withDensity tiltWeight) :=
    isFiniteMeasure_withDensity (by simpa [laplace, tiltWeight] using hm)
  letI := hfin μ hfμ
  letI := hfin ν hfν
  have hpos (m : Measure ℝ) (hm : ∀ᵐ t ∂m, 0 ≤ t) :
      ∀ᵐ t ∂m.withDensity tiltWeight, 0 ≤ t :=
    hm.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have ht : μ.withDensity tiltWeight = ν.withDensity tiltWeight := by
    apply positive_finite_eq_of_exponential_moments _ _ (hpos μ hμ) (hpos ν hν)
    intro n
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => Real.exp_nonneg _)
        (by fun_prop), integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun t => Real.exp_nonneg _) (by fun_prop)]
    change (laplace (μ.withDensity tiltWeight) n).toReal = (laplace (ν.withDensity tiltWeight) n).toReal
    rw [laplace_of_tilt, laplace_of_tilt, h n]
  let g (t : ℝ) := ENNReal.ofReal (Real.exp t)
  have hg (m : Measure ℝ) : (m.withDensity tiltWeight).withDensity g = m := by
    rw [← withDensity_mul m (by unfold tiltWeight; fun_prop) (by unfold g; fun_prop)]
    have hgood : tiltWeight * g = fun _ => 1 := by
      funext t
      change ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal (Real.exp t) = 1
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact ENNReal.ofReal_one
    rw [hgood, withDensity_const, one_smul]
  rw [← hg μ, ht, hg ν]

#print axioms positive_eq_of_laplace_integer
#print axioms unitInterval_eq_of_moments
#print axioms positive_finite_eq_of_exponential_moments

end GreavesSupport

#print axioms GreavesSupport.continuousMap_integrable_finite

#print axioms GreavesSupport.continuous_integral_continuousMap
