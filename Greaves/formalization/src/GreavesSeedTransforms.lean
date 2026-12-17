import GreavesLaplaceUniqueness
import GreavesDampedLaplace
import GreavesDampedSpectrumBridge
import Mathlib.Analysis.Normed.Algebra.Exponential

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators
noncomputable section
namespace GreavesSupport

def dampedAxis (a : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
    (fun x => ENNReal.ofReal (damp a x / x))

instance (a : ℝ) : SigmaFinite (dampedAxis a) := by unfold dampedAxis; infer_instance

lemma dampedAxis_nonnegative (a : ℝ) : ∀ᵐ t ∂dampedAxis a, 0 ≤ t := by
  have h : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), 0 ≤ t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => (mem_Ioi.mp ht).le
  exact h.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

lemma laplace_dampedAxis (a s : ℝ) (ha : 0 ≤ a) (hs : 0 < s) :
    laplace (dampedAxis a) s = ENNReal.ofReal (Real.log ((s+a)/s)) := by
  unfold laplace dampedAxis
  rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold damp; fun_prop) (by fun_prop)]
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let F (x : ℝ) := Real.exp (-s*x) * (damp a x / x)
  have hm : Measurable F := by unfold F damp; fun_prop
  have hnon : ∀ᵐ x ∂μ, 0 ≤ F x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
    exact mul_nonneg (Real.exp_nonneg _) (div_nonneg (damp_nonneg a x ha hx.le) hx.le)
  have hInt : Integrable F μ := by
    have hE : Integrable (fun x : ℝ => Real.exp (-s*x)) μ :=
      integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0
    apply (hE.const_mul a).mono' hm.aestronglyMeasurable
    filter_upwards [hnon, ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hn hx
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_left ((div_le_iff₀ hx).2 (damp_le a x)) (Real.exp_nonneg _)).trans_eq
      (mul_comm _ _)
  have hEq : (∫⁻ x, ((fun x => ENNReal.ofReal (damp a x / x)) *
      (fun t => ENNReal.ofReal (Real.exp (-s*t)))) x ∂μ) =
        ∫⁻ x, ENNReal.ofReal (F x) ∂μ := by
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (damp a x / x) * ENNReal.ofReal (Real.exp (-s*x)) = _
    rw [mul_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [hEq, ← ofReal_integral_eq_lintegral_ofReal hInt hnon]
  exact congrArg ENNReal.ofReal (damp_density_laplace a s ha hs)

def seedDegree (ν : Measure ℝ) (n : ℕ) : Measure ℝ :=
  ((n.factorial : ℝ≥0∞)⁻¹) •
    (tupleMeasure ν n).map (fun z : Fin n → ℝ => ∑ i, z i)

def seedParity (ν : Measure ℝ) (r : ℕ) : Measure ℝ :=
  Measure.sum (fun n => if n % 2 = r then seedDegree ν n else 0)

def seedFull (ν : Measure ℝ) : Measure ℝ := Measure.sum (seedDegree ν)

theorem laplace_seedDegree (ν : Measure ℝ) [SigmaFinite ν] (s : ℝ) (n : ℕ) :
    laplace (seedDegree ν n) s = ((n.factorial : ℝ≥0∞)⁻¹) * (laplace ν s)^n := by
  let f (x : ℝ) := ENNReal.ofReal (Real.exp (-s*x))
  have hf : Measurable f := by unfold f; fun_prop
  let Y (z : Fin n → ℝ) := ∑ i, z i
  have hY : Measurable Y := by unfold Y; fun_prop
  have hpoint (z : Fin n → ℝ) :
      f (Y z) = GreavesMarkedBudget.tupleDensity n f z := by
    unfold f Y GreavesMarkedBudget.tupleDensity
    rw [Finset.mul_sum, Real.exp_sum]
    exact ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.exp_nonneg _)
  have hden : (∫⁻ z, GreavesMarkedBudget.tupleDensity n f z ∂tupleMeasure ν n) =
      (laplace ν s)^n := by
    have h1 := GreavesMarkedBudget.tupleMeasure_withDensity_const ν f hf n
    have hw (m : Measure (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ≥0∞) :
        m.withDensity g univ = ∫⁻ z, g z ∂m := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hv : ν.withDensity f univ = laplace ν s := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      rfl
    rw [← hw, ← h1, Measure.pi_univ]
    simp [hv]
  unfold seedDegree laplace
  rw [lintegral_smul_measure, lintegral_map hf hY]
  simp_rw [show (∫⁻ z, f (Y z) ∂tupleMeasure ν n) =
    ∫⁻ z, GreavesMarkedBudget.tupleDensity n f z ∂tupleMeasure ν n from lintegral_congr hpoint]
  exact congrArg (((n.factorial : ℝ≥0∞)⁻¹) * ·) hden

theorem laplace_seedParity (ν : Measure ℝ) [SigmaFinite ν] (s : ℝ) (r : ℕ) :
    laplace (seedParity ν r) s =
      ∑' n, if n % 2 = r then ((n.factorial : ℝ≥0∞)⁻¹) * (laplace ν s)^n else 0 := by
  unfold seedParity laplace
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro n
  split_ifs
  · exact laplace_seedDegree ν s n
  · simp

theorem laplace_seedFull (ν : Measure ℝ) [SigmaFinite ν] (s : ℝ) :
    laplace (seedFull ν) s = ∑' n, ((n.factorial : ℝ≥0∞)⁻¹) * (laplace ν s)^n := by
  unfold seedFull laplace
  rw [lintegral_sum_measure]
  exact tsum_congr (laplace_seedDegree ν s)

#print axioms laplace_dampedAxis
#print axioms laplace_seedDegree
#print axioms laplace_seedParity
#print axioms laplace_seedFull

end GreavesSupport
