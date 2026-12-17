import GreavesCutoffLaplace
import Mathlib.MeasureTheory.Group.Convolution

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 700000

def radialWeightedOrder (μ : Measure ℝ) (w : ℝ → ℝ≥0∞) (n : ℕ)
    (C : (Fin n → ℝ) → ℝ≥0∞) : Measure ℝ :=
  ((n.factorial : ℝ≥0∞)⁻¹) •
    Measure.map total ((GreavesSupport.tupleMeasure μ n).withDensity
      (fun z => C z * tupleDensity n w z))

def radialWeighted (μ : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) : Measure ℝ :=
  Measure.sum (fun n => radialWeightedOrder μ w n (C n))

def radialOrder (ν : Measure ℝ) (K : GreavesQuadratic.Kernel) (n : ℕ) : Measure ℝ :=
  ((n.factorial : ℝ≥0∞)⁻¹) •
    Measure.map total ((GreavesSupport.tupleMeasure ν n).withDensity (GreavesQuadratic.ennKernel K n))

def radialParity (ν : Measure ℝ) (K : GreavesQuadratic.Kernel) (r : ℕ) : Measure ℝ :=
  Measure.sum (fun n => if n % 2 = r then radialOrder ν K n else 0)

def radialKernel (ν : Measure ℝ) (K : GreavesQuadratic.Kernel) : Measure ℝ :=
  Measure.sum (radialOrder ν K)

def inverseWeight (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal t⁻¹

def originalRadial (K : GreavesQuadratic.Kernel) :=
  radialWeighted positiveAxis inverseWeight (GreavesQuadratic.ennKernel K)

def cutoffRadial (b : ℝ) (K : GreavesQuadratic.Kernel) :=
  radialWeighted (cutoffAxis b) inverseWeight (GreavesQuadratic.ennKernel K)

def radialLaplace (μ : Measure ℝ) (s : ℝ) :=
  ∫⁻ t, ENNReal.ofReal (Real.exp (-s*t)) ∂μ

theorem radialWeightedOrder_apply (μ : Measure ℝ) (w : ℝ → ℝ≥0∞) (n : ℕ)
    (C : (Fin n → ℝ) → ℝ≥0∞) {I : Set ℝ} (hI : MeasurableSet I) :
    radialWeightedOrder μ w n C I =
      (n.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ z in total ⁻¹' I, C z * tupleDensity n w z ∂GreavesSupport.tupleMeasure μ n := by
  rw [radialWeightedOrder,Measure.smul_apply,Measure.map_apply measurable_total hI,
    withDensity_apply _ (measurable_total hI)]
  rfl

theorem radialOrder_apply (ν : Measure ℝ) (K : GreavesQuadratic.Kernel) (n : ℕ)
    {I : Set ℝ} (hI : MeasurableSet I) :
    radialOrder ν K n I =
      (n.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ z in total ⁻¹' I, GreavesQuadratic.ennKernel K n z
          ∂GreavesSupport.tupleMeasure ν n := by
  rw [radialOrder,Measure.smul_apply,Measure.map_apply measurable_total hI,
    withDensity_apply _ (measurable_total hI)]
  rfl

lemma radialWeightedOrder_inverse_eq_bandOrder (n : ℕ) (C : (Fin n → ℝ) → ℝ≥0∞)
    {I : Set ℝ} (hI : MeasurableSet I) :
    radialWeightedOrder positiveAxis inverseWeight n C I = bandOrder I n C (undampedWeight n) := by
  rw [radialWeightedOrder_apply _ _ _ _ hI,bandOrder, ← lintegral_indicator (measurable_total hI)]
  apply congrArg (fun x : ℝ≥0∞ => (n.factorial : ℝ≥0∞)⁻¹ * x)
  apply lintegral_congr
  intro z
  unfold tupleDensity inverseWeight undampedWeight
  by_cases hz : total z ∈ I
  · rw [Set.indicator_of_mem (show z ∈ total ⁻¹' I from hz),Set.indicator_of_mem hz,one_mul,mul_one]
  · rw [Set.indicator_of_notMem (show z ∉ total ⁻¹' I from hz),Set.indicator_of_notMem hz,zero_mul,zero_mul]

theorem originalRadial_apply (K : GreavesQuadratic.Kernel) {I : Set ℝ} (hI : MeasurableSet I) :
    originalRadial K I = allBandMass I (GreavesQuadratic.ennKernel K) undampedWeight := by
  rw [originalRadial,radialWeighted,Measure.sum_apply _ hI]
  unfold allBandMass
  exact tsum_congr (fun n => radialWeightedOrder_inverse_eq_bandOrder n _ hI)

theorem radialWeighted_lintegral (μ : Measure ℝ) {w : ℝ → ℝ≥0∞} (hw : Measurable w)
    {C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞} (hC : ∀ n, Measurable (C n))
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t, f t ∂radialWeighted μ w C) = ∑' n : ℕ,
      (n.factorial : ℝ≥0∞)⁻¹ * ∫⁻ z, (C n z * tupleDensity n w z) * f (total z)
        ∂GreavesSupport.tupleMeasure μ n := by
  rw [radialWeighted,lintegral_sum_measure]
  apply tsum_congr
  intro n
  unfold radialWeightedOrder
  have hm : Measurable (fun z : Fin n → ℝ => C n z * tupleDensity n w z) :=
    (hC n).mul (measurable_tupleDensity hw n)
  have ht : Measurable (fun z : Fin n → ℝ => f (total z)) := hf.comp measurable_total
  rw [lintegral_smul_measure,lintegral_map hf measurable_total,
    lintegral_withDensity_eq_lintegral_mul _ hm ht]
  rfl

theorem radialWeighted_laplace (μ : Measure ℝ) (s : ℝ) (K : GreavesQuadratic.Kernel)
    (hm : ∀ n, Measurable (K n)) :
    radialLaplace (radialWeighted μ inverseWeight (GreavesQuadratic.ennKernel K)) s =
      weightedSpectrum μ (laplaceWeight s) (GreavesQuadratic.ennKernel K) := by
  rw [radialLaplace,radialWeighted_lintegral μ (C := GreavesQuadratic.ennKernel K)
    (w := inverseWeight) (f := fun t => ENNReal.ofReal (Real.exp (-s*t)))
    (by unfold inverseWeight; fun_prop) (fun n => (hm n).ennreal_ofReal) (by fun_prop)]
  unfold weightedSpectrum weightedOrder
  apply tsum_congr
  intro n
  apply congrArg (fun x : ℝ≥0∞ => (n.factorial : ℝ≥0∞)⁻¹ * x)
  apply lintegral_congr
  intro z
  rw [tupleDensity_laplace]
  unfold inverseWeight tupleDensity
  ac_rfl

theorem radialWeighted_nonneg (μ : Measure ℝ) [SigmaFinite μ] {w : ℝ → ℝ≥0∞}
    (hν : ∀ᵐ t ∂μ, 0 ≤ t) (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) :
    ∀ᵐ t ∂radialWeighted μ w C, 0 ≤ t := by
  rw [radialWeighted,Measure.ae_sum_iff]
  intro n
  unfold radialWeightedOrder
  apply Filter.Eventually.filter_mono Measure.smul_absolutelyContinuous.ae_le
  rw [ae_map_iff measurable_total.aemeasurable (p := fun t : ℝ => 0 ≤ t)
    (measurableSet_le measurable_const measurable_id)]
  apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  have hAll : ∀ᵐ z ∂GreavesSupport.tupleMeasure μ n, ∀ i, 0 ≤ z i := by
    rw [ae_all_iff]
    exact fun i => Measure.tendsto_eval_ae_ae hν
  filter_upwards [hAll] with z hz
  exact Finset.sum_nonneg (fun i _ => hz i)

lemma radialWeighted_univ (μ : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) :
    radialWeighted μ w C univ = weightedSpectrum μ w C := by
  rw [radialWeighted, Measure.sum_apply _ MeasurableSet.univ]
  unfold weightedSpectrum weightedOrder
  apply tsum_congr
  intro n
  rw [radialWeightedOrder_apply _ _ _ _ MeasurableSet.univ,preimage_univ,Measure.restrict_univ]

lemma cutoffRadial_mass (b : ℝ) (K : GreavesQuadratic.Kernel) :
    cutoffRadial b K univ = cutoffCost b K := by
  rw [cutoffRadial,radialWeighted_univ,cutoffCost,cutoffLaplace]
  unfold inverseWeight laplaceWeight
  simp [one_div]

#print axioms radialWeightedOrder_apply
#print axioms radialOrder_apply
#print axioms originalRadial_apply
#print axioms radialWeighted_lintegral
#print axioms radialWeighted_laplace
#print axioms radialWeighted_nonneg
#print axioms radialWeighted_univ
#print axioms cutoffRadial_mass

end
end GreavesMarkedBudget
