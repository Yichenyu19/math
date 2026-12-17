import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Continuity of product measures without assuming their masses are
one. Handles separately zero limiting mass, which can occur on an
individual packet window. -/

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal NNReal

namespace GreavesMertens

private theorem normalize_finite_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Nonempty α] [Nonempty β] (μ : FiniteMeasure α) (ν : FiniteMeasure β)
    (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    (μ.prod ν).normalize = μ.normalize.prod ν.normalize := by
  have hp : μ.prod ν ≠ 0 := (FiniteMeasure.mass_nonzero_iff (μ.prod ν)).mp (by
    rw [FiniteMeasure.mass_prod]
    exact mul_ne_zero ((FiniteMeasure.mass_nonzero_iff μ).mpr hμ) ((FiniteMeasure.mass_nonzero_iff ν).mpr hν))
  apply Subtype.ext
  simp only [ProbabilityMeasure.val_eq_to_measure, ProbabilityMeasure.toMeasure_prod,
    FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hμ,
    FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hν,
    FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hp]
  symm
  apply Measure.prod_eq (μ:=((μ.mass⁻¹ : ℝ≥0) • (μ : Measure α)))
    (ν:=((ν.mass⁻¹ : ℝ≥0) • (ν : Measure β)))
  intro A B _ _
  simp only [Measure.smul_apply,FiniteMeasure.mass_prod,FiniteMeasure.toMeasure_prod,Measure.prod_prod]
  rw [mul_inv_rev]
  change ((ν.mass⁻¹ * μ.mass⁻¹ : ℝ≥0) : ℝ≥0∞) * ((μ : Measure α) A * (ν : Measure β) B) =
    ((μ.mass⁻¹ : ℝ≥0) : ℝ≥0∞) * (μ : Measure α) A *
      (((ν.mass⁻¹ : ℝ≥0) : ℝ≥0∞) * (ν : Measure β) B)
  rw [ENNReal.coe_mul]
  ac_rfl

theorem finite_positive_products_tendsto {α β ι : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [MeasurableSpace α] [MeasurableSpace β]
    [SecondCountableTopology α] [SecondCountableTopology β] [PseudoMetrizableSpace α]
    [PseudoMetrizableSpace β] [OpensMeasurableSpace α] [OpensMeasurableSpace β]
    [Nonempty α] [Nonempty β] {F : Filter ι}
    {μs : ι → FiniteMeasure α} {νs : ι → FiniteMeasure β}
    {μ : FiniteMeasure α} {ν : FiniteMeasure β} (hμ : Tendsto μs F (𝓝 μ))
    (hν : Tendsto νs F (𝓝 ν)) :
    Tendsto (fun i => (μs i).prod (νs i)) F (𝓝 (μ.prod ν)) := by
  have hm : Tendsto (fun i => ((μs i).prod (νs i)).mass) F (𝓝 (μ.prod ν).mass) := by
    simpa only [FiniteMeasure.mass_prod] using hμ.mass.mul hν.mass
  by_cases hz : μ.prod ν = 0
  · rw [hz] at hm ⊢
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa only [FiniteMeasure.zero_mass] using hm)
  have hμ₀ : μ ≠ 0 := fun h => hz (h ▸ FiniteMeasure.zero_prod ν)
  have hν₀ : ν ≠ 0 := fun h => hz (h ▸ FiniteMeasure.prod_zero μ)
  apply (FiniteMeasure.tendsto_normalize_iff_tendsto hz).mp
  refine ⟨?_,hm⟩
  have hnorm := (ProbabilityMeasure.continuous_prod.tendsto
    (μ.normalize,ν.normalize)).comp ((FiniteMeasure.tendsto_normalize_of_tendsto hμ hμ₀).prodMk_nhds
      (FiniteMeasure.tendsto_normalize_of_tendsto hν hν₀))
  rw [normalize_finite_prod μ ν hμ₀ hν₀]
  refine hnorm.congr' ?_
  filter_upwards [hμ.mass.eventually_ne ((FiniteMeasure.mass_nonzero_iff μ).mpr hμ₀),
    hν.mass.eventually_ne ((FiniteMeasure.mass_nonzero_iff ν).mpr hν₀)] with i hi hj
  exact (normalize_finite_prod (μs i) (νs i) ((FiniteMeasure.mass_nonzero_iff (μs i)).mp hi)
    ((FiniteMeasure.mass_nonzero_iff (νs i)).mp hj)).symm

#print axioms finite_positive_products_tendsto
end GreavesMertens

#print axioms GreavesMertens.normalize_finite_prod
