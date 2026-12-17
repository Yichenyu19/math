import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular

/-! Passing domination only for the separately tracked positive measures,
not commuting a positive-part operation with a signed weak limit. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace GreavesMertens

/-- A pre-limit domination passes to two finite positive weak limits.
For the R36 positive singleton measure use the dominating atom measure
already multiplied by the uniform window constant; the limit then
has no singular component relative to the underlying diffuse measure. -/
theorem weakly_dominated_positive_measure_limit {Ω ι : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] [HasOuterApproxClosed Ω] [OpensMeasurableSpace Ω]
    {F : Filter ι} [F.NeBot] {μ ν : FiniteMeasure Ω} [Measure.WeaklyRegular (μ : Measure Ω)]
    {μs νs : ι → FiniteMeasure Ω}
    (hμ : Tendsto μs F (𝓝 μ)) (hν : Tendsto νs F (𝓝 ν))
    (hle : ∀ᶠ i in F, (μs i : Measure Ω) ≤ (νs i : Measure Ω)) :
    (μ : Measure Ω) ≤ (ν : Measure Ω) := by
  have hc (K : Set Ω) (hK : IsClosed K) : (μ : Measure Ω) K ≤ (ν : Measure Ω) K := by
    let fs := hK.apprSeq
    have hint (n : ℕ) : (∫⁻ x, (fs n x : ℝ≥0∞) ∂(μ : Measure Ω)) ≤
        ∫⁻ x, (fs n x : ℝ≥0∞) ∂(ν : Measure Ω) :=
      le_of_tendsto_of_tendsto (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ (fs n))
        (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hν (fs n))
        (hle.mono fun _i hi => lintegral_mono' hi le_rfl)
    exact le_of_tendsto_of_tendsto
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK (μ : Measure Ω))
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hK (ν : Measure Ω)) (.of_forall hint)
  apply Measure.le_iff.mpr
  intro A hA
  rw [hA.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top (μ : Measure Ω) A)]
  exact iSup_le fun K => iSup_le fun hKA => iSup_le fun hK => (hc K hK).trans (measure_mono hKA)

/-- Variant tailored to the Lebesgue decomposition, dispensing with
singular mass whenever the dominating limit is itself absolutely
continuous with respect to the reference measure. -/
theorem weakly_dominated_positive_measure_ac {Ω ι : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] [HasOuterApproxClosed Ω] [OpensMeasurableSpace Ω]
    {F : Filter ι} [F.NeBot] {μ ν : FiniteMeasure Ω} [Measure.WeaklyRegular (μ : Measure Ω)]
    {μs νs : ι → FiniteMeasure Ω} {ρ : Measure Ω}
    (hμ : Tendsto μs F (𝓝 μ)) (hν : Tendsto νs F (𝓝 ν)) (hνac : (ν : Measure Ω) ≪ ρ)
    (hle : ∀ᶠ i in F, (μs i : Measure Ω) ≤ (νs i : Measure Ω)) :
    (μ : Measure Ω) ≪ ρ :=
  (Measure.absolutelyContinuous_of_le (weakly_dominated_positive_measure_limit hμ hν hle)).trans hνac

#print axioms weakly_dominated_positive_measure_limit
#print axioms weakly_dominated_positive_measure_ac

end GreavesMertens
