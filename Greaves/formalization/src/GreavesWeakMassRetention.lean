import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Moving cutoffs on the positive measures do not lose mass at
discarded endpoints when the pre-limit endpoint neighborhoods are tight. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace GreavesMertens

private theorem open_mass_le_of_eventual_bound {Ω ι : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] [HasOuterApproxClosed Ω] [OpensMeasurableSpace Ω]
    {F : Filter ι} [F.NeBot] {μ : FiniteMeasure Ω} {μs : ι → FiniteMeasure Ω}
    (hμ : Tendsto μs F (𝓝 μ)) {G : Set Ω} (hG : IsOpen G) {C : ℝ≥0}
    (hC : ∀ᶠ i in F, (μs i : Measure Ω) G ≤ C) :
    (μ : Measure Ω) G ≤ C := by
  have hm : Tendsto (fun i => (μs i : Measure Ω) Set.univ) F (𝓝 ((μ : Measure Ω) Set.univ)) := by
    simpa only [FiniteMeasure.ennreal_mass] using ENNReal.tendsto_coe.mpr hμ.mass
  have hmC : Tendsto (fun i => (μs i : Measure Ω) Set.univ-(C:ℝ≥0∞)) F
      (𝓝 ((μ : Measure Ω) Set.univ-(C:ℝ≥0∞))) :=
    ((ENNReal.continuous_sub_right (C:ℝ≥0∞)).tendsto _).comp hm
  have hdom : ∀ᶠ i in F, (μs i : Measure Ω) Set.univ-(C:ℝ≥0∞) ≤ (μs i : Measure Ω) Gᶜ := by
    filter_upwards [hC] with i hi
    rw [measure_compl hG.measurableSet (measure_ne_top _ _)]
    exact tsub_le_tsub_left hi _
  have ht := (limsup_le_limsup hdom).trans
    (FiniteMeasure.limsup_measure_closed_le_of_tendsto hμ hG.isClosed_compl)
  rw [hmC.limsup_eq,measure_compl hG.measurableSet (measure_ne_top _ _)] at ht
  have hg₀ := measure_mono (μ:=(μ:Measure Ω)) (Set.subset_univ G)
  exact (ENNReal.sub_le_sub_iff_left hg₀ (measure_ne_top _ _)).mp ht

/-- Endpoint control is checked independently for the positive
measure before taking the signed difference. The limit has no mass
on E, even if E is merely a set rather than a finite list of endpoints. -/
theorem weak_limit_null_of_neighborhood_budgets {Ω ι : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] [HasOuterApproxClosed Ω] [OpensMeasurableSpace Ω]
    {F : Filter ι} [F.NeBot] {μ : FiniteMeasure Ω} {μs : ι → FiniteMeasure Ω}
    (hμ : Tendsto μs F (𝓝 μ)) (E : Set Ω)
    (hbudget : ∀ ε : ℝ≥0, 0 < ε → ∃ G : Set Ω, IsOpen G ∧ E ⊆ G ∧
      ∀ᶠ i in F, (μs i : Measure Ω) G ≤ ε) :
    (μ : Measure Ω) E = 0 := by
  apply le_antisymm _ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨G,hG,hEG,h⟩ := hbudget ε hε
  change (μ : Measure Ω) E ≤ (0:ℝ≥0∞)+↑ε
  simpa only [zero_add] using (measure_mono hEG).trans (open_mass_le_of_eventual_bound hμ hG h)

/-- Weak limits with zero outside mass retain their complete
pre-limit total mass on the interior window. -/
theorem weak_limit_mass_retained {Ω ι : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] {F : Filter ι} {μ : FiniteMeasure Ω} {μs : ι → FiniteMeasure Ω}
    (hμ : Tendsto μs F (𝓝 μ)) {W : Set Ω} (hW : MeasurableSet W)
    (hnull : (μ : Measure Ω) Wᶜ = 0) :
    Tendsto (fun i => (μs i : Measure Ω) Set.univ) F (𝓝 ((μ : Measure Ω) W)) := by
  have he : (μ : Measure Ω) Set.univ = (μ : Measure Ω) W := by
    rw [← measure_add_measure_compl hW, hnull, add_zero]
  rw [← he]
  simpa only [FiniteMeasure.ennreal_mass] using ENNReal.tendsto_coe.mpr hμ.mass

#print axioms weak_limit_null_of_neighborhood_budgets
#print axioms weak_limit_mass_retained
end GreavesMertens

#print axioms GreavesMertens.open_mass_le_of_eventual_bound
