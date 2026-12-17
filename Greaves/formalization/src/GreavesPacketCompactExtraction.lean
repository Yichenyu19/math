import Mathlib.MeasureTheory.Measure.Prokhorov

/-! One common refinement filter for all bounded signed packet
coordinates, represented as separate positive and negative measures. -/

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace GreavesMertens

theorem finite_measure_limit_on_compact {Ω ι : Type*} [TopologicalSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (U : Ultrafilter ι)
    (μs : ι → FiniteMeasure Ω) (C : ℝ≥0) {K : Set Ω} (hK : IsCompact K)
    (h : ∀ᶠ j in (U : Filter ι), (μs j).mass ≤ C ∧ μs j Kᶜ = 0) :
    ∃ μ : FiniteMeasure Ω, μ.mass ≤ C ∧ μ Kᶜ = 0 ∧ Tendsto μs U (𝓝 μ) := by
  have hc := isCompact_setOfPred_finiteMeasure_le_of_isCompact C hK
  obtain ⟨μ,hμ,ht⟩ := hc.ultrafilter_le_nhds' (U.map μs) (by
    rw [Ultrafilter.mem_map,← Ultrafilter.mem_coe]
    exact h)
  refine ⟨μ,hμ.1,hμ.2,?_⟩
  simpa only [Tendsto, ← Ultrafilter.coe_map] using ht

/-- Choose one common ultrafilter first, then extract all positive
packet-window coordinates simultaneously. The index w may include
cardinality, sign and compact cutoff; no commutation of a sign
operation with the limit is claimed. -/
theorem simultaneous_positive_packet_limits {ι κ : Type*} {F : Filter ι} [F.NeBot]
    {Ω : κ → Type*} [∀ k, TopologicalSpace (Ω k)] [∀ k, T2Space (Ω k)]
    [∀ k, MeasurableSpace (Ω k)] [∀ k, BorelSpace (Ω k)]
    (μs : ∀ k, ι → FiniteMeasure (Ω k)) (C : κ → ℝ≥0) (K : ∀ k, Set (Ω k))
    (hK : ∀ k, IsCompact (K k))
    (h : ∀ k, ∀ᶠ j in F, (μs k j).mass ≤ C k ∧ μs k j (K k)ᶜ = 0) :
    ∃ U : Ultrafilter ι, (U : Filter ι) ≤ F ∧ ∃ μ : ∀ k, FiniteMeasure (Ω k),
      ∀ k, (μ k).mass ≤ C k ∧ μ k (K k)ᶜ = 0 ∧ Tendsto (μs k) U (𝓝 (μ k)) := by
  obtain ⟨U,hU⟩ := Filter.exists_ultrafilter_le F
  have hex k := finite_measure_limit_on_compact U (μs k) (C k) (hK k) ((h k).filter_mono hU)
  choose μ hμ using hex
  exact ⟨U,hU,μ,hμ⟩

#print axioms finite_measure_limit_on_compact
#print axioms simultaneous_positive_packet_limits

end GreavesMertens
