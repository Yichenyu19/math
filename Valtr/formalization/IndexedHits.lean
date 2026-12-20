import IndexedHistory

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace FX014.IndexedHits
open FX013 FX013.Cross FX014.Indexed FX014.History

/-- Total phase mass of hits along the actual indexed trajectory. -/
theorem total_hitSet_mass (p : Sites) (N : ℕ) (e j : ℝ) :
    (∫⁻ z, ((hitSet p N e j z).card : ℝ≥0∞) ∂phaseMeasure) =
      ENNReal.ofReal (2 * ((N : ℝ) * e)) := by
  classical
  let T (i : ℕ) : Set Phase := (state p e j i) ⁻¹' hitRect (p i).2 e
  have hm (i : ℕ) : MeasurableSet (T i) :=
    (run_mp ((word p 0 i).map (ev e j))).measurable
      (Metric.isOpen_ball.measurableSet.prod measurableSet_Icc)
  have hmass (i : ℕ) : phaseMeasure (T i) = ENNReal.ofReal (2 * e) :=
    hit_preimage_mass ((word p 0 i).map (ev e j)) (p i).2 e
  have hcount (z : Phase) :
      ((hitSet p N e j z).card : ℝ≥0∞) =
        ∑ i ∈ Finset.range N, (T i).indicator (fun _ => (1 : ℝ≥0∞)) z := by
    rw [hitSet, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : z ∈ T i
    · have h' : state p e j i z ∈ hitRect (p i).2 e := h
      simp [h', Set.indicator_of_mem h]
    · have h' : state p e j i z ∉ hitRect (p i).2 e := h
      simp [h', Set.indicator_of_notMem h]
  simp_rw [hcount]
  rw [lintegral_finset_sum _ (fun i _ => measurable_const.indicator (hm i))]
  simp_rw [lintegral_indicator_const (hm _) 1, one_mul, hmass]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [show 2 * ((N : ℝ) * e) = (N : ℝ) * (2 * e) by ring,
    ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]

#print axioms total_hitSet_mass
end FX014.IndexedHits
