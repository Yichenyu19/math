import PairArea

/- One finite family may include each pair with its own incoming prefix.
The lower (actual) events need not separately be known measurable here:
we bound their nonnegative lower integral pointwise. -/
noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace FX014
open FX013

theorem total_short_pair_bound {ι : Type*} (P : Finset ι)
    (before : ι → List Event) (yi yj t : ι → ℝ) (e j : ℝ) (he : 0 ≤ e)
    (ht : ∀ i ∈ P, 0 < t i) (E : ι → Set Phase)
    (hsub : ∀ i ∈ P, E i ⊆ (run (before i)) ⁻¹' pairStrip (yi i) (yj i) e j (t i)) :
    (∫⁻ z, ∑ i ∈ P, (E i).indicator (fun _ => (1 : ℝ≥0∞)) z ∂phaseMeasure)
      ≤ ∑ i ∈ P, ENNReal.ofReal (4*e^2/(t i)) := by
  classical
  let S := fun i => (run (before i)) ⁻¹' pairStrip (yi i) (yj i) e j (t i)
  have hm (i : ι) (hi : i ∈ P) : MeasurableSet (S i) :=
    (run_mp (before i)).measurable (pairStrip_meas _ _ _ _ _ (ht i hi))
  calc
    _ ≤ ∫⁻ z, ∑ i ∈ P, (S i).indicator (fun _ => (1 : ℝ≥0∞)) z ∂phaseMeasure := by
      apply lintegral_mono
      intro z
      apply Finset.sum_le_sum
      intro i hi
      exact Set.indicator_le_indicator_apply_of_subset (hsub i hi) zero_le_one
    _ = _ := by
      rw [lintegral_finset_sum _ (fun i hi => measurable_const.indicator (hm i hi))]
      apply Finset.sum_congr rfl
      intro i hi
      rw [lintegral_indicator_const (hm i hi) 1, one_mul]
      exact pairStrip_preimage_mass _ _ _ _ _ _ he (ht i hi)

#print axioms total_short_pair_bound
end FX014
