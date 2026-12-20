import History
import Packing

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Finset
open scoped ENNReal
namespace FX014.Glue
open FX013 FX013.Cross FX014.History

/-- One fixed site, all possible forward short second sites, and arbitrary
chronological middle words/prefixes with the stated total flight lengths.
The sites themselves need not be restricted to the compatibility cone. -/
theorem pin_short_pair_integral {ι : Type*} (s : Finset ι) (y₀ : ℝ) (y : ι → ℝ)
    (pre : ι → List Event) (xs : ι → List Action) (e j h : ℝ)
    (he : 0 ≤ e) (heu : e ≤ 1/8) (hj : 0 ≤ j) (hh : 1 ≤ h)
    (ha : ∀ i ∈ s, 0 < travel (xs i) ∧ travel (xs i) < h)
    (hz : ∀ i ∈ s, 1 ≤ (travel (xs i))^2 + (y i - y₀)^2)
    (hp : ∀ i ∈ s, ∀ k ∈ s, i ≠ k →
      1 ≤ (travel (xs i) - travel (xs k))^2 + (y i-y k)^2) :
    (∫⁻ z, ∑ i ∈ s, ((run (pre i)) ⁻¹' consecutive y₀ (y i) e j (xs i)).indicator
      (fun _ => (1 : ℝ≥0∞)) z ∂phaseMeasure) ≤ ENNReal.ofReal (432*e^2*h) := by
  classical
  apply (integral_actual_pairs_eligible s pre (fun _ => y₀) y xs e j he hj
    (fun i hi => (ha i hi).1)).trans
  apply Packing.compatible_area_sum _ (fun i => travel (xs i)) (fun i => y i - y₀) h e hh
  · intro i hi
    exact ⟨(ha i (mem_filter.mp hi).1).1.le, (ha i (mem_filter.mp hi).1).2⟩
  · intro i hi
    have hb := (mem_filter.mp hi).2
    change |y i-y₀| ≤ travel (xs i) + 2*e at hb
    linarith
  · intro i hi
    exact hz i (mem_filter.mp hi).1
  · intro i hi k hk hik
    have H := hp i (mem_filter.mp hi).1 k (mem_filter.mp hk).1 hik
    simpa only [sub_sub_sub_cancel_right] using H

/-- Sum over all first sites. Different pins and pairs may share phase
events. There is no independence assumption. -/
theorem all_short_pair_integral {π ι : Type*} (P : Finset π) (s : π → Finset ι)
    (y₀ : π → ℝ) (y : π → ι → ℝ) (pre : π → ι → List Event)
    (xs : π → ι → List Action) (e j h : ℝ)
    (he : 0 ≤ e) (heu : e ≤ 1/8) (hj : 0 ≤ j) (hh : 1 ≤ h)
    (ha : ∀ p ∈ P, ∀ i ∈ s p, 0 < travel (xs p i) ∧ travel (xs p i) < h)
    (hz : ∀ p ∈ P, ∀ i ∈ s p, 1 ≤ (travel (xs p i))^2 + (y p i - y₀ p)^2)
    (hp : ∀ p ∈ P, ∀ i ∈ s p, ∀ k ∈ s p, i ≠ k →
      1 ≤ (travel (xs p i) - travel (xs p k))^2 + (y p i-y p k)^2) :
    (∫⁻ z, ∑ p ∈ P, ∑ i ∈ s p,
      ((run (pre p i)) ⁻¹' consecutive (y₀ p) (y p i) e j (xs p i)).indicator
      (fun _ => (1 : ℝ≥0∞)) z ∂phaseMeasure) ≤
      ENNReal.ofReal (432*(P.card:ℝ)*e^2*h) := by
  classical
  rw [lintegral_finset_sum _ (fun p _ => Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.indicator ((run_mp _).measurable (consecutive_meas _ _ _ _ _)))]
  calc
    _ ≤ ∑ _p ∈ P, ENNReal.ofReal (432*e^2*h) := by
      apply Finset.sum_le_sum
      intro p hp'
      exact pin_short_pair_integral (s p) (y₀ p) (y p) (pre p) (xs p) e j h he heu hj hh
        (ha p hp') (hz p hp') (hp p hp')
    _ = (P.card : ℝ≥0∞) * ENNReal.ofReal (432*e^2*h) := by simp
    _ = _ := by
      rw [← ENNReal.ofReal_natCast P.card, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      ring

#print axioms pin_short_pair_integral
#print axioms all_short_pair_integral
end FX014.Glue
