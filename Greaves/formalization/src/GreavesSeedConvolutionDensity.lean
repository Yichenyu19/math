import GreavesSeedIdentities
import Mathlib.MeasureTheory.Group.Measure

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators
noncomputable section
namespace GreavesSupport

instance (a c : ℝ) : SFinite (expSeedTail a c) := by unfold expSeedTail; infer_instance

def shiftedExpDensity (a c x t : ℝ) : ℝ≥0∞ :=
  (Ioi x).indicator (fun u => ENNReal.ofReal (a * Real.exp (-c*(u-x)))) t

lemma measurable_shiftedExpDensity' (a c : ℝ) :
    Measurable (fun p : ℝ × ℝ => shiftedExpDensity a c p.1 p.2) := by
  change Measurable (fun p : ℝ × ℝ => if p.1 < p.2 then
    ENNReal.ofReal (a * Real.exp (-c*(p.2-p.1))) else 0)
  exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd) (by fun_prop) measurable_const

lemma measurable_shiftedExpDensity (a c x : ℝ) : Measurable (shiftedExpDensity a c x) :=
  (measurable_shiftedExpDensity' a c).comp (measurable_const.prodMk measurable_id)

lemma lintegral_expSeedTail_translate (a c x : ℝ) (ha : 0 ≤ a) (I : Set ℝ) (hI : MeasurableSet I) :
    (∫⁻ y, I.indicator (fun _ => (1 : ℝ≥0∞)) (x+y) ∂expSeedTail a c) =
      ∫⁻ t in I, shiftedExpDensity a c x t := by
  have htr : Measurable (fun y : ℝ => I.indicator (fun _ => (1 : ℝ≥0∞)) (x+y)) :=
    (measurable_const.indicator hI).comp (by fun_prop)
  have hD : Measurable (fun y : ℝ => ENNReal.ofReal (Real.exp (-c*y))) := by fun_prop
  unfold expSeedTail
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ hD htr]
  rw [← lintegral_const_mul _ (hD.mul htr)]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hI]
  rw [← (measurePreserving_add_left (volume : Measure ℝ) x).lintegral_comp
    ((measurable_shiftedExpDensity a c x).indicator hI)]
  apply lintegral_congr
  intro y
  by_cases hy : 0 < y
  · have hxy : x < x+y := lt_add_of_pos_right _ hy
    rw [Set.indicator_of_mem (show y ∈ Ioi 0 from hy)]
    by_cases hiy : x+y ∈ I
    · rw [Pi.mul_apply, Set.indicator_of_mem hiy, Set.indicator_of_mem hiy, mul_one]
      unfold shiftedExpDensity
      rw [Set.indicator_of_mem (show x+y ∈ Ioi x from hxy),
        ← ENNReal.ofReal_mul ha]
      simp
    · rw [Pi.mul_apply, Set.indicator_of_notMem hiy, Set.indicator_of_notMem hiy, mul_zero, mul_zero]
  · rw [Set.indicator_of_notMem (show y ∉ Ioi 0 from hy)]
    have hxy : x+y ∉ Ioi x := by simpa using hy
    by_cases hiy : x+y ∈ I
    · rw [Set.indicator_of_mem hiy, shiftedExpDensity, Set.indicator_of_notMem hxy]
    · rw [Set.indicator_of_notMem hiy]

theorem conv_expSeedTail_density (μ : Measure ℝ) [SFinite μ]
    (a c : ℝ) (ha : 0 ≤ a) :
    μ ∗ expSeedTail a c = (volume : Measure ℝ).withDensity
      (fun t => ∫⁻ x, shiftedExpDensity a c x t ∂μ) := by
  classical
  ext I hI
  rw [withDensity_apply _ hI, ← lintegral_indicator hI]
  have hInd : Measurable (I.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hI
  have hConv := Measure.lintegral_conv (μ := μ) (ν := expSeedTail a c) hInd
  rw [lintegral_indicator hI, lintegral_const, Measure.restrict_apply_univ, one_mul] at hConv
  rw [hConv]
  simp_rw [lintegral_expSeedTail_translate a c _ ha I hI]
  simp_rw [← lintegral_indicator hI]
  have hm : Measurable (fun p : ℝ × ℝ =>
    I.indicator (fun t => shiftedExpDensity a c p.1 t) p.2) := by
    change Measurable (fun p : ℝ × ℝ => if p.2 ∈ I then
      shiftedExpDensity a c p.1 p.2 else 0)
    exact Measurable.ite (measurable_snd hI) (measurable_shiftedExpDensity' a c) measurable_const
  rw [lintegral_lintegral_swap hm.aemeasurable]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ I
  · simp [Set.indicator_of_mem ht]
  · simp [Set.indicator_of_notMem ht]

#print axioms lintegral_expSeedTail_translate
#print axioms conv_expSeedTail_density

end GreavesSupport
