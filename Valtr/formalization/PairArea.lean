import PhaseMass

/- Closed-form short pair bound in the relaxed incoming section.
  Only the dynamics road is allowed to identify an actual
  consecutive pair as belonging to this section. -/
noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace FX014
open FX013

def pairStrip (yi yj e j t : ℝ) : Set Phase :=
  {z | z.1 ∈ Metric.ball yi e ∧ z.1 + t * (z.2 + j) ∈ Metric.ball yj e}

theorem pairStrip_eq (yi yj e j t : ℝ) (ht : 0 < t) :
    pairStrip yi yj e j t =
      vert (fun u => j + (u-yj)/t) ⁻¹'
        (Metric.ball yi e ×ˢ Metric.ball (0:ℝ) (e/t)) := by
  ext z
  change (_ ∧ z.1 + t * (z.2 + j) ∈ Metric.ball yj e) ↔
    (_ ∧ z.2 + (j + (z.1-yj)/t) ∈ Metric.ball (0:ℝ) (e/t))
  apply and_congr_right
  intro _
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
  have h : z.1 + t * (z.2 + j) - yj = (z.2 + (j + (z.1-yj)/t))*t := by
    field_simp [ne_of_gt ht]
    ring
  rw [h, abs_mul, abs_of_pos ht, lt_div_iff₀ ht]

theorem pairStrip_meas (yi yj e j t : ℝ) (ht : 0 < t) :
    MeasurableSet (pairStrip yi yj e j t) := by
  rw [pairStrip_eq _ _ _ _ _ ht]
  have hm : Measurable (fun u : ℝ => j + (u-yj)/t) :=
    measurable_const.add ((measurable_id.sub measurable_const).div_const t)
  exact (vert_mp _ hm).measurable (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)

theorem pairStrip_mass (yi yj e j t : ℝ) (he : 0 ≤ e) (ht : 0 < t) :
    phaseMeasure (pairStrip yi yj e j t) = ENNReal.ofReal (4*e^2/t) := by
  rw [pairStrip_eq _ _ _ _ _ ht]
  have hm : Measurable (fun u : ℝ => j + (u-yj)/t) :=
    measurable_const.add ((measurable_id.sub measurable_const).div_const t)
  rw [(vert_mp _ hm).measure_preimage
    (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet).nullMeasurableSet]
  simp only [phaseMeasure, Measure.prod_prod, Real.volume_ball]
  rw [← ENNReal.ofReal_mul (show 0 ≤ 2*e by positivity)]
  congr 1
  ring

theorem pairStrip_preimage_mass (as : List Event) (yi yj e j t : ℝ) (he : 0 ≤ e) (ht : 0 < t) :
    phaseMeasure ((run as) ⁻¹' pairStrip yi yj e j t) = ENNReal.ofReal (4*e^2/t) := by
  rw [(run_mp as).measure_preimage (pairStrip_meas _ _ _ _ _ ht).nullMeasurableSet]
  exact pairStrip_mass _ _ _ _ _ he ht

#print axioms pairStrip_preimage_mass
end FX014
