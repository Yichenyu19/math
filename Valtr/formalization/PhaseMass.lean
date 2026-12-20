import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/- Phase-space estimate from FX013. No geometric lemma is assumed as an axiom.
   State coordinates are (height, incoming slope); all maps act on the whole plane. -/
noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace FX013

abbrev Phase := ℝ × ℝ
abbrev phaseMeasure : Measure Phase := (volume : Measure ℝ).prod (volume : Measure ℝ)

def vert (f : ℝ → ℝ) (z : Phase) : Phase := (z.1, z.2 + f z.1)

theorem vert_mp (f : ℝ → ℝ) (hf : Measurable f) :
    MeasurePreserving (vert f) phaseMeasure phaseMeasure :=
  MeasurePreserving.skew_product (g := fun x y => y + f x)
    (MeasurePreserving.id (volume : Measure ℝ))
    (measurable_snd.add (hf.comp measurable_fst))
    (Filter.Eventually.of_forall fun x => map_add_right_eq_self volume (f x))

def kick (y e jump : ℝ) : Phase → Phase :=
  vert ((Metric.ball y e).indicator fun _ => jump)

theorem kick_mp (y e jump : ℝ) : MeasurePreserving (kick y e jump) phaseMeasure phaseMeasure :=
  vert_mp _ (measurable_const.indicator Metric.isOpen_ball.measurableSet)

def flight (t : ℝ) (z : Phase) : Phase := (z.1 + t * z.2, z.2)

theorem flight_mp (t : ℝ) : MeasurePreserving (flight t) phaseMeasure phaseMeasure := by
  have hs : MeasurePreserving (Prod.swap : Phase → Phase) phaseMeasure phaseMeasure :=
    measurePreserving_swap
  exact hs.comp ((vert_mp (fun s : ℝ => t * s) (measurable_const.mul measurable_id)).comp hs)

inductive Event where
  | fly (t : ℝ)
  | turn (y e jump : ℝ)

def step : Event → Phase → Phase
  | .fly t => flight t
  | .turn y e jump => kick y e jump

theorem step_mp (a : Event) : MeasurePreserving (step a) phaseMeasure phaseMeasure := by
  cases a with
  | fly t => exact flight_mp t
  | turn y e jump => exact kick_mp y e jump

/-- Events are in chronological order: the head is applied first. -/
def run : List Event → Phase → Phase
  | [] => id
  | a :: as => run as ∘ step a

theorem run_mp : ∀ as, MeasurePreserving (run as) phaseMeasure phaseMeasure
  | [] => MeasurePreserving.id _
  | a :: as => (run_mp as).comp (step_mp a)

def hitRect (y e : ℝ) : Set Phase := Metric.ball y e ×ˢ Set.Icc (0 : ℝ) 1

theorem hit_preimage_mass (as : List Event) (y e : ℝ) :
    phaseMeasure ((run as) ⁻¹' hitRect y e) = ENNReal.ofReal (2 * e) := by
  have h : MeasurableSet (hitRect y e) := Metric.isOpen_ball.measurableSet.prod measurableSet_Icc
  rw [(run_mp as).measure_preimage h.nullMeasurableSet]
  simp [phaseMeasure, hitRect, Measure.prod_prod, Real.volume_ball, Real.volume_Icc]

/-- Any listed pre-event prefixes may be substituted. In particular these can be
the actual prefixes of one ordered event sequence, up to each site's incoming section. -/
theorem total_hit_mass (n : ℕ) (before : Fin n → List Event) (site : Fin n → ℝ) (e : ℝ) :
    (∫⁻ z, ∑ i : Fin n, ((run (before i)) ⁻¹' hitRect (site i) e).indicator
      (fun _ => (1 : ℝ≥0∞)) z ∂phaseMeasure) = n * ENNReal.ofReal (2 * e) := by
  have hm (i : Fin n) : MeasurableSet ((run (before i)) ⁻¹' hitRect (site i) e) :=
    (run_mp (before i)).measurable (Metric.isOpen_ball.measurableSet.prod measurableSet_Icc)
  rw [lintegral_finset_sum _ (fun i _ => measurable_const.indicator (hm i))]
  simp_rw [lintegral_indicator_const (hm _) 1, one_mul, hit_preimage_mass]
  simp

#print axioms hit_preimage_mass
#print axioms total_hit_mass
end FX013
