import PhaseMass

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace FX013.Cross

inductive Action where
  | flight (t : ℝ)
  | site (y : ℝ)

def ev (e j : ℝ) : Action → Event
  | .flight t => .fly t
  | .site y => .turn y e j

def bad (e j : ℝ) : Action → Set Phase
  | .flight _ => ∅
  | .site y => Metric.ball y e ×ˢ Set.Icc (-j) 0

def cover (e j : ℝ) : List Action → Set Phase
  | [] => ∅
  | a :: as => bad e j a ∪ (step (ev e j a)) ⁻¹' cover e j as

theorem bad_meas (e j : ℝ) (a : Action) : MeasurableSet (bad e j a) := by
  cases a with
  | flight _ => exact MeasurableSet.empty
  | site _ => exact Metric.isOpen_ball.measurableSet.prod measurableSet_Icc

theorem cover_meas (e j : ℝ) : ∀ as, MeasurableSet (cover e j as)
  | [] => MeasurableSet.empty
  | a :: as => (bad_meas e j a).union ((step_mp _).measurable (cover_meas e j as))

def negToNonneg (e j : ℝ) (as : List Action) : Set Phase :=
  {z | z.2 < 0 ∧ 0 ≤ (run (as.map (ev e j)) z).2}

theorem included (e j : ℝ) : ∀ as, negToNonneg e j as ⊆ cover e j as := by
  intro as
  induction as with
  | nil => intro z hz; exact (not_lt_of_ge hz.2 hz.1).elim
  | cons a as ih =>
    intro z hz
    have h₀ : z.2 < 0 := hz.1
    have h₁ : 0 ≤ (run (as.map (ev e j)) (step (ev e j a) z)).2 := hz.2
    by_cases hn : (step (ev e j a) z).2 < 0
    · exact Or.inr (ih ⟨hn,h₁⟩)
    · left
      cases a with
      | flight t => exact (hn h₀).elim
      | site y =>
        by_cases hb : z.1 ∈ Metric.ball y e
        · have hs : 0 ≤ z.2 + j := by
            simpa [ev, step, kick, vert, Set.indicator_of_mem hb] using le_of_not_gt hn
          exact ⟨hb, by linarith, le_of_lt h₀⟩
        · exfalso
          exact hn (by simpa [ev, step, kick, vert, Set.indicator_of_notMem hb] using h₀)

def siteCount : List Action → ℕ
  | [] => 0
  | .flight _ :: as => siteCount as
  | .site _ :: as => siteCount as + 1

theorem cover_bound (e j : ℝ) (as : List Action) :
    phaseMeasure (cover e j as) ≤ siteCount as *
      (ENNReal.ofReal (2*e) * ENNReal.ofReal j) := by
  induction as with
  | nil => simp [cover,siteCount]
  | cons a as ih =>
    refine (measure_union_le _ _).trans ?_
    rw [(step_mp (ev e j a)).measure_preimage (cover_meas e j as).nullMeasurableSet]
    cases a with
    | flight t => simpa [bad, siteCount] using ih
    | site y =>
      simpa [bad, siteCount, phaseMeasure, Measure.prod_prod, Real.volume_ball, Real.volume_Icc,
        add_mul, add_comm] using
        add_le_add_left ih (ENNReal.ofReal (2*e) * ENNReal.ofReal j)

theorem negative_entrance_cost (e j : ℝ) (as : List Action) :
    phaseMeasure (negToNonneg e j as) ≤ siteCount as *
      (ENNReal.ofReal (2*e) * ENNReal.ofReal j) :=
  (measure_mono (included e j as)).trans (cover_bound e j as)

/-- The observability predicate belongs to the incoming, not the post-kick section. -/
def counted (e : ℝ) : Action → Set Phase
  | .flight _ => ∅
  | .site y => hitRect y e

def active (e j : ℝ) : List Action → Set Phase
  | [] => ∅
  | a :: as => counted e a ∪ (step (ev e j a)) ⁻¹' active e j as

theorem slope_step (e j : ℝ) (hj : 0 ≤ j) (a : Action) (z : Phase) :
    z.2 ≤ (step (ev e j a) z).2 := by
  cases a with
  | flight _ => exact le_rfl
  | site y =>
    by_cases h : z.1 ∈ Metric.ball y e <;>
      simp [ev,step,kick,vert,Set.indicator,h,hj]

theorem slope_run (e j : ℝ) (hj : 0 ≤ j) (as : List Action) (z : Phase) :
    z.2 ≤ (run (as.map (ev e j)) z).2 := by
  induction as generalizing z with
  | nil => exact le_rfl
  | cons a as ih => exact (slope_step e j hj a z).trans (ih _)

theorem active_final (e j : ℝ) (hj : 0 ≤ j) (as : List Action) (z : Phase)
    (h : z ∈ active e j as) : 0 ≤ (run (as.map (ev e j)) z).2 := by
  induction as generalizing z with
  | nil => exact h.elim
  | cons a as ih =>
    rcases h with h | h
    · have hz : 0 ≤ z.2 := by
        cases a with
        | flight _ => exact h.elim
        | site y => exact h.2.1
      exact hz.trans (slope_run e j hj _ z)
    · exact ih _ h

theorem negative_counted_cost (e j : ℝ) (hj : 0 ≤ j) (as : List Action) :
    phaseMeasure ({z : Phase | z.2 < 0} ∩ active e j as) ≤ siteCount as *
      (ENNReal.ofReal (2*e) * ENNReal.ofReal j) :=
  (measure_mono (fun _ h => ⟨h.1, active_final e j hj as _ h.2⟩ :
    {z : Phase | z.2 < 0} ∩ active e j as ⊆ negToNonneg e j as)).trans
    (negative_entrance_cost e j as)

#print axioms negative_entrance_cost
#print axioms negative_counted_cost
end FX013.Cross
