import History
import Mathlib.Tactic.Linarith

/- FX014. The compact first-hit window and the earlier negative-entrance
estimate together bound the full support, without imposing an initial
nonnegative slope on all trajectories. -/
noncomputable section
open FX013 FX013.Cross FX014.History Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace FX014.Support

def inside (D : ℝ) : List Action → Prop
  | [] => True
  | .site y :: xs => y ∈ Icc 0 D ∧ inside D xs
  | .flight t :: xs => 0 ≤ t ∧ inside D xs

theorem travel_nonneg (xs : List Action) (D : ℝ) (hd : inside D xs) :
    0 ≤ travel xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases a with
    | flight t => exact add_nonneg hd.1 (ih hd.2)
    | site y => exact ih hd.2

theorem initial_upper (xs : List Action) (e j : ℝ) (hj : 0 ≤ j)
    (z : Phase) (ha : z ∈ active e j xs) : z.2 ≤ 1 := by
  induction xs generalizing z with
  | nil => exact ha.elim
  | cons a xs ih =>
    rcases ha with now | later
    · cases a with
      | site y => exact now.2.2
      | flight _ => exact now.elim
    · exact (slope_step e j hj a z).trans (ih _ later)

theorem first_window (D e j : ℝ) (xs : List Action) (hd : inside D xs)
    (z : Phase) (hs : z.2 ∈ Icc (0:ℝ) 1) (ha : z ∈ active e j xs) :
    ∃ t ∈ Icc (0:ℝ) (travel xs), -e ≤ z.1+t*z.2 ∧ z.1+t*z.2 ≤ D+e := by
  induction xs generalizing z with
  | nil => exact ha.elim
  | cons a xs ih =>
    cases a with
    | flight t =>
      rcases ha with now | later
      · exact now.elim
      obtain ⟨u,hu,hl,hr⟩ := ih hd.2 (flight t z) hs later
      refine ⟨t+u,⟨add_nonneg hd.1 hu.1,add_le_add_left hu.2 _⟩,?_⟩
      change -e ≤ z.1+t*z.2+u*z.2 at hl
      change z.1+t*z.2+u*z.2 ≤ D+e at hr
      rw [add_mul]
      constructor <;> linarith
    | site y =>
      by_cases hit : z.1 ∈ Metric.ball y e
      · have hb : |z.1-y| < e := by simpa [Metric.mem_ball,Real.dist_eq] using hit
        obtain ⟨hb1,hb2⟩ := abs_lt.mp hb
        have hy := hd.1
        refine ⟨0,⟨le_rfl,travel_nonneg xs D hd.2⟩,?_⟩
        simp only [zero_mul, add_zero]
        constructor <;> linarith [hy.1,hy.2]
      · rcases ha with now | later
        · exact (hit now.1).elim
        · have hk : step (ev e j (.site y)) z = z := by
            apply Prod.ext <;> simp [ev, step, kick, vert, indicator_of_notMem hit]
          change step (ev e j (.site y)) z ∈ active e j xs at later
          rw [hk] at later
          exact ih hd.2 z hs later

theorem support_area (D e j : ℝ) (hj : 0 ≤ j) (xs : List Action)
    (hd : inside D xs) (hT : travel xs ≤ D) :
    phaseMeasure (active e j xs) ≤ ENNReal.ofReal (2*D+2*e) +
      siteCount xs * (ENNReal.ofReal (2*e)*ENNReal.ofReal j) := by
  let R : Set Phase := Icc (-D-e) (D+e) ×ˢ Icc (0:ℝ) 1
  have sub : active e j xs ⊆ R ∪ ({z : Phase | z.2 < 0} ∩ active e j xs) := by
    intro z ha
    by_cases hn : z.2 < 0
    · exact Or.inr ⟨hn,ha⟩
    · have hs : z.2 ∈ Icc (0:ℝ) 1 := ⟨le_of_not_gt hn,initial_upper xs e j hj z ha⟩
      obtain ⟨t,ht,h0,h1⟩ := first_window D e j xs hd z hs ha
      have hp : t*z.2 ≤ t := by simpa using mul_le_mul_of_nonneg_left hs.2 ht.1
      have hq := mul_nonneg ht.1 hs.1
      exact Or.inl ⟨⟨by linarith [ht.2],by linarith⟩,hs⟩
  have hR : phaseMeasure R = ENNReal.ofReal (2*D+2*e) := by
    change (volume.prod volume) (Icc (-D-e) (D+e) ×ˢ Icc (0:ℝ) 1) = _
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    simp only [sub_zero, ENNReal.ofReal_one, mul_one]
    congr 1; ring
  exact (measure_mono sub).trans ((measure_union_le _ _).trans
    (add_le_add hR.le (negative_counted_cost e j hj xs)))

#print axioms first_window
#print axioms support_area
end FX014.Support
