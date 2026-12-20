import Crossing
import PairArea

/- FX014. Site tests concern the incoming section, not the slope after the kick.
   The middle word is the actual chronological subword, excluding its endpoints.
   No absence of uncounted kicks is hypothesized. -/
noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace FX014.History
open FX013 FX013.Cross

def travel : List Action → ℝ
  | [] => 0
  | .flight t :: xs => t + travel xs
  | .site _ :: xs => travel xs

/-- No observed hit on this interval, nonnegative entrance slope, and exit
slope at most one imply that the whole orbit is the free-flight orbit. -/
theorem free_segment (e j : ℝ) (hj : 0 ≤ j) (xs : List Action) (z : Phase)
    (hlo : 0 ≤ z.2) (hhi : (run (xs.map (ev e j)) z).2 ≤ 1)
    (hq : z ∉ active e j xs) :
    run (xs.map (ev e j)) z = flight (travel xs) z := by
  induction xs generalizing z with
  | nil =>
    apply Prod.ext <;> simp [run, travel, flight]
  | cons a xs ih =>
    have ha : z ∉ counted e a := fun h => hq (Or.inl h)
    have hb : step (ev e j a) z ∉ active e j xs := fun h => hq (Or.inr h)
    have hu : (run (xs.map (ev e j)) (step (ev e j a) z)).2 ≤ 1 := hhi
    have h1 := slope_step e j hj a z
    have h2 := slope_run e j hj xs (step (ev e j a) z)
    have hfree := ih (step (ev e j a) z) (hlo.trans h1) hu hb
    change run (xs.map (ev e j)) (step (ev e j a) z) = _
    rw [hfree]
    cases a with
    | flight t =>
      apply Prod.ext <;> simp [travel, flight, step, ev, add_mul]; ring
    | site y =>
      have hout : z.1 ∉ Metric.ball y e :=
        fun h => ha ⟨h, hlo, (h1.trans h2).trans hu⟩
      simp [travel, ev, step, kick, vert, flight, Set.indicator_of_notMem hout]

/-- Both endpoints hit, no counted site in between. The first kick is applied
before the actual middle subword. No restriction is imposed on prefix slopes. -/
def consecutive (yi yj e j : ℝ) (xs : List Action) : Set Phase :=
  {z | z ∈ hitRect yi e ∧ kick yi e j z ∉ active e j xs ∧
    run (xs.map (ev e j)) (kick yi e j z) ∈ hitRect yj e}

theorem consecutive_data (yi yj e j : ℝ) (hj : 0 ≤ j) (xs : List Action) (z : Phase)
    (h : z ∈ consecutive yi yj e j xs) :
    z ∈ FX014.pairStrip yi yj e j (travel xs) ∧ z.2 + j ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hi, hq, hf⟩ := h
  have hy : z.1 ∈ Metric.ball yi e := hi.1
  have hkick : kick yi e j z = (z.1, z.2 + j) := by
    simp [kick, vert, Set.indicator_of_mem hy]
  have hl : 0 ≤ (kick yi e j z).2 := by
    rw [hkick]
    exact add_nonneg hi.2.1 hj
  have hr := free_segment e j hj xs (kick yi e j z) hl hf.2.2 hq
  rw [hr, hkick] at hf
  exact ⟨⟨hy, hf.1⟩, hf.2⟩

theorem consecutive_subset_strip (yi yj e j : ℝ) (hj : 0 ≤ j) (xs : List Action) :
    consecutive yi yj e j xs ⊆ FX014.pairStrip yi yj e j (travel xs) :=
  fun z h => (consecutive_data yi yj e j hj xs z h).1

theorem compatible (yi yj e j : ℝ) (hj : 0 ≤ j) (xs : List Action)
    (ht : 0 ≤ travel xs) (z : Phase) (h : z ∈ consecutive yi yj e j xs) :
    |yj - yi| ≤ travel xs + 2*e := by
  obtain ⟨hs, hp⟩ := consecutive_data yi yj e j hj xs z h
  have hy : |z.1 - yi| < e := by simpa [Metric.mem_ball, Real.dist_eq] using hs.1
  have he : |z.1 + travel xs*(z.2+j) - yj| < e := by
    simpa [Metric.mem_ball, Real.dist_eq] using hs.2
  obtain ⟨hy0, hy1⟩ := abs_lt.mp hy
  obtain ⟨he0, he1⟩ := abs_lt.mp he
  have hm0 := mul_nonneg ht hp.1
  have hm1 := mul_le_mul_of_nonneg_left hp.2 ht
  rw [mul_one] at hm1
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The area bound for actual consecutive counted hits after *any* prefix. -/
theorem actual_pair_area (pre : List Event) (yi yj e j : ℝ) (he : 0 ≤ e)
    (hj : 0 ≤ j) (xs : List Action) (ht : 0 < travel xs) :
    phaseMeasure ((run pre) ⁻¹' consecutive yi yj e j xs) ≤
      ENNReal.ofReal (4*e^2 / travel xs) := by
  exact (measure_mono (preimage_mono (consecutive_subset_strip yi yj e j hj xs))).trans_eq
    (FX014.pairStrip_preimage_mass pre yi yj e j (travel xs) he ht)

theorem active_meas (e j : ℝ) : ∀ xs, MeasurableSet (active e j xs)
  | [] => MeasurableSet.empty
  | a :: xs => by
      have h : MeasurableSet (counted e a) := by
        cases a with
        | flight _ => exact MeasurableSet.empty
        | site _ => exact Metric.isOpen_ball.measurableSet.prod measurableSet_Icc
      exact h.union ((step_mp _).measurable (active_meas e j xs))

theorem consecutive_meas (yi yj e j : ℝ) (xs : List Action) :
    MeasurableSet (consecutive yi yj e j xs) := by
  have hr (y : ℝ) : MeasurableSet (hitRect y e) :=
    Metric.isOpen_ball.measurableSet.prod measurableSet_Icc
  exact (hr yi).inter (((kick_mp yi e j).measurable (active_meas e j xs).compl).inter
    ((kick_mp yi e j).measurable ((run_mp (xs.map (ev e j))).measurable (hr yj))))

/-- Finite-family counting with multiplicity: overlapping phase events do not
need independence or disjointness. Supply every eligible ordered pair once. -/
theorem integral_actual_pairs {ι : Type*} (I : Finset ι) (pre : ι → List Event)
    (yi yj : ι → ℝ) (xs : ι → List Action) (e j : ℝ) (he : 0 ≤ e) (hj : 0 ≤ j)
    (ht : ∀ i ∈ I, 0 < travel (xs i)) :
    (∫⁻ z, ∑ i ∈ I, ((run (pre i)) ⁻¹' consecutive (yi i) (yj i) e j (xs i)).indicator
      (fun _ => (1 : ℝ≥0∞)) z ∂phaseMeasure) ≤
        ∑ i ∈ I, ENNReal.ofReal (4*e^2 / travel (xs i)) := by
  classical
  have hm (i : ι) : MeasurableSet ((run (pre i)) ⁻¹' consecutive (yi i) (yj i) e j (xs i)) :=
    (run_mp (pre i)).measurable (consecutive_meas _ _ _ _ _)
  rw [lintegral_finset_sum _ (fun i _ => measurable_const.indicator (hm i))]
  simp_rw [lintegral_indicator_const (hm _) 1, one_mul]
  exact Finset.sum_le_sum fun i hi => actual_pair_area (pre i) (yi i) (yj i) e j he hj (xs i) (ht i hi)

/-- Impossible endpoint heights contribute exactly zero, also after any prefix. -/
theorem actual_pair_area_eligible (pre : List Event) (yi yj e j : ℝ) (he : 0 ≤ e)
    (hj : 0 ≤ j) (xs : List Action) (ht : 0 < travel xs) :
    phaseMeasure ((run pre) ⁻¹' consecutive yi yj e j xs) ≤
      if |yj-yi| ≤ travel xs + 2*e then ENNReal.ofReal (4*e^2 / travel xs) else 0 := by
  split_ifs with h
  · exact actual_pair_area pre yi yj e j he hj xs ht
  · have hempty : consecutive yi yj e j xs = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun z hz => h (compatible yi yj e j hj xs ht.le z hz)
    simp [hempty]

/-- All actual pairs can be included in the index set, not just those known
in advance to have compatible heights. Only geometrically eligible pairs are
charged. This is the bridge to the independent per-site packing estimate. -/
theorem integral_actual_pairs_eligible {ι : Type*} (I : Finset ι) (pre : ι → List Event)
    (yi yj : ι → ℝ) (xs : ι → List Action) (e j : ℝ) (he : 0 ≤ e) (hj : 0 ≤ j)
    (ht : ∀ i ∈ I, 0 < travel (xs i)) :
    (∫⁻ z, ∑ i ∈ I, ((run (pre i)) ⁻¹' consecutive (yi i) (yj i) e j (xs i)).indicator
      (fun _ => (1 : ℝ≥0∞)) z ∂phaseMeasure) ≤
      ∑ i ∈ I.filter (fun i => |yj i - yi i| ≤ travel (xs i) + 2*e),
        ENNReal.ofReal (4*e^2 / travel (xs i)) := by
  classical
  have hm (i : ι) : MeasurableSet ((run (pre i)) ⁻¹' consecutive (yi i) (yj i) e j (xs i)) :=
    (run_mp (pre i)).measurable (consecutive_meas _ _ _ _ _)
  rw [lintegral_finset_sum _ (fun i _ => measurable_const.indicator (hm i))]
  simp_rw [lintegral_indicator_const (hm _) 1, one_mul]
  rw [Finset.sum_filter]
  exact Finset.sum_le_sum fun i hi => actual_pair_area_eligible (pre i) (yi i) (yj i) e j he hj (xs i) (ht i hi)

#print axioms integral_actual_pairs_eligible

#print axioms integral_actual_pairs

#print axioms free_segment
#print axioms compatible
#print axioms actual_pair_area
end FX014.History
