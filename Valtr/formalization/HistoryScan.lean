import History

/- Reindex the middle-word definition by genuine site prefixes of the full
chronological word. There is no assumption about trajectories in the prefix. -/
noncomputable section
open Set
namespace FX014.History
open FX013 FX013.Cross

theorem appears_at_prefix (e j : ℝ) (pre post : List Action) (y : ℝ) (z : Phase)
    (hit : run (pre.map (ev e j)) z ∈ hitRect y e) :
    z ∈ active e j (pre ++ .site y :: post) := by
  induction pre generalizing z with
  | nil => exact Or.inl hit
  | cons a pre ih => exact Or.inr (ih (step (ev e j a) z) hit)

/-- The recursive predicate is precisely the existence of a site prefix at
which the incoming state is counted, not an axiom about which sites occur. -/
theorem active_iff_site_prefix (e j : ℝ) (xs : List Action) (z : Phase) :
    z ∈ active e j xs ↔ ∃ (p : List Action) (y : ℝ) (s : List Action),
        xs = p ++ .site y :: s ∧ run (p.map (ev e j)) z ∈ hitRect y e := by
  constructor
  · intro h
    induction xs generalizing z with
    | nil => exact h.elim
    | cons a xs ih =>
      rcases h with h | h
      · cases a with
        | flight _ => exact h.elim
        | site y => exact ⟨[], y, xs, rfl, h⟩
      · obtain ⟨p, y, s, he, hh⟩ := ih (step (ev e j a) z) h
        exact ⟨a :: p, y, s, congrArg (List.cons a) he, hh⟩
  · rintro ⟨p, y, s, rfl, h⟩
    exact appears_at_prefix e j p s y z h

theorem run_cat (p s : List Event) (z : Phase) : run (p ++ s) z = run s (run p z) := by
  induction p generalizing z with
  | nil => rfl
  | cons a p ih => exact ih (step a z)

def incoming (e j : ℝ) (p : List Action) (z : Phase) : Phase := run (p.map (ev e j)) z

theorem incoming_cat_site (e j yi : ℝ) (p xs : List Action) (z : Phase) :
    incoming e j (p ++ .site yi :: xs) z =
      incoming e j xs (kick yi e j (incoming e j p z)) := by
  unfold incoming
  rw [List.map_append, run_cat]
  rfl

/-- Both endpoints and every intervening site are now tested in global
coordinates, on the same orbit from z, even with arbitrary earlier kicks. -/
theorem global_consecutive_iff (yi yj e j : ℝ) (p xs : List Action) (z : Phase) :
    incoming e j p z ∈ consecutive yi yj e j xs ↔
      incoming e j p z ∈ hitRect yi e ∧
      (∀ (u : List Action) (q : ℝ) (v : List Action), xs = u ++ .site q :: v →
        incoming e j (p ++ .site yi :: u) z ∉ hitRect q e) ∧
      incoming e j (p ++ .site yi :: xs) z ∈ hitRect yj e := by
  simp only [incoming_cat_site]
  constructor
  · rintro ⟨hi, hm, hj⟩
    refine ⟨hi, ?_, hj⟩
    intro u q v he hh
    exact hm ((active_iff_site_prefix _ _ _ _).mpr ⟨u, q, v, he, hh⟩)
  · rintro ⟨hi, hm, hj⟩
    refine ⟨hi, ?_, hj⟩
    intro h
    obtain ⟨u, q, v, he, hh⟩ := (active_iff_site_prefix _ _ _ _).mp h
    exact hm u q v he hh

/-- From an initial abscissa to a final abscissa, visit all middle sites in
the supplied order. The endpoint sites themselves are deliberately excluded. -/
def between (x : ℝ) : List (ℝ × ℝ) → ℝ → List Action
  | [], u => [.flight (u-x)]
  | q :: qs, u => .flight (q.1-x) :: .site q.2 :: between q.1 qs u

theorem travel_between (x : ℝ) (qs : List (ℝ × ℝ)) (u : ℝ) :
    travel (between x qs u) = u-x := by
  induction qs generalizing x with
  | nil => simp [between, travel]
  | cons q qs ih => simp only [between, travel, ih]; ring

/-- Earlier geometric sites, intervening geometric sites and endpoint
coordinates determine both words. No hypothesis is required identifying the
sum of flight times with the difference of the endpoint abscissae. -/
theorem geometric_pair_area (origin xi xj yi yj e j : ℝ)
    (earlier middle : List (ℝ × ℝ)) (he : 0 ≤ e) (hj : 0 ≤ j) (hx : xi < xj) :
    phaseMeasure ((run ((between origin earlier xi).map (ev e j))) ⁻¹'
      consecutive yi yj e j (between xi middle xj)) ≤
      ENNReal.ofReal (4*e^2 / (xj-xi)) := by
  have ht : 0 < travel (between xi middle xj) := by
    rw [travel_between]; exact sub_pos.mpr hx
  simpa only [travel_between] using
    actual_pair_area ((between origin earlier xi).map (ev e j)) yi yj e j he hj
      (between xi middle xj) ht

#print axioms geometric_pair_area

#print axioms global_consecutive_iff
end FX014.History
