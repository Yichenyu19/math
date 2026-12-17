import GreavesClassSplit

namespace GreavesFinite

noncomputable def r05TauLabels (beta U : Nat) : List Nat := by
  classical
  exact (List.range (U+1)).filter (fun u => decide (R05TauLabel beta U u))

theorem r05_mem_tauLabels (beta U u : Nat) :
    u ∈ r05TauLabels beta U ↔ R05TauLabel beta U u := by
  classical
  unfold r05TauLabels
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨by obtain ⟨_, _, _, _, _, _, hU⟩ := h; omega, h⟩⟩

def r05Cut (beta tau : Nat) (t : Bool) : Nat := if t then tau else beta

noncomputable def r05Classes (beta U : Nat) (t : Bool) : List Nat :=
  if t then r05TauLabels beta U else [1]

/-- Classify the original n, not a number after truncation. -/
noncomputable def r05Classify (beta tau U X n : Nat) : Option (Bool × Nat) := by
  classical
  exact if R05BetaRow beta X n then some (false,1)
    else if h : ∃ u, R05TauRow beta tau U X u n then some (true, Classical.choose h)
      else none

theorem r05_classify_spec (beta tau U X n : Nat) :
    match r05Classify beta tau U X n with
    | none => ¬ R05BetaRow beta X n ∧ ∀ u, ¬ R05TauRow beta tau U X u n
    | some (false, u) => u = 1 ∧ R05BetaRow beta X n
    | some (true, u) => R05TauRow beta tau U X u n := by
  classical
  by_cases h : R05BetaRow beta X n
  · rw [r05Classify, ite_eq_left h]
    exact ⟨rfl, h⟩
  · rw [r05Classify, ite_eq_right h]
    by_cases he : ∃ u, R05TauRow beta tau U X u n
    · rw [dite_eq_left he]
      exact Classical.choose_spec he
    · rw [dite_eq_right he]
      exact ⟨h, fun u hu => he ⟨u, hu⟩⟩

theorem r05_classify_tau_iff {beta tau U X u n : Nat} (hbt : beta ≤ tau) :
    r05Classify beta tau U X n = some (true,u) ↔ R05TauRow beta tau U X u n := by
  constructor
  · intro he
    have h := r05_classify_spec beta tau U X n
    rwa [he] at h
  · intro hu
    have h := r05_classify_spec beta tau U X n
    cases he : r05Classify beta tau U X n with
    | none => rw [he] at h; exact False.elim (h.2 u hu)
    | some v =>
      obtain ⟨t,v⟩ := v
      cases t <;> rw [he] at h
      · exact False.elim (r05_beta_tau_disjoint h.2 hu)
      · rw [r05_tau_label_unique hbt h hu]

theorem r05_classify_beta_iff {beta tau U X n : Nat} :
    r05Classify beta tau U X n = some (false,1) ↔ R05BetaRow beta X n := by
  constructor
  · intro he
    have h := r05_classify_spec beta tau U X n
    rw [he] at h
    exact h.2
  · intro h
    simp [r05Classify, h]

noncomputable def r05Bucket (beta tau U X Y : Nat) (k : Option (Bool × Nat)) : List Nat := by
  classical
  exact (translatedInterval Y X).filter (fun n => decide (r05Classify beta tau U X n = k))

noncomputable def r05Retained (beta tau U X Y : Nat) : List Nat :=
  r05Bucket beta tau U X Y none

noncomputable def r05Before (beta tau U X Y : Nat) (t : Bool) (u : Nat) : List Nat :=
  (r05Bucket beta tau U X Y (some (t,u))).map (fun n => n/u)

theorem r05_mem_bucket {beta tau U X Y n : Nat} {k : Option (Bool × Nat)} :
    n ∈ r05Bucket beta tau U X Y k ↔
      n ∈ translatedInterval Y X ∧ r05Classify beta tau U X n = k := by
  classical
  simp [r05Bucket]

theorem r05_reconstruct_bucket (beta tau U X Y : Nat) (t : Bool) (u : Nat) :
    (r05Before beta tau U X Y t u).map (fun m => u*m) =
      r05Bucket beta tau U X Y (some (t,u)) := by
  have hh : ∀ n ∈ r05Bucket beta tau U X Y (some (t,u)), u*(n/u) = n := by
    intro n hn
    have hr := r05_classify_spec beta tau U X n
    rw [(r05_mem_bucket.mp hn).2] at hr
    cases t
    · simp [hr.1]
    · exact (r05_tau_quotient hr).1.symm
  simp only [r05Before, List.map_map]
  exact (List.map_congr_left (g := id) hh).trans (List.map_id _)

theorem r05_before_rough (beta tau U X Y : Nat) (t : Bool) (u : Nat)
    (m : Nat) (hm : m ∈ r05Before beta tau U X Y t u) :
    IntervalRoughPrimes (r05Cut beta tau t) m ∧ R05NoSquares (r05Cut beta tau t) X m := by
  obtain ⟨n, hn, he⟩ := List.mem_map.mp hm
  have h := r05_classify_spec beta tau U X n
  rw [(r05_mem_bucket.mp hn).2] at h
  rw [← he]
  cases t
  · simpa [r05Cut, h.1, R05BetaRow] using h.2
  · exact (r05_tau_quotient h).2

private theorem r05_count_filter_exact (rows : List Nat) (p : Nat → Bool) (a : Nat) :
    (rows.filter p).count a = if p a then rows.count a else 0 := by
  by_cases h : p a = true
  · rw [ite_eq_left h]
    exact List.count_filter h
  · rw [ite_eq_right h]
    exact List.count_eq_zero.mpr (fun hm => h (List.mem_filter.mp hm).2)

private theorem r05_count_buckets {κ : Type} [DecidableEq κ] (rows : List Nat)
    (f : Nat → κ) (keys : List κ) (hn : keys.Nodup) (a : Nat) :
    (keys.flatMap (fun k => rows.filter (fun n => decide (f n = k)))).count a =
      if f a ∈ keys then rows.count a else 0 := by
  induction keys with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨hhead, htail⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons, List.count_append, r05_count_filter_exact, ih htail]
    by_cases h : f a = k
    · subst k
      simp [hhead]
    · simp [List.mem_cons, h]

private theorem r05_buckets_perm {κ : Type} [DecidableEq κ] (rows : List Nat)
    (f : Nat → κ) (keys : List κ) (hn : keys.Nodup)
    (hCover : ∀ n ∈ rows, f n ∈ keys) :
    (keys.flatMap (fun k => rows.filter (fun n => decide (f n = k)))).Perm rows := by
  apply List.perm_iff_count.mpr
  intro n
  rw [r05_count_buckets rows f keys hn n]
  by_cases h : n ∈ rows
  · rw [ite_eq_left (hCover n h)]
  · simp [List.count_eq_zero.mpr h]

noncomputable def r05Keys (beta U : Nat) : List (Option (Bool × Nat)) :=
  none :: some (false,1) :: (r05TauLabels beta U).map (fun u => some (true,u))

private theorem r05_keys_nodup (beta U : Nat) : (r05Keys beta U).Nodup := by
  have hbase : (r05TauLabels beta U).Nodup :=
    List.filter_sublist.nodup List.nodup_range
  have hmap : ((r05TauLabels beta U).map (fun u => some (true,u))).Nodup := by
    apply List.Pairwise.map _ _ hbase
    intro u v hv he
    exact hv (by simpa using he)
  simpa [r05Keys, List.nodup_cons, List.mem_map] using hmap

/-- Genuine interval coverage: the canonical class partition reconstructs
exactly the original values, not merely matching their modulus counts. -/
theorem r05_original_interval_perm (beta tau U X Y : Nat) :
    (intervalCombined (r05Retained beta tau U X Y) [false,true] (r05Classes beta U)
      (fun t u => (r05Before beta tau U X Y t u).map (fun m => u*m))).Perm
      (translatedInterval Y X) := by
  classical
  have hcover : ∀ n ∈ translatedInterval Y X, r05Classify beta tau U X n ∈ r05Keys beta U := by
    intro n _
    have h := r05_classify_spec beta tau U X n
    cases he : r05Classify beta tau U X n with
    | none => simp [r05Keys]
    | some v =>
      obtain ⟨t,u⟩ := v
      cases t <;> rw [he] at h
      · simp [r05Keys, h.1]
      · have hmem := (r05_mem_tauLabels beta U u).mpr h.1
        simp [r05Keys, hmem]
  have hh := r05_buckets_perm (translatedInterval Y X)
    (r05Classify beta tau U X) (r05Keys beta U) (r05_keys_nodup beta U) hcover
  simp only [intervalCombined, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    r05Classes, Bool.false_eq_true, ite_false, ite_true, r05_reconstruct_bucket]
  simpa only [r05Retained, r05Bucket, r05Keys, List.flatMap_cons, List.flatMap_map,
    Function.comp_def, List.append_assoc] using hh

#print axioms r05_mem_tauLabels
#print axioms r05_classify_spec
#print axioms r05_classify_tau_iff
#print axioms r05_classify_beta_iff
#print axioms r05_mem_bucket
#print axioms r05_reconstruct_bucket
#print axioms r05_before_rough
#print axioms r05_count_filter_exact
#print axioms r05_count_buckets
#print axioms r05_buckets_perm
#print axioms r05_keys_nodup
#print axioms r05_original_interval_perm

end GreavesFinite

#print axioms GreavesFinite.r05_count_filter_exact

#print axioms GreavesFinite.r05_count_buckets

#print axioms GreavesFinite.r05_buckets_perm

#print axioms GreavesFinite.r05_keys_nodup
