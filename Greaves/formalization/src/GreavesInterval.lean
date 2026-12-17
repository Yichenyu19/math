import GreavesFinite

/-!
R37 (end.tex, first two paragraphs): exact arithmetic for the old
translated interval and recombination of jointly rounded threshold
classes. Local class theorems express individual divisibility after
factoring a modulus into its small and rough parts.
-/
namespace GreavesFinite

theorem interval_tally_append {p : α → Bool} (xs ys : List α) :
    tally p (xs ++ ys) = tally p xs + tally p ys := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih => simp [tally, ih, Nat.add_assoc]

theorem interval_divisorCount_append (xs ys : List α) (a : α → Nat) (d : Nat) :
    divisorCount (xs ++ ys) a d = divisorCount xs a d + divisorCount ys a d :=
  interval_tally_append xs ys

theorem interval_divisorCount_perm {xs ys : List α} (h : xs.Perm ys) (a : α → Nat) (d : Nat) :
    divisorCount xs a d = divisorCount ys a d := by
  unfold divisorCount
  induction h with
  | nil => rfl
  | cons i h ih => simp [tally, ih]
  | swap i j l => simp [tally, Nat.add_left_comm]
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The natural numbers in (Y,Y+X], in order and listed once each. -/
def translatedInterval (Y X : Nat) : List Nat :=
  (List.range X).map (fun k => Y + k + 1)

theorem translatedInterval_length (Y X : Nat) :
    (translatedInterval Y X).length = X := by
  simp [translatedInterval]

theorem translatedInterval_nodup (Y X : Nat) :
    (translatedInterval Y X).Nodup := by
  unfold translatedInterval
  apply List.Pairwise.map _ _ List.nodup_range
  intro a b h he
  exact h (by omega)

theorem translatedInterval_mem (Y X n : Nat) :
    n ∈ translatedInterval Y X ↔ Y < n ∧ n ≤ Y + X := by
  simp only [translatedInterval, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, he⟩
    omega
  · intro h
    exact ⟨n-Y-1, by omega, by omega⟩

private theorem translatedInterval_succ (Y X : Nat) :
    translatedInterval Y (X+1) = translatedInterval Y X ++ [Y+X+1] := by
  unfold translatedInterval
  rw [List.range_succ, List.map_append]
  rfl

/-- Count positive multiples in the actual interval via the successor
step for Euclidean division. No arbitrary divisor table is assumed. -/
theorem translatedInterval_modulus (Y X d : Nat) :
    divisorCount (translatedInterval Y X) id d = (Y+X)/d - Y/d := by
  induction X with
  | zero => simp [translatedInterval, divisorCount, tally]
  | succ X ih =>
    rw [translatedInterval_succ, interval_divisorCount_append, ih]
    have hs : divisorCount [Y+X+1] id d = if d ∣ Y+X+1 then 1 else 0 := by
      simp [divisorCount, tally]
    have hle : Y/d ≤ (Y+X)/d := Nat.div_le_div_right (by omega)
    have ha : Y+X.succ = Y+X+1 := by omega
    rw [hs, ha, Nat.succ_div]
    omega

theorem translatedInterval_long_le_one (Y X d : Nat) (hX : X < d) :
    divisorCount (translatedInterval Y X) id d ≤ 1 := by
  rw [translatedInterval_modulus]
  have hh := (interval_discrepancy Y X d (by omega)).1
  unfold discrepancy at hh
  by_cases hc : (Y+X)/d - Y/d ≤ 1
  · exact hc
  · have hm := Nat.mul_le_mul_left d (by omega : 2 ≤ (Y+X)/d - Y/d)
    rw [Nat.mul_two] at hm
    omega

theorem interval_divisorCount_one (xs : List α) (a : α → Nat) :
    divisorCount xs a 1 = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [divisorCount, tally] at ih ⊢; omega

theorem interval_cardinality_from_short (ys : List Nat) (Y X : Nat)
    (hX : 0 < X) (hShort : ∀ d : Nat, 0 < d → d ≤ X →
      divisorCount ys id d = (Y+X)/d - Y/d) : ys.length = X := by
  have h := hShort 1 (by decide) (by omega)
  rw [interval_divisorCount_one] at h
  simpa using h

theorem interval_flatMap_count_eq (xs : List α) (old new : α → List Nat) (d : Nat)
    (heq : ∀ i ∈ xs, divisorCount (new i) id d = divisorCount (old i) id d) :
    divisorCount (xs.flatMap new) id d = divisorCount (xs.flatMap old) id d := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons,
      interval_divisorCount_append, interval_divisorCount_append,
      heq i (by simp), ih (fun j hj => heq j (List.mem_cons_of_mem _ hj))]

theorem interval_flatMap_count_le (xs : List α) (old new : α → List Nat) (K : α → Nat)
    (d : Nat) (h : ∀ i ∈ xs, divisorCount (new i) id d ≤ divisorCount (old i) id d + K i) :
    divisorCount (xs.flatMap new) id d ≤ divisorCount (xs.flatMap old) id d + (xs.map K).sum := by
  induction xs with
  | nil => simp [divisorCount, tally]
  | cons i xs ih =>
    have hh := h i (by simp)
    have ht := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    simp only [List.flatMap_cons, interval_divisorCount_append, List.map_cons, List.sum_cons]
    omega

def intervalCombined (retained : List Nat) (ts : List τ) (classes : τ → List υ)
    (value : τ → υ → List Nat) : List Nat :=
  retained ++ ts.flatMap (fun t => (classes t).flatMap (value t))

/-- A threshold can have a mixture of matched classes and a jointly
bounded subfamily. Bounds apply to aggregate counts, not one bound
per class. The subfamily may vary with the modulus and threshold. -/
theorem interval_reconstruct_partition (Y X : Nat) (retained : List Nat) (ts : List τ)
    (classes : τ → List υ) (before after : τ → υ → List Nat) (K : τ → Nat)
    (hOriginal : (intervalCombined retained ts classes before).Perm (translatedInterval Y X))
    (hShort : ∀ d : Nat, 0 < d → d ≤ X → ∀ t ∈ ts, ∀ u ∈ classes t,
      divisorCount (after t u) id d = divisorCount (before t u) id d)
    (hLong : ∀ d : Nat, X < d → ∀ t ∈ ts, ∃ matched unmatched : List υ,
      (matched ++ unmatched).Perm (classes t) ∧
      (∀ u ∈ matched, divisorCount (after t u) id d = divisorCount (before t u) id d) ∧
      divisorCount (unmatched.flatMap (after t)) id d ≤
        divisorCount (unmatched.flatMap (before t)) id d + K t) :
    (∀ d : Nat, 0 < d → d ≤ X →
      divisorCount (intervalCombined retained ts classes after) id d = (Y+X)/d - Y/d) ∧
    (∀ d : Nat, X < d →
      divisorCount (intervalCombined retained ts classes after) id d ≤ 1 + (ts.map K).sum) := by
  constructor
  · intro d hd hdX
    have heq := interval_flatMap_count_eq ts
      (fun t => (classes t).flatMap (before t))
      (fun t => (classes t).flatMap (after t)) d
      (fun t ht => interval_flatMap_count_eq (classes t) (before t) (after t) d
        (hShort d hd hdX t ht))
    have hOld := interval_divisorCount_perm hOriginal id d
    have hTarget := translatedInterval_modulus Y X d
    unfold intervalCombined at hOld ⊢
    rw [interval_divisorCount_append, heq, ← interval_divisorCount_append, hOld, hTarget]
  · intro d hdX
    have hOne : ∀ t ∈ ts,
        divisorCount ((classes t).flatMap (after t)) id d ≤
          divisorCount ((classes t).flatMap (before t)) id d + K t := by
      intro t ht
      obtain ⟨matched, unmatched, hperm, hmatch, hbound⟩ := hLong d hdX t ht
      have hOld := interval_divisorCount_perm (hperm.flatMap_right (before t)) id d
      have hNew := interval_divisorCount_perm (hperm.flatMap_right (after t)) id d
      have hEq := interval_flatMap_count_eq matched (before t) (after t) d hmatch
      simp only [List.flatMap_append, interval_divisorCount_append] at hOld hNew
      omega
    have hb := interval_flatMap_count_le ts
      (fun t => (classes t).flatMap (before t)) (fun t => (classes t).flatMap (after t))
      K d hOne
    have hOrig := interval_divisorCount_perm hOriginal id d
    have hOne' := translatedInterval_long_le_one Y X d hdX
    unfold intervalCombined at hOrig ⊢
    rw [interval_divisorCount_append] at hOrig ⊢
    omega

/-- The common R37 specialization: a fixed threshold either matches all
its class counts for d, or has jointly bounded total new count. -/
theorem interval_reconstruct_grouped (Y X : Nat) (retained : List Nat) (ts : List τ)
    (classes : τ → List υ) (before after : τ → υ → List Nat) (K : τ → Nat)
    (hOriginal : (intervalCombined retained ts classes before).Perm (translatedInterval Y X))
    (hShort : ∀ d : Nat, 0 < d → d ≤ X → ∀ t ∈ ts, ∀ u ∈ classes t,
      divisorCount (after t u) id d = divisorCount (before t u) id d)
    (hLong : ∀ d : Nat, X < d → ∀ t ∈ ts,
      (∀ u ∈ classes t, divisorCount (after t u) id d = divisorCount (before t u) id d) ∨
        divisorCount ((classes t).flatMap (after t)) id d ≤ K t) :
    (∀ d : Nat, 0 < d → d ≤ X →
      divisorCount (intervalCombined retained ts classes after) id d = (Y+X)/d - Y/d) ∧
    (∀ d : Nat, X < d →
      divisorCount (intervalCombined retained ts classes after) id d ≤ 1 + (ts.map K).sum) := by
  apply interval_reconstruct_partition Y X retained ts classes before after K hOriginal hShort
  intro d hdX t ht
  rcases hLong d hdX t ht with hmatch | hbound
  · exact ⟨classes t, [], by simp, hmatch, by simp [divisorCount, tally]⟩
  · refine ⟨[], classes t, by simp, by simp, ?_⟩
    exact Nat.le_trans hbound (Nat.le_add_left _ _)

/-- Separate the factors of a modulus between a fixed smooth label and
a rough part, using coprimality only across the two groups. -/
theorem interval_class_divisibility (d₀ d₁ u m : Nat)
    (h₀ : Nat.Coprime d₀ m) (h₁ : Nat.Coprime d₁ u) :
    d₀*d₁ ∣ u*m ↔ d₀ ∣ u ∧ d₁ ∣ m := by
  constructor
  · intro hd
    have hleft := Nat.dvd_trans (Nat.dvd_mul_right d₀ d₁) hd
    have hright := Nat.dvd_trans (Nat.dvd_mul_left d₁ d₀) hd
    exact ⟨Nat.Coprime.dvd_of_dvd_mul_right h₀ hleft,
      Nat.Coprime.dvd_of_dvd_mul_left h₁ hright⟩
  · rintro ⟨hleft, hright⟩
    exact Nat.mul_dvd_mul hleft hright

theorem interval_class_count (rows : List Nat) (d₀ d₁ u : Nat)
    (h₀ : ∀ m ∈ rows, Nat.Coprime d₀ m) (h₁ : Nat.Coprime d₁ u) :
    divisorCount (rows.map (fun m => u*m)) id (d₀*d₁) =
      if d₀ ∣ u then divisorCount rows id d₁ else 0 := by
  induction rows with
  | nil => simp [divisorCount, tally]
  | cons m rows ih =>
    have hc := interval_class_divisibility d₀ d₁ u m (h₀ m (by simp)) h₁
    have ht := ih (fun n hn => h₀ n (List.mem_cons_of_mem _ hn))
    change (if decide (d₀*d₁ ∣ u*m) then 1 else 0) +
        divisorCount (rows.map (fun m => u*m)) id (d₀*d₁) =
      if d₀ ∣ u then (if decide (d₁ ∣ m) then 1 else 0) + divisorCount rows id d₁ else 0
    rw [ht]
    by_cases hu : d₀ ∣ u <;> simp [hc, hu]

theorem interval_class_matched (old new : List Nat) (d₀ d₁ u : Nat)
    (h₀old : ∀ m ∈ old, Nat.Coprime d₀ m)
    (h₀new : ∀ m ∈ new, Nat.Coprime d₀ m) (h₁ : Nat.Coprime d₁ u)
    (hEq : divisorCount new id d₁ = divisorCount old id d₁) :
    divisorCount (new.map (fun m => u*m)) id (d₀*d₁) =
      divisorCount (old.map (fun m => u*m)) id (d₀*d₁) := by
  rw [interval_class_count new d₀ d₁ u h₀new h₁, interval_class_count old d₀ d₁ u h₀old h₁, hEq]

theorem interval_threshold_full_count_le_rough (classes : List υ) (labels : υ → Nat)
    (after : υ → List Nat) (d₀ d₁ : Nat)
    (h₀ : ∀ u ∈ classes, ∀ m ∈ after u, Nat.Coprime d₀ m)
    (h₁ : ∀ u ∈ classes, Nat.Coprime d₁ (labels u)) :
    divisorCount (classes.flatMap (fun u => (after u).map (fun m => labels u*m))) id (d₀*d₁) ≤
      divisorCount (classes.flatMap after) id d₁ := by
  induction classes with
  | nil => exact Nat.le_refl 0
  | cons u classes ih =>
    have ht := ih (fun v hv => h₀ v (List.mem_cons_of_mem _ hv))
      (fun v hv => h₁ v (List.mem_cons_of_mem _ hv))
    simp only [List.flatMap_cons, interval_divisorCount_append]
    rw [interval_class_count (after u) d₀ d₁ (labels u) (h₀ u (by simp)) (h₁ u (by simp))]
    by_cases h : d₀ ∣ labels u <;> simp [h] <;> omega

#print axioms interval_tally_append
#print axioms interval_divisorCount_append
#print axioms interval_divisorCount_perm
#print axioms translatedInterval_length
#print axioms translatedInterval_nodup
#print axioms translatedInterval_mem
#print axioms translatedInterval_succ
#print axioms translatedInterval_modulus
#print axioms translatedInterval_long_le_one
#print axioms interval_divisorCount_one
#print axioms interval_cardinality_from_short
#print axioms interval_flatMap_count_eq
#print axioms interval_flatMap_count_le
#print axioms interval_reconstruct_partition
#print axioms interval_reconstruct_grouped
#print axioms interval_class_divisibility
#print axioms interval_class_count
#print axioms interval_class_matched
#print axioms interval_threshold_full_count_le_rough

end GreavesFinite

#print axioms GreavesFinite.translatedInterval_succ
