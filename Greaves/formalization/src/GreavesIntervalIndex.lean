import GreavesInterval

/-!
The reconstructed products form a list, not necessarily a set. Move the
value-list counts to unique row indices without deduplicating values.
-/
namespace GreavesFinite

def intervalIndexValue (rows : List Nat) (i : Nat) : Nat :=
  rows[i]?.getD 0

theorem interval_range_index_values (rows : List Nat) :
    (List.range rows.length).map (intervalIndexValue rows) = rows := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_map, List.getElem_range]
  simp [intervalIndexValue, List.getElem?_eq_getElem hj]

theorem interval_tally_map (p : β → Bool) (f : α → β) (rows : List α) :
    tally p (rows.map f) = tally (fun i => p (f i)) rows := by
  induction rows with
  | nil => rfl
  | cons i rows ih => simp [tally, ih]

/-- Every modulus counts a repeated value once per authentic row index. -/
theorem interval_divisorCount_indexed (rows : List Nat) (d : Nat) :
    divisorCount (List.range rows.length) (intervalIndexValue rows) d =
      divisorCount rows id d := by
  calc
    _ = divisorCount ((List.range rows.length).map (intervalIndexValue rows)) id d :=
      (interval_tally_map (fun r : Nat => decide (d ∣ r)) (intervalIndexValue rows)
        (List.range rows.length)).symm
    _ = divisorCount rows id d := by rw [interval_range_index_values]

theorem interval_index_value_mem {rows : List Nat} {i : Nat} (hi : i < rows.length) :
    intervalIndexValue rows i ∈ rows := by
  simp [intervalIndexValue, List.getElem?_eq_getElem hi]

theorem interval_reconstruct_indexed (rows : List Nat) (Y X C : Nat) (hX : 0 < X)
    (hShort : ∀ d : Nat, 0 < d → d ≤ X →
      divisorCount rows id d = (Y+X)/d - Y/d)
    (hLong : ∀ d : Nat, X < d → divisorCount rows id d ≤ C) :
    rows.length = X ∧ (List.range X).Nodup ∧
    (∀ i ∈ List.range X, intervalIndexValue rows i ∈ rows) ∧
    (∀ d : Nat, 0 < d → d ≤ X →
      divisorCount (List.range X) (intervalIndexValue rows) d = (Y+X)/d - Y/d) ∧
    (∀ d : Nat, X < d →
      divisorCount (List.range X) (intervalIndexValue rows) d ≤ C) := by
  have hlen := interval_cardinality_from_short rows Y X hX hShort
  have hcount : ∀ d, divisorCount (List.range X) (intervalIndexValue rows) d =
      divisorCount rows id d := by
    intro d
    rw [← hlen, interval_divisorCount_indexed]
  refine ⟨hlen, List.nodup_range, ?_, ?_, ?_⟩
  · intro i hi
    exact interval_index_value_mem (by rw [hlen]; exact List.mem_range.mp hi)
  · intro d hd hdX
    rw [hcount]
    exact hShort d hd hdX
  · intro d hd
    rw [hcount]
    exact hLong d hd

#print axioms interval_range_index_values
#print axioms interval_tally_map
#print axioms interval_divisorCount_indexed
#print axioms interval_index_value_mem
#print axioms interval_reconstruct_indexed

end GreavesFinite
