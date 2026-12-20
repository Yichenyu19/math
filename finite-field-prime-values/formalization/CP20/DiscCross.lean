import CP20.PaperDisc

/-!
# Cross terms between separated lists

All estimates here use the actual orientations, not just formal signs.
-/
noncomputable section
open IsUltrametricDist
namespace CP20.Disc
open CP20.Roots
variable {K : Type} [NormedField K] {l m : List K} {r δ : K}

def shrink (r : K) (l : List K) := l.map (fun x => r*x)
def shifted (r δ : K) (l : List K) := l.map (fun x => r*x+δ)

theorem cross_reverse [CharP K 2] (hd : ∀ x ∈ l, ∀ y ∈ m, x ≠ y) :
    crossTerms entry l m + crossTerms entry m l = l.length * (m.length : K) := by
  induction l with
  | nil => simp [crossTerms]
  | cons x l ih =>
    have hi := ih (fun y hy => hd y (List.mem_cons_of_mem _ hy))
    have hf : (m.map (entry x)).sum + (m.map fun y => entry y x).sum = (m.length : K) := by
      rw [← List.sum_map_add]
      have he : (m.map fun y => entry x y + entry y x) = m.map (fun _ => (1 : K)) :=
        List.map_congr_left fun y hy => entry_swap (hd x (by simp) y hy)
      rw [he]
      simp
    simp only [crossTerms] at hi
    simp only [crossTerms,List.map_cons,List.sum_cons,List.sum_map_add,List.length_cons,
      Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rw [add_add_add_comm,hf,hi,add_comm]

variable [IsUltrametricDist K]

theorem small_sum {α : Type} {u : List α} {f : α → K}
    (h : ∀ x ∈ u, ‖f x‖ < 1) : ‖(u.map f).sum‖ < 1 := by
  induction u with
  | nil => simp
  | cons x u ih =>
    rw [List.map_cons,List.sum_cons]
    exact (norm_add_le_max _ _).trans_lt (max_lt (h x (by simp))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))))

theorem separated_cross (hl : ∀ x ∈ l, ‖x‖ < 1) (hm : ∀ y ∈ m, ‖y‖ = 1) :
    ‖crossTerms entry l m‖ < 1 := by
  apply small_sum
  intro x hx
  apply small_sum
  intro y hy
  have hn := (hl x hx).trans_eq (hm y hy).symm
  rw [entry,norm_div,norm_add_eq_max_of_norm_ne_norm hn.ne,max_eq_right hn.le,hm y hy,div_one]
  exact hl x hx

omit [IsUltrametricDist K] in
theorem separated_swap [CharP K 2] (hl : ∀ x ∈ l, ‖x‖ < 1) (hm : ∀ y ∈ m, ‖y‖ = 1)
    (he : 2 ∣ l.length) : orient (m ++ l) = orient (l ++ m) := by
  have h := cross_reverse (l:=l) (m:=m) (by
    intro x hx y hy h
    exact (hl x hx).ne (h ▸ hm y hy))
  rw [(CharP.cast_eq_zero_iff K 2 _).mpr he,zero_mul] at h
  have heq : crossTerms entry m l = crossTerms entry l m := by
    conv_rhs => rw [← add_zero (crossTerms entry l m),← h,← add_assoc,
      CharTwo.add_self_eq_zero,zero_add]
  rw [orient,orient,pairs_append,pairs_append,heq,add_comm (pairs entry m)]

omit [IsUltrametricDist K] in
theorem shrink_small (hl : ∀ x ∈ l, ‖x‖ ≤ 1) (hr : ‖r‖ < 1) :
    ∀ x ∈ shrink r l, ‖x‖ < 1 := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg r) (hl _ hy)).trans_lt hr

theorem shifted_unit (hl : ∀ x ∈ l, ‖x‖ ≤ 1) (hr : ‖r‖ < 1) (hδ : ‖δ‖ = 1) :
    ∀ x ∈ shifted r δ l, ‖x‖ = 1 := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have h : ‖r*y‖ < ‖δ‖ := (shrink_small hl hr _ (List.mem_map.mpr ⟨y,hy,rfl⟩)).trans_eq hδ.symm
  rw [norm_add_eq_max_of_norm_ne_norm h.ne,max_eq_right h.le,hδ]

end CP20.Disc
