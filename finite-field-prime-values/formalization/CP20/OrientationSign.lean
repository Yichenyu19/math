import CP20.DiscPreferred

/-!
# The preferred ordering is an honest parity class

Comparing two labelings allows an arbitrary transposition to be
moved to the front without changing the difference in orientation.
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm
namespace CP20.Disc
open CP20.Roots
variable {K α : Type} [NormedField K] [CharP K 2]
variable {l t : List α} {z w : α → K}

theorem relabel_difference (hz : Function.Injective z) (hw : Function.Injective w)
    (h : l.Perm t) (hl : l.Nodup) :
    orient (l.map z)+orient (l.map w) = orient (t.map z)+orient (t.map w) := by
  induction h with
  | nil => rfl
  | @cons a u v h ih =>
    have he (f : α → K) :
        ((u.map f).map (entry (f a))).sum = ((v.map f).map (entry (f a))).sum :=
      ((h.map f).map _).sum_eq
    simp only [List.map_cons,orient,pairs,he]
    rw [add_add_add_comm,add_add_add_comm _ (pairs _ (v.map z))]
    exact congrArg (_ + ·) (ih (List.nodup_cons.mp hl).2)
  | swap a b u =>
    have hne : a ≠ b := fun h' => (List.nodup_cons.mp hl).1 (by simp [h'])
    simp only [List.map_cons]
    rw [front_exchange (hz.ne hne),front_exchange (hw.ne hne),add_add_add_comm,
      CharTwo.add_self_eq_zero,add_zero]
  | trans h _ ih ih' => exact (ih hl).trans (ih' (h.nodup hl))

variable [DecidableEq α]

theorem relabel_swap (hz : Function.Injective z) (hl : l.Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    orient (l.map (z ∘ swap a b)) = orient (l.map z)+1 := by
  have hp := List.perm_cons_erase ha
  have hb' := (List.mem_cons.mp (hp.mem_iff.mp hb)).resolve_left hne.symm
  let u := (l.erase a).erase b
  have h : l.Perm (a::b::u) := hp.trans ((List.perm_cons_erase hb').cons a)
  have hd := h.nodup hl
  have he : u.map (z ∘ swap a b) = u.map z := by
    apply List.map_congr_left
    intro x hx
    have h1 : x ≠ a := fun h' => (List.nodup_cons.mp hd).1 (List.mem_cons_of_mem b (h' ▸ hx))
    have h2 : x ≠ b := fun h' => (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1 (h' ▸ hx)
    rw [Function.comp_apply,swap_apply_of_ne_of_ne h1 h2]
  have hh := relabel_difference (hz.comp (swap a b).injective) hz h hl
  simp only [List.map_cons,Function.comp_apply,swap_apply_left,swap_apply_right,he] at hh
  rw [front_exchange (hz.ne hne),add_right_comm,CharTwo.add_self_eq_zero,zero_add] at hh
  rw [← hh,add_left_comm,CharTwo.add_self_eq_zero,add_zero]

variable [Fintype α]

theorem orientation_sign (hz : Function.Injective z) (hl : l.Nodup)
    (hall : ∀ a : α, a ∈ l) (π : Perm α) :
    orient (l.map (z ∘ π)) = orient (l.map z) + if sign π = 1 then 0 else 1 := by
  induction π using Perm.swap_induction_on with
  | one => simp
  | swap_mul π a b hab ih =>
    have hm (i : α) : i ∈ l.map π := List.mem_map.mpr ⟨_,hall _,π.apply_symm_apply i⟩
    have hs := relabel_swap hz (hl.map π.injective) (hm a) (hm b) hab
    rw [List.map_map,List.map_map] at hs
    rw [show z ∘ (swap a b*π) = (z ∘ swap a b) ∘ π from rfl,hs,ih,Perm.sign_mul,sign_swap hab]
    rcases Int.units_eq_one_or (sign π) with he|he
    · rw [he,mul_one,ite_eq_left rfl,ite_eq_right (by decide),add_zero]
    rw [he,neg_mul_neg,one_mul,ite_eq_right (by decide),ite_eq_left rfl,
      add_assoc,CharTwo.add_self_eq_zero]

theorem preferred_sign [IsUltrametricDist K] (hz : Function.Injective z) (hl : l.Nodup)
    (hall : ∀ a : α, a ∈ l) (π : Perm α)
    (h : ‖(orient (l.map z))^2 + orient (l.map z)‖ < 1) :
    (Preferred (l.map (z ∘ π)) ↔ Preferred (l.map z)) ↔ sign π = 1 := by
  rw [Preferred,Preferred,orientation_sign hz hl hall]
  by_cases he : sign π = 1
  · simp [he]
  rw [ite_eq_right he,preferred_split h]
  exact iff_of_false (fun hh => iff_not_self hh.symm) he

end CP20.Disc
