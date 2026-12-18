import CP20.DiscCross

/-!
# Section 6: exterior product of preferred orientations

Two discs of radius r<1 and distance one in the common coordinate.
Scaling is arbitrary. The translation on the second disc may be very
large in its original coordinate. Only the bound on theta controls it.
-/
noncomputable section
open IsUltrametricDist
namespace CP20.Disc
open CP20.Roots
variable {K : Type} [NormedField K] [CharP K 2] {l m : List K}
variable {r δ b z w : K} {e : ℕ}

theorem orientation_shifted (l : List K) (hr : r ≠ 0) (δ : K) :
    orient (shifted r δ l) = orient l + (δ/r)*theta l := by
  have he : shifted r δ l = (l.map (fun y => y+δ/r)).map (fun y => r*y) := by
    rw [shifted,List.map_map]
    apply List.map_congr_left
    intro x _
    rw [Function.comp_apply,mul_add,mul_div_cancel₀ _ hr]
  rw [he,orientation_scale _ hr,orientation_translate]

omit [CharP K 2] in
theorem small_translation (hr : 0 < ‖r‖) (hr' : ‖r‖ < 1) (hδ : ‖δ‖ = 1)
    (he : 2 ≤ e) (h : ‖theta m‖ ≤ ‖r‖^e) : ‖(δ/r)*theta m‖ < 1 := by
  have hp : ‖r‖^e < ‖r‖ := by
    obtain _ | e := e
    · omega
    rw [pow_succ]
    exact mul_lt_of_lt_one_left hr (pow_lt_one₀ hr.le hr' (by omega))
  rw [norm_mul,norm_div,hδ,div_mul_eq_mul_div,one_mul,div_lt_iff₀ hr,one_mul]
  exact h.trans_lt hp

variable [IsUltrametricDist K]

theorem small_add_iff (hb : ‖b‖ < 1) : ‖z+b‖ < 1 ↔ ‖z‖ < 1 := by
  constructor
  · intro h
    have hh := norm_add_le_max (z+b) b
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero] at hh
    exact hh.trans_lt (max_lt h hb)
  intro h
  exact (norm_add_le_max _ _).trans_lt (max_lt h hb)

theorem small_add_parity (hz : ‖z^2+z‖ < 1) (hw : ‖w^2+w‖ < 1) :
    ‖z+w‖ < 1 ↔ (‖z‖ < 1 ↔ ‖w‖ < 1) := by
  by_cases h : ‖w‖ < 1
  · simp [small_add_iff h,h]
  have ht := (preferred_split hw).mpr h
  rw [show z+w = z+1+(w+1) by rw [add_add_add_comm,CharTwo.add_self_eq_zero,add_zero],
    small_add_iff ht,preferred_split hz]
  simp [h]

theorem paired_orientation (hl : ∀ x ∈ l, ‖x‖ ≤ 1) (hm : ∀ y ∈ m, ‖y‖ ≤ 1)
    (hd : ‖(orient l)^2+orient l‖ < 1) (hd' : ‖(orient m)^2+orient m‖ < 1)
    (hr : 0 < ‖r‖) (hr' : ‖r‖ < 1) (hδ : ‖δ‖ = 1)
    (he : 2 ≤ e) (ht : ‖theta m‖ ≤ ‖r‖^e) (heven : 2 ∣ l.length) :
    (Preferred (shrink r l ++ shifted r δ m) ↔ (Preferred l ↔ Preferred m)) ∧
      orient (shifted r δ m ++ shrink r l) = orient (shrink r l ++ shifted r δ m) := by
  have hs := shrink_small hl hr'
  have hu := shifted_unit hm hr' hδ
  have hn := norm_pos_iff.mp hr
  refine ⟨?_,separated_swap hs hu (by simpa only [shrink,List.length_map] using heven)⟩
  rw [Preferred,orient,pairs_append,small_add_iff (separated_cross hs hu)]
  change ‖orient (shrink r l)+orient (shifted r δ m)‖ < 1 ↔ _
  rw [shrink,orientation_scale _ hn,orientation_shifted _ hn,← add_assoc,
    small_add_iff (small_translation hr hr' hδ he ht)]
  exact small_add_parity hd hd'

end CP20.Disc
