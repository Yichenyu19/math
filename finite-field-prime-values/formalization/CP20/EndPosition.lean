import CP20.SeparatedBox

/-!
# A true separated pair in the original position and scale coordinates
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NontriviallyNormedField K] {u u' w Δ : K}
variable {Y : ι → PowerSeries K} {H : Finset ι} {m : ℕ}

def EndPosition (Y : ι → PowerSeries K) (H : Finset ι) (m : ℕ) (w Δ : K) : Prop :=
  Vseries Y H = 0 ∧ (H = ∅ ∨ ∃ i, First (J Y 0) (J Y 1) H i ∧ radius ‖w‖ m i < ‖Δ‖)

theorem end_position_iff (hm : 0 < m) (hw : 0 < ‖w‖) (hd : 0 < ‖Δ‖) :
    SepPermitted Y H m (w/Δ) (w/Δ^2) ↔ EndPosition Y H m w Δ := by
  rw [SepPermitted,EndPosition,norm_div,norm_div,norm_pow]
  refine and_congr_right (fun _ => or_congr_right ?_)
  refine exists_congr (fun i => and_congr_right (fun hi => ?_))
  exact radius_break hw hd hm hi.pos

theorem separated_scales (hw : 0 < ‖w‖) (hd : ‖Δ‖ ≤ 1) (hs : ‖w‖ < ‖Δ‖^2) :
    0 < ‖Δ‖ ∧ 0 < ‖w/Δ‖ ∧ ‖w/Δ‖ < 1 ∧ ‖w/Δ^2‖ < 1 := by
  have hh : ‖w‖ < ‖Δ‖ := hs.trans_le (by rw [sq];exact mul_le_of_le_one_right (norm_nonneg _) hd)
  have hp := hw.trans hh
  rw [norm_div,norm_div,norm_pow]
  exact ⟨hp,div_pos hw hp,(div_lt_one hp).mpr hh,(div_lt_one (pow_pos hp _)).mpr hs⟩

theorem end_coordinate [CharP K 2] (hw : w ≠ 0) (hd : u'-u ≠ 0) (x : K) :
    let t := u+(w/(u'-u))*x
    (t-u)*(t-u')/w = x+w/(u'-u)^2*x^2 := by
  dsimp only
  rw [add_sub_cancel_left,show u+w/(u'-u)*x-u' = w/(u'-u)*x+(u'-u) by
    rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add u'];ac_rfl]
  field_simp
  ring

variable [IsUltrametricDist K] [CompleteSpace K] [CharP K 2]

theorem end_chart (hw : 0 < ‖w‖) (hd : 0 < ‖u'-u‖) (ht : ‖w/(u'-u)^2‖ < 1)
    (t z : K) :
    let g := w/(u'-u)
    let τ := w/(u'-u)^2
    (‖(t-u)/g‖ ≤ 1 ∧ (t-u)*(t-u')/w = z) ↔
      ‖z‖ ≤ 1 ∧ t = u+g*chartInverse τ z := by
  intro g τ
  have hg : g ≠ 0 := div_ne_zero (norm_pos_iff.mp hw) (norm_pos_iff.mp hd)
  let x := (t-u)/g
  have hx : u+g*x = t := by rw [show x = (t-u)/g from rfl,mul_div_cancel₀ _ hg,add_sub_cancel]
  have he : (t-u)*(t-u')/w = x+τ*x^2 := by
    have hh := end_coordinate (norm_pos_iff.mp hw) (norm_pos_iff.mp hd) x
    dsimp only at hh
    rw [hx] at hh
    exact hh
  rw [he]
  constructor
  · rintro ⟨hu,rfl⟩
    have h : ‖x+τ*x^2‖ ≤ 1 := (norm_add_le_max _ _).trans
      (max_le hu (unit_product ht.le (disc_square hu)))
    have hv : x = chartInverse τ (x+τ*x^2) := ((inverse_chart ht h).2 x).mp ⟨hu,rfl⟩
    exact ⟨h,by rw [← hv,hx]⟩
  rintro ⟨hz,hz'⟩
  have h : x = chartInverse τ z := by
    apply mul_left_cancel₀ hg
    exact add_left_cancel (hx.trans hz')
  exact ((inverse_chart ht hz).2 x).mpr h

end CP20.Tate
