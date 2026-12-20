import CP20.ClusterBounds

/-!
# A one-parameter family detecting the jump with a coefficient of exact norm one
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NontriviallyNormedField K] {F : K[X]} {a : K} {A : PowerSeries K}
variable {H : Finset ι} {y c : ι → K} {m i r u s : ℕ}

theorem line_unit (hi : First y c H i) (hp : 0 < m) (he : 2 ∣ m) (hr : i < r)
    (hm : ‖M y c H i‖ = 1) (ht : ‖Tcoeff A m (jump m i) i‖ = 1) :
    ‖(traceLine A m (jump m i) y c H r).coeff (weight m (jump m i) i)‖ = 1 := by
  rw [traceLine,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem i (mem_range.mpr hr)]
  · rw [Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl,norm_mul,ht,hm,mul_one]
  intro k _ hk
  rw [Polynomial.coeff_C_mul_X_pow]
  rcases lt_or_gt_of_ne hk with h|h
  · rw [hi.lower _ h,zero_mul,ite_self]
  apply ite_eq_right
  have h1 := weight_jump hp hi.pos
  have h2 := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < 2*m)
  have h3 := weight_odd he hp (jump_pos hp hi.pos) h1
  unfold weight at *
  omega

variable [CharP K 2] [IsAlgClosed K] {Y : ι → PowerSeries K}

theorem first_unit_line (ha : ‖a‖ = 1) (hp : 0 < m) (he : 2 ∣ m)
    (hi : First (J Y 0) (J Y 1) H i) (hm : ‖M (J Y 0) (J Y 1) H i‖ = 1)
    (his : i < s) (hu : 2^u ∣ m) (hs : 10^5*s^2 < 2^u) :
    ∃ F p : K[X], Allowed F a m ∧ Cap (F:PowerSeries K) 1 ∧
      ‖p.coeff (weight m (jump m i) i)‖ = 1 ∧ (∀ n, 2 ∣ n → p.coeff n = 0) ∧
      ∀ x : K, jumpTrace (F.scaleRoots x) Y H (jump m i) = p.eval x := by
  let j := jump m i
  let r := 2^j+m
  obtain ⟨F,hF,hB,hT⟩ := jump_unit ha hp he hi.pos his hu hs
  have hj := jump_pos hp hi.pos
  have hr : 2^j+(m-1) < 2*m*r := by
    have ht := Nat.le_mul_of_pos_left r (show 0 < 2*m by omega)
    unfold r at *
    omega
  have hi' : i < r := by
    have h1 := weight_jump hp hi.pos
    by_contra! h
    have h2 := Nat.mul_le_mul_left (2*m) h
    unfold j at hr
    omega
  refine ⟨F,traceLine (rev m F) m j (J Y 0) (J Y 1) H r,hF,hB,
    line_unit hi hp he hi' hm hT,fun _ h => line_odd he hp hj h,?_⟩
  intro x
  rw [jump_as_sheet,sheet_trace (hF.scale x).degree hp he hj hr,rev_scale hF.degree,
    line_eval (rev_ne hF.degree hp)]

end CP20.Tate
