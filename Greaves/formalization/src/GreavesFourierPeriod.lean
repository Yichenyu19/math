import GreavesFourierMomentExpansion

namespace GreavesFinite

open Finset
open scoped BigOperators

/-- b repeated integer locations contribute b times the short geometric
    progression when averaging phase powers with sample floor(y/b). -/
private theorem repeated_geom_sum (w : ℂ) (b q : ℕ) (hb : 0 < b) :
    (∑ j ∈ Finset.range (b*q), w^(j/b)) = (b : ℂ) * ∑ i ∈ Finset.range q, w^i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
    congr 1
    have hVal : ∀ j ∈ Finset.range b, w^((b*q+j)/b) = w^q := by
      intro j hj
      have hJ := Finset.mem_range.mp hj
      rw [Nat.add_comm (b*q) j, Nat.add_mul_div_left j q hb, Nat.div_eq_of_lt hJ, zero_add]
    rw [Finset.sum_congr rfl hVal]
    simp [nsmul_eq_mul]

/-- Every translated whole period has the same (zero) sum. -/
private theorem full_period_cancellation {α : Type*} [AddCommGroup α]
    (f : ℕ → α) (P : ℕ) (hPer : ∀ j, f (j+P) = f j)
    (hZero : (∑ j ∈ Finset.range P, f j) = 0) (s : ℕ) :
    (∑ j ∈ Finset.range P, f (s+j)) = 0 := by
  induction s with
  | zero => simpa using hZero
  | succ s ih =>
    have h₁ := Finset.sum_range_succ (fun j => f (s+j)) P
    have h₂ := Finset.sum_range_succ' (fun j => f (s+j)) P
    have h := h₂.symm.trans h₁
    rw [hPer s, ih, zero_add] at h
    have hh : (∑ j ∈ Finset.range P, f (s+1+j)) + f s = 0 + f s := by
      have hEq : (∑ j ∈ Finset.range P, f (s + (j+1))) =
          ∑ j ∈ Finset.range P, f (s+1+j) :=
        Finset.sum_congr rfl (fun j _ => congrArg f (by omega))
      rw [hEq, Nat.add_zero] at h
      simpa only [zero_add, Nat.add_zero] using h
    exact add_right_cancel hh

/-- The contribution of every complete period vanishes. For unit complex
    powers the remaining incomplete period costs less than one period. -/
theorem sampled_root_of_unity_window_bound (w : ℂ) (b q s h : ℕ)
    (hb : 0 < b) (hq : 0 < q) (hwUnit : ‖w‖ = 1) (hwRoot : w^q = 1) (hw : w ≠ 1) :
    ‖∑ j ∈ Finset.range h, w^((s+j)/b)‖ ≤ (b*q : ℕ) := by
  let f := fun j : ℕ => w^(j/b)
  let P := b*q
  have hP : 0 < P := Nat.mul_pos hb hq
  have hPer : ∀ j, f (j+P) = f j := by
    intro j
    dsimp [f, P]
    rw [Nat.add_mul_div_left j q hb, pow_add, hwRoot, mul_one]
  have hGeom : ∑ i ∈ Finset.range q, w^i = 0 := by rw [geom_sum_eq hw, hwRoot, sub_self, zero_div]
  have hZero : (∑ j ∈ Finset.range P, f j) = 0 := by
    change (∑ j ∈ Finset.range (b*q), w^(j/b)) = _
    rw [repeated_geom_sum w b q hb, hGeom, mul_zero]
  have hBlock := full_period_cancellation f P hPer hZero
  have hMulti : ∀ a, (∑ j ∈ Finset.range (a*P), f (s+j)) = 0 := by
    intro a
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
      simpa only [Nat.add_assoc] using hBlock (s+a*P)
  have hH : h/P*P + h%P = h := by rw [Nat.mul_comm]; exact Nat.div_add_mod h P
  change ‖∑ j ∈ Finset.range h, f (s+j)‖ ≤ (P : ℝ)
  rw [← hH, Finset.sum_range_add, hMulti, zero_add]
  calc
    _ ≤ ∑ j ∈ Finset.range (h%P), ‖f (s + (h/P*P+j))‖ := norm_sum_le _ _
    _ = (↑(h % P : ℕ) : ℝ) := by
      simp only [f, norm_pow, hwUnit, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
    _ ≤ _ := by exact_mod_cast (Nat.mod_lt h hP).le

/-- Standard complex character e(x), evaluated on a rational frequency. -/
noncomputable def rationalFourierPhase (x : ℚ) : ℂ := Complex.exp
  ((x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))

theorem rationalFourierPhase_unit (x : ℚ) : ‖rationalFourierPhase x‖ = 1 := by
  rw [rationalFourierPhase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

theorem rationalFourierPhase_root (x : ℚ) (q : ℕ) (z : ℤ)
    (h : (q : ℚ)*x = (z : ℚ)) : rationalFourierPhase x ^ q = 1 := by
  have hC : (q : ℂ)*x = (z : ℂ) := by exact_mod_cast h
  have hZ : Complex.exp ((z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨z, rfl⟩
  rw [rationalFourierPhase, ← Complex.exp_nat_mul, ← mul_assoc, hC, hZ]

theorem rationalFourierPhase_ne_one (x : ℚ) (hInt : ¬ ∃ z : ℤ, x = (z : ℚ)) :
    rationalFourierPhase x ≠ 1 := by
  intro h
  obtain ⟨z, hZ⟩ := Complex.exp_eq_one_iff.mp h
  have hP : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hCast : (x : ℂ) = (z : ℂ) := mul_right_cancel₀ hP hZ
  exact hInt ⟨z, by exact_mod_cast hCast⟩

/-- Off-diagonal phase average over an arbitrary consecutive shift window. -/
theorem rational_off_diagonal_phase_window_bound (x : ℚ) (q b s h : ℕ)
    (hb : 0 < b) (hq : 0 < q)
    (hDen : ∃ z : ℤ, (q : ℚ)*x = (z : ℚ)) (hInt : ¬ ∃ z : ℤ, x = (z : ℚ)) :
    ‖∑ j ∈ Finset.range h, rationalFourierPhase x ^ ((s+j)/b)‖ ≤ (b*q : ℕ) := by
  obtain ⟨z, hZ⟩ := hDen
  exact sampled_root_of_unity_window_bound (rationalFourierPhase x) b q s h hb hq
    (rationalFourierPhase_unit x) (rationalFourierPhase_root x q z hZ)
    (rationalFourierPhase_ne_one x hInt)

#print axioms sampled_root_of_unity_window_bound
#print axioms rational_off_diagonal_phase_window_bound

end GreavesFinite

#print axioms GreavesFinite.repeated_geom_sum

#print axioms GreavesFinite.full_period_cancellation
