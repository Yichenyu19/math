import CP20.SheetMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exact break radii of the separated wild sign test
-/
noncomputable section
open scoped symmDiff
namespace CP20.Wild
variable {i j m k q r : ℕ} {w δ : ℝ}

theorem power_witness (n : ℕ) : ∃ k : ℕ, n < 2^k := ⟨n,Nat.lt_two_pow_self⟩

def jump (m i : ℕ) := Nat.find (power_witness ((2*i-1)*m))
def expQ (j : ℕ) := 2^(j+1)-1
def fraction (q : ℕ) : ℝ := ((q:ℝ)-1)/(2*q-1)
def radius (w : ℝ) (m i : ℕ) : ℝ := w ^ fraction (expQ (jump m i))

theorem jump_gt (m i : ℕ) : (2*i-1)*m < 2^(jump m i) :=
  Nat.find_spec (power_witness _)

theorem jump_min (h : j < jump m i) : 2^j ≤ (2*i-1)*m :=
  le_of_not_gt (Nat.find_min (power_witness _) h)

theorem jump_mono (m : ℕ) (h : i ≤ j) : jump m i ≤ jump m j :=
  Nat.find_min' (power_witness _) ((Nat.mul_le_mul_right m (by omega : 2*i-1 ≤ 2*j-1)).trans_lt
    (jump_gt m j))

theorem jump_pos (hm : 0 < m) (hi : 0 < i) : 0 < jump m i := by
  have h : 0 < (2*i-1)*m := Nat.mul_pos (by omega) hm
  have hg := jump_gt m i
  by_contra! h0
  rw [Nat.eq_zero_of_le_zero h0,pow_zero] at hg
  omega

theorem expQ_strict : StrictMono expQ := by
  intro i j h
  have hp : 0 < 2^(i+1) := Nat.two_pow_pos _
  have he := Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.succ_lt_succ h)
  unfold expQ
  omega

theorem expQ_jump (hm : 0 < m) (hi : 0 < i) : 3 ≤ expQ (jump m i) :=
  expQ_strict.monotone (show 1 ≤ jump m i from jump_pos hm hi)

theorem fraction_bounds (hq : 3 ≤ q) : 1/4 < fraction q ∧ fraction q < 1/2 := by
  have h : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < 2*(q:ℝ)-1 := by linarith
  rw [fraction,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith

theorem fraction_mono (hq : 1 ≤ q) (h : q ≤ r) : fraction q ≤ fraction r := by
  have h0 : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hr : (q:ℝ) ≤ r := by exact_mod_cast h
  rw [fraction,fraction,div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem radius_bounds (hw : 0 < w) (hw' : w < 1) (hm : 0 < m) (hi : 0 < i) :
    w ^ (1/2:ℝ) < radius w m i ∧ radius w m i < w ^ (1/4:ℝ) := by
  obtain ⟨h1,h2⟩ := fraction_bounds (expQ_jump hm hi)
  exact ⟨Real.rpow_lt_rpow_of_exponent_gt hw hw' h2,
    Real.rpow_lt_rpow_of_exponent_gt hw hw' h1⟩

theorem radius_anti (hw : 0 < w) (hw' : w < 1) (hm : 0 < m) (hi : 0 < i)
    (h : i ≤ j) : radius w m j ≤ radius w m i := by
  apply Real.rpow_le_rpow_of_exponent_ge hw hw'.le
  exact fraction_mono (le_trans (by decide) (expQ_jump hm hi))
    (expQ_strict.monotone (jump_mono m h))

theorem fraction_power (hw : 0 < w) (hq : 1 ≤ q) :
    (w ^ fraction q)^(2*q-1) = w^(q-1) := by
  have h0 : (1:ℝ) ≤ q := by exact_mod_cast hq
  rw [← Real.rpow_mul_natCast hw.le,← Real.rpow_natCast w (q-1),fraction,
    Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,
    div_mul_cancel₀ _ (by linarith),Nat.cast_sub hq,Nat.cast_one]

theorem power_break (hw : 0 < w) (hd : 0 < δ) (hq : 1 ≤ q) :
    (w/δ^2)^q < w/δ ↔ w ^ fraction q < δ := by
  rw [← pow_lt_pow_iff_left₀ (Real.rpow_pos_of_pos hw (fraction q)).le hd.le
    (show 2*q-1 ≠ 0 by omega),fraction_power hw hq,div_pow,← pow_mul,
    div_lt_div_iff₀ (pow_pos hd _) hd,
    show w^q = w*w^(q-1) by rw [← pow_succ',Nat.sub_add_cancel hq],
    show δ^(2*q) = δ^(2*q-1)*δ by rw [← pow_succ,Nat.sub_add_cancel (by omega)],
    mul_assoc,mul_lt_mul_iff_right₀ hw,mul_lt_mul_iff_left₀ hd]

theorem radius_break (hw : 0 < w) (hd : 0 < δ) (hm : 0 < m) (hi : 0 < i) :
    (w/δ^2)^(expQ (jump m i)) < w/δ ↔ radius w m i < δ :=
  power_break hw hd (le_trans (by decide) (expQ_jump hm hi))

theorem radius_xor {K ι : Type} [Field K] [CharP K 2] [DecidableEq ι]
    {y c : ι → K} {H J : Finset ι} (hw : 0 < w) (hw' : w < 1) (hm : 0 < m)
    (hi : First y c H i) (hj : First y c J j) (hk : First y c (H ∆ J) k) :
    radius w m k ≤ max (radius w m i) (radius w m j) := by
  have h := hi.xor_min hj hk
  rcases le_total i j with h'|h'
  · rw [min_eq_left h'] at h
    exact (radius_anti hw hw' hm hi.pos h).trans (le_max_left _ _)
  rw [min_eq_right h'] at h
  exact (radius_anti hw hw' hm hj.pos h).trans (le_max_right _ _)

end CP20.Wild
