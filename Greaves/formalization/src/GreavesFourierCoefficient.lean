import GreavesFourierPeriod
import GreavesDivisorSubpower
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace GreavesFinite

open Finset
open scoped BigOperators

theorem rationalFourierPhase_eq_one_iff (x : ℚ) :
    rationalFourierPhase x = 1 ↔ ∃ z : ℤ, x = (z : ℚ) := by
  constructor
  · intro h
    by_contra hInt
    exact rationalFourierPhase_ne_one x hInt h
  · rintro ⟨z, rfl⟩
    exact Complex.exp_eq_one_iff.mpr ⟨z, by push_cast; rfl⟩

/-- Exact finite additive orthogonality for a divisibility condition. -/
theorem Fourier_divisibility_indicator (r n : ℕ) (hr : 0 < r) :
    (∑ j ∈ Finset.range r, rationalFourierPhase ((n : ℚ) / (r : ℚ)) ^ j) =
      if r ∣ n then (r : ℂ) else 0 := by
  let x : ℚ := (n : ℚ) / (r : ℚ)
  have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  have hRoot : rationalFourierPhase x ^ r = 1 :=
    rationalFourierPhase_root x r (n : ℤ) (by dsimp [x]; push_cast; field_simp)
  by_cases hd : r ∣ n
  · obtain ⟨k, rfl⟩ := hd
    have hxk : x = (k : ℚ) := by dsimp [x]; push_cast; field_simp
    have hOne : rationalFourierPhase x = 1 :=
      (rationalFourierPhase_eq_one_iff x).mpr ⟨k, by exact_mod_cast hxk⟩
    change (∑ j ∈ Finset.range r, rationalFourierPhase x ^ j) =
      if r ∣ r*k then (r : ℂ) else 0
    rw [hOne, ite_eq_left (Nat.dvd_mul_right r k)]
    simp [nsmul_eq_mul]
  · have hNo : rationalFourierPhase x ≠ 1 := by
      intro hh
      obtain ⟨k, hk⟩ := (rationalFourierPhase_eq_one_iff x).1 hh
      have hEq : (n : ℚ) = (r : ℚ) * (k : ℚ) := by
        have h := (div_eq_iff hrQ).1 hk
        simpa only [mul_comm] using h
      apply hd
      exact Int.natCast_dvd_natCast.1 ⟨k, by exact_mod_cast hEq⟩
    change (∑ j ∈ Finset.range r, rationalFourierPhase x ^ j) = _
    rw [geom_sum_eq hNo, hRoot, sub_self, zero_div, ite_eq_right hd]

/-- A lower bound on the distance of a nonzero centered frequency from
    the trivial character. -/
theorem centered_frequency_phase_distance (x : ℚ) (hx : |(x : ℝ)| ≤ 1/2) :
    4 * |(x : ℝ)| ≤ ‖rationalFourierPhase x - 1‖ := by
  have hArg : ((x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) =
      Complex.I * (↑(2 * Real.pi * (x : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [rationalFourierPhase, hArg, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hS : |Real.pi * (x : ℝ)| ≤ Real.pi/2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le]
  have h := Real.mul_abs_le_abs_sin hS
  have hE : 2 / Real.pi * |Real.pi * (x : ℝ)| = 2 * |(x : ℝ)| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    field_simp
  rw [hE] at h
  have hArgHalf : 2 * Real.pi * (x : ℝ) / 2 = Real.pi * (x : ℝ) := by ring
  rw [hArgHalf, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ)<2)]
  linarith

/-- Exact geometric progression cutoff used for the Fourier coefficients. -/
theorem centered_frequency_geom_bound (h : ℕ) (x : ℚ) (hX : x ≠ 0)
    (hCentered : |(x : ℝ)| ≤ 1/2) :
    ‖∑ j ∈ Finset.range h, rationalFourierPhase x^j‖ ≤ min (h : ℝ) (1 / |(x : ℝ)|) := by
  let w := rationalFourierPhase x
  have hwUnit := rationalFourierPhase_unit x
  have hxCast : (x : ℝ) ≠ 0 := by exact_mod_cast hX
  have hAbs : 0 < |(x : ℝ)| := abs_pos.mpr hxCast
  have hSep : 4 * |(x : ℝ)| ≤ ‖w-1‖ := centered_frequency_phase_distance x hCentered
  have hSepP : 0 < ‖w-1‖ := (by positivity : 0 < 4 * |(x : ℝ)|).trans_le hSep
  have hw : w ≠ 1 := by
    intro he
    rw [he, sub_self, norm_zero] at hSepP
    exact (lt_irrefl 0) hSepP
  apply le_min
  · calc
      _ ≤ ∑ j ∈ Finset.range h, ‖w^j‖ := norm_sum_le _ _
      _ = _ := by simp [norm_pow, w, hwUnit]
  · change ‖∑ j ∈ Finset.range h, w^j‖ ≤ _
    rw [geom_sum_eq hw, norm_div]
    have hTop : ‖w^h - 1‖ ≤ 2 := by
      calc
        _ ≤ ‖w^h‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = _ := by norm_num [norm_pow, w, hwUnit]
    calc
      _ ≤ 2 / ‖w-1‖ := div_le_div_of_nonneg_right hTop hSepP.le
      _ ≤ 2 / (4 * |(x : ℝ)|) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hSep
      _ ≤ 1 / |(x : ℝ)| := by
        have hh : 2 / (4 * |(x : ℝ)|) = (1/2) / |(x : ℝ)| := by ring
        rw [hh]
        exact div_le_div_of_nonneg_right (by norm_num) hAbs.le

/-- At a frequency in a dyadic numerator band, the cutoff uses the
    band's lower endpoint U, not the variable numerator. -/
theorem dyadic_frequency_geom_bound (h v U : ℕ) (a : ℤ)
    (hv : 0 < v) (hU : 0 < U) (ha : U ≤ a.natAbs) (hCentered : |(a : ℝ)/(v : ℝ)| ≤ 1/2) :
    ‖∑ j ∈ Finset.range h, rationalFourierPhase ((a : ℚ)/(v : ℚ))^j‖ ≤
      min (h : ℝ) ((v : ℝ)/(U : ℝ)) := by
  have ha0 : a ≠ 0 := by
    intro he
    rw [he, Int.natAbs_zero] at ha
    omega
  have hzr : (a : ℚ)/(v : ℚ) ≠ 0 :=
    div_ne_zero (by exact_mod_cast ha0) (by exact_mod_cast hv.ne')
  have hA : |(a : ℝ)| = (a.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hvr : 0 < (v : ℝ) := by exact_mod_cast hv
  have hUr : 0 < (U : ℝ) := by exact_mod_cast hU
  have har : (U : ℝ) ≤ |(a : ℝ)| := by rw [hA]; exact_mod_cast ha
  have hq := centered_frequency_geom_bound h _ hzr (by simpa using hCentered)
  refine hq.trans (min_le_min_left _ ?_)
  push_cast
  rw [abs_div, abs_of_pos hvr, one_div_div]
  exact div_le_div_of_nonneg_left hvr.le hUr har

#print axioms Fourier_divisibility_indicator
#print axioms centered_frequency_phase_distance
#print axioms centered_frequency_geom_bound
#print axioms dyadic_frequency_geom_bound

end GreavesFinite
