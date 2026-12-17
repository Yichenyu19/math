import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open Filter Set Real MeasureTheory intervalIntegral
open scoped Topology

namespace GreavesSupport

/-- Positive mass of a signed exponential density on [t,L] is
controlled by earlier mass on [r,s] with an exponential improvement. -/
theorem exp_tail_window_bound
    (a k r s t L : ℝ) (ha : 0 ≤ a) (hrs : r < s) (hst : s < t) (htL : t ≤ L) :
    (∫ u in t..L, |k| *exp (-a*u)) ≤
      (L-t)/(s-r) * exp (-a*(t-s)) * (∫ u in r..s, |k| *exp (-a*u)) := by
  have hc : Continuous (fun u => |k| *exp (-a*u)) := by fun_prop
  have hlow : (s-r)*(|k| *exp (-a*s)) ≤ ∫ u in r..s, |k| *exp (-a*u) := by
    have hcst : (∫ _ in r..s, |k| * exp (-a*s)) = (s-r)*(|k| * exp (-a*s)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hcst]
    apply intervalIntegral.integral_mono_on hrs.le
      (continuous_const.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
    intro u hu
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [ha, hu.2])) (abs_nonneg _)
  have hupp : (∫ u in t..L, |k| *exp (-a*u)) ≤ (L-t)*(|k| *exp (-a*t)) := by
    have hcst : (∫ _ in t..L, |k| * exp (-a*t)) = (L-t)*(|k| * exp (-a*t)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hcst]
    apply intervalIntegral.integral_mono_on htL
      (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    intro u hu
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith only [ha, hu.1])) (abs_nonneg _)
  have hex : exp (-a*(t-s))*exp (-a*s) = exp (-a*t) := by
    rw [← exp_add]
    congr 1
    ring
  have hc0 : 0 ≤ (L-t)/(s-r) * exp (-a*(t-s)) := by positivity
  calc
    _ ≤ (L-t)*(|k| *exp (-a*t)) := hupp
    _ = (L-t)/(s-r)*exp (-a*(t-s))*((s-r)*(|k| *exp (-a*s))) := by
      rw [← hex]
      field_simp [ne_of_gt (sub_pos.mpr hrs)]
      <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlow hc0

/-- An arbitrarily large damping parameter and a locally bounded earlier
window force the whole negative tail to vanish in total variation. -/
theorem exp_tail_window_vanish
    {ι : Type*} {l : Filter ι} (a k : ι → ℝ) (r s t L B : ℝ)
    (ha : Tendsto a l atTop) (hn : ∀ n, 0 ≤ a n)
    (hrs : r < s) (hst : s < t) (htL : t ≤ L)
    (hB : ∀ n, (∫ u in r..s, |k n| *exp (-(a n)*u)) ≤ B) :
    Tendsto (fun n => ∫ u in t..L, |k n| *exp (-(a n)*u)) l (𝓝 0) := by
  have hscale := Tendsto.atTop_mul_const (sub_pos.mpr hst) ha
  have hex : Tendsto (fun n => exp (-(a n)*(t-s))) l (𝓝 0) := by
    convert Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale using 1
    funext n
    simp only [Function.comp_apply, neg_mul]
  have hlim : Tendsto (fun n => (L-t)/(s-r) * exp (-(a n)*(t-s)) * B) l (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hex.const_mul ((L-t)/(s-r))).mul_const B
  apply squeeze_zero _ _ hlim
  · intro n
    exact intervalIntegral.integral_nonneg htL (fun u _ =>
      mul_nonneg (abs_nonneg _) (exp_nonneg _))
  · intro n
    exact (exp_tail_window_bound (a n) (k n) r s t L (hn n) hrs hst htL).trans
      (mul_le_mul_of_nonneg_left (hB n) (by positivity))

/-- If the same scalar multiplies the length in every tail window
before taking limits, then its limit can be read from any unit window.
This is the interval-mass content of the positive tail passage. -/
theorem constant_windows_limit {ι : Type*} {l : Filter ι} [NeBot l]
    (b : ℝ) (k : ι → ℝ) (mass : ℝ → ℝ → ℝ)
    (h : ∀ r s, b < r → r < s →
      Tendsto (fun n => k n*(s-r)) l (𝓝 (mass r s))) :
    ∃ c, Tendsto k l (𝓝 c) ∧
      ∀ r s, b < r → r < s → mass r s = c*(s-r) := by
  let c := mass (b+1) (b+2)
  have hk : Tendsto k l (𝓝 c) := by
    have hwin := h (b+1) (b+2) (by linarith) (by linarith)
    have hlen : b+2-(b+1)=1 := by ring
    simpa only [hlen, mul_one] using hwin
  refine ⟨c, hk, ?_⟩
  intro r s hr hs
  exact tendsto_nhds_unique (h r s hr hs) (hk.mul_const (s-r))

#print axioms exp_tail_window_bound
#print axioms exp_tail_window_vanish
#print axioms constant_windows_limit


/-- Interval-mass form of the common E/O tail. Here the first two limit
hypotheses are what local total-variation convergence supplies after
convolving back the two compactly supported remainders. -/
theorem common_even_odd_windows
    {ι : Type*} {l : Filter ι} [NeBot l] (b : ℝ)
    (a kPlus kMinus : ι → ℝ) (even odd : ℝ → ℝ → ℝ)
    (ha : Tendsto a l atTop) (hn : ∀ n, 0 ≤ a n)
    (hplus : ∀ r s, b < r → r < s →
      Tendsto (fun n => kPlus n*(s-r)) l (𝓝 (even r s + odd r s)))
    (hminus : ∀ r s, b < r → r < s →
      Tendsto (fun n => ∫ u in r..s, kMinus n*exp (-(a n)*u)) l
        (𝓝 (even r s - odd r s)))
    (hlocal : ∀ r s, b < r → r < s →
      ∃ B, ∀ n, (∫ u in r..s, |kMinus n| *exp (-(a n)*u)) ≤ B) :
    ∃ c, ∀ r s, b < r → r < s →
        even r s = c*(s-r) ∧ odd r s = c*(s-r) := by
  obtain ⟨c, -, hc⟩ := constant_windows_limit b kPlus
    (fun r s => even r s + odd r s) hplus
  refine ⟨c/2, ?_⟩
  intro r s hr hs
  let r₀ := (b+r)/2
  let s₀ := (b+3*r)/4
  have hr₀ : b < r₀ := by dsimp [r₀]; linarith
  have hrs₀ : r₀ < s₀ := by dsimp [r₀,s₀]; linarith
  have hs₀ : s₀ < r := by dsimp [s₀]; linarith
  obtain ⟨B,hB⟩ := hlocal r₀ s₀ hr₀ hrs₀
  have habs := exp_tail_window_vanish a kMinus r₀ s₀ r s B ha hn hrs₀ hs₀ hs.le hB
  have hmZero :
      Tendsto (fun n => ∫ u in r..s, kMinus n*exp (-(a n)*u)) l (𝓝 0) := by
    apply squeeze_zero_norm _ habs
    intro n
    have hi := intervalIntegral.abs_integral_le_integral_abs
      (f := fun u => kMinus n*exp (-(a n)*u)) (μ := volume) hs.le
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)] using hi
  have hp := hc r s hr hs
  have hm := tendsto_nhds_unique (hminus r s hr hs) hmZero
  constructor <;> linarith

#print axioms common_even_odd_windows

end GreavesSupport
