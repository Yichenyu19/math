import GreavesMertensFirst
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Full reciprocal-prime Mertens bound

Integration by parts of the already verified first Mertens bound gives a
uniform upper and lower comparison with log(log x). No PNT is assumed.
-/

open Set Finset Real MeasureTheory
open scoped BigOperators Nat.Prime Interval Topology

namespace GreavesMertens

noncomputable def reciprocalPrimeSum (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, 1/(p : ℝ)

private noncomputable def weightedCoeff (p : ℕ) : ℝ :=
  if p.Prime then log (p : ℝ)/(p : ℝ) else 0

private theorem coeff_sum (x : ℝ) :
    ∑ p ∈ Finset.Icc 0 ⌊x⌋₊, weightedCoeff p = logPrimeSum x := by
  rw [logPrimeSum,Nat.primesLE_eq_filter_Icc_zero,Finset.sum_filter]
  rfl

private theorem coeff_inverse_sum (x : ℝ) :
    ∑ p ∈ Finset.Icc 0 ⌊x⌋₊, (log (p : ℝ))⁻¹ * weightedCoeff p =
      reciprocalPrimeSum x := by
  rw [reciprocalPrimeSum,Nat.primesLE_eq_filter_Icc_zero,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h : p.Prime
  · have hn : log (p : ℝ) ≠ 0 := (log_pos (by exact_mod_cast h.one_lt)).ne'
    simp only [weightedCoeff,ite_eq_left h]
    rw [← mul_div_assoc,inv_mul_cancel₀ hn]
  · simp only [weightedCoeff,ite_eq_right h,mul_zero]

private noncomputable def logKernel (t : ℝ) : ℝ := t⁻¹ / log t ^ 2

private theorem logKernel_continuousOn (x : ℝ) : ContinuousOn logKernel (Set.Icc 2 x) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have hn : t ≠ 0 := by linarith [ht.1]
  have hlog : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
  have hs : log t ^ 2 ≠ 0 := pow_ne_zero 2 hlog
  unfold logKernel
  fun_prop

private theorem logKernel_nonneg (t : ℝ) (ht : 2 ≤ t) : 0 ≤ logKernel t := by
  have ht0 : 0 ≤ t := by linarith
  unfold logKernel
  positivity

/-- Abel summation specialized to log(p)/p and the inverse-log test. -/
theorem reciprocalPrimeSum_abel {x : ℝ} (hx : 2 ≤ x) :
    reciprocalPrimeSum x = logPrimeSum x / log x +
      ∫ t in (2 : ℝ)..x, logKernel t * logPrimeSum t := by
  let f (t : ℝ) := (log t)⁻¹
  have hf : ∀ t ∈ Set.Icc 2 x, DifferentiableAt ℝ f t := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    exact differentiableAt_inv_log (by linarith) ht1.ne' (by linarith)
  have hi : IntegrableOn (deriv f) (Set.Icc 2 x) := by
    change IntegrableOn (deriv (fun t => (log t)⁻¹)) (Set.Icc 2 x)
    rw [Real.deriv_inv_log]
    simp_rw [neg_div]
    exact (logKernel_continuousOn x).neg.integrableOn_Icc
  have h := sum_mul_eq_sub_integral_mul₁ weightedCoeff (f := f)
    (by simp [weightedCoeff]) (by simp [weightedCoeff]) x hf hi
  simp only [f] at h
  rw [coeff_inverse_sum, coeff_sum, ← intervalIntegral.integral_of_le hx] at h
  simp_rw [coeff_sum, Real.deriv_inv_log_apply, neg_div, neg_mul, intervalIntegral.integral_neg] at h
  simpa [logKernel, div_eq_mul_inv, mul_comm, sub_neg_eq_add] using h

private theorem integrable_kernel_mertens {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => logKernel t * logPrimeSum t) volume 2 x := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
  simp_rw [← coeff_sum]
  exact integrableOn_mul_sum_Icc weightedCoeff (by norm_num)
    (logKernel_continuousOn x).integrableOn_Icc

private theorem integrable_kernel_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => logKernel t * log t) volume 2 x :=
  ((logKernel_continuousOn x).mul (continuousOn_log.mono (by
    intro t ht; exact (show t ≠ 0 by linarith [ht.1])))).intervalIntegrable_of_Icc hx

private theorem integral_kernel_log {x : ℝ} (hx : 2 ≤ x) :
    (∫ t in (2 : ℝ)..x, logKernel t * log t) = log (log x) - log (log 2) := by
  rw [← integral_inv_div_log (show (1 : ℝ) < 2 by norm_num) (by linarith)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hx] at ht
  have hlog : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
  unfold logKernel
  field_simp [hlog]

/-- The full reciprocal estimate with an absolute uniform constant. The
chosen centering gives cancellation of the two terms C/log x. -/
theorem mertens_reciprocal_centered {x : ℝ} (hx : 2 ≤ x) :
    |reciprocalPrimeSum x - log (log x) - (1-log (log 2))| ≤
      mertensConstant / log 2 := by
  let C := mertensConstant
  have hx1 : 1 < x := by linarith
  have hlx : 0 < log x := log_pos hx1
  have hℓ : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hf := abs_le.mp (mertens_first hx)
  have hf₁ : 1 - C / log x ≤ logPrimeSum x / log x := by
    rw [← div_self hlx.ne', ← sub_div]
    exact div_le_div_of_nonneg_right (by dsimp [C]; linarith only [hf.1]) hlx.le
  have hf₂ : logPrimeSum x / log x ≤ 1 + C / log x := by
    rw [← div_self hlx.ne', ← add_div]
    exact div_le_div_of_nonneg_right (by dsimp [C]; linarith only [hf.2]) hlx.le
  have hg : IntervalIntegrable logKernel volume 2 x := (logKernel_continuousOn x).intervalIntegrable_of_Icc hx
  have hj := integrable_kernel_mertens hx
  have hgl := integrable_kernel_log hx
  have hlow : ∫ t in (2 : ℝ)..x, logKernel t * log t - C*logKernel t ≤
      ∫ t in (2 : ℝ)..x, logKernel t * logPrimeSum t := by
    apply intervalIntegral.integral_mono_on hx (hgl.sub (hg.const_mul C)) hj
    intro t ht
    have hf := (abs_le.mp (mertens_first ht.1)).1
    have hm := mul_le_mul_of_nonneg_left (show log t - C ≤ logPrimeSum t by dsimp [C]; linarith only [hf])
      (logKernel_nonneg t ht.1)
    linarith only [hm, mul_sub (logKernel t) (log t) C, mul_comm C (logKernel t)]
  have hhi : (∫ t in (2 : ℝ)..x, logKernel t * logPrimeSum t) ≤
      ∫ t in (2 : ℝ)..x, logKernel t * log t + C*logKernel t := by
    apply intervalIntegral.integral_mono_on hx hj (hgl.add (hg.const_mul C))
    intro t ht
    have hf := (abs_le.mp (mertens_first ht.1)).2
    have hm := mul_le_mul_of_nonneg_left (show logPrimeSum t ≤ log t + C by dsimp [C]; linarith only [hf])
      (logKernel_nonneg t ht.1)
    linarith only [hm, mul_add (logKernel t) (log t) C, mul_comm C (logKernel t)]
  rw [intervalIntegral.integral_sub hgl (hg.const_mul C), intervalIntegral.integral_const_mul,
    integral_kernel_log hx] at hlow
  rw [intervalIntegral.integral_add hgl (hg.const_mul C), intervalIntegral.integral_const_mul,
    integral_kernel_log hx] at hhi
  have hK : (∫ t in (2 : ℝ)..x, logKernel t) = 1/log 2 - 1/log x := by
    exact (integral_inv_div_log_sq (by norm_num) hx1).trans (by simp only [one_div])
  rw [hK,mul_sub] at hlow hhi
  simp only [mul_one_div] at hlow hhi
  rw [abs_le, reciprocalPrimeSum_abel hx]
  constructor <;> linarith only [hf₁,hf₂,hlow,hhi]

noncomputable def reciprocalConstant : ℝ := |1-log (log 2)| + mertensConstant/log 2

theorem mertens_reciprocal {x : ℝ} (hx : 2 ≤ x) :
    |reciprocalPrimeSum x - log (log x)| ≤ reciprocalConstant := by
  calc
    _ = |(reciprocalPrimeSum x - log (log x) - (1-log (log 2))) + (1-log (log 2))| := by ring_nf
    _ ≤ |reciprocalPrimeSum x - log (log x) - (1-log (log 2))| + |1-log (log 2)| := abs_add_le ..
    _ ≤ _ := by
      unfold reciprocalConstant
      linarith only [mertens_reciprocal_centered hx]

#print axioms reciprocalPrimeSum_abel
#print axioms mertens_reciprocal_centered
#print axioms mertens_reciprocal

end GreavesMertens


#print axioms GreavesMertens.coeff_sum

#print axioms GreavesMertens.coeff_inverse_sum

#print axioms GreavesMertens.logKernel_continuousOn

#print axioms GreavesMertens.logKernel_nonneg

#print axioms GreavesMertens.integrable_kernel_mertens

#print axioms GreavesMertens.integrable_kernel_log

#print axioms GreavesMertens.integral_kernel_log
