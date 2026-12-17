import GreavesMertensReciprocal
import GreavesPrimeBands

/-!
# Explicit uniform prime-band convergence

Taking differences in Abel summation, rather than subtracting two
O(1) reciprocal estimates, makes the error O(1/log x) uniformly in y≥x.
-/

open Set Finset Real MeasureTheory Filter
open scoped BigOperators Nat.Prime Interval Topology

namespace GreavesMertens

private noncomputable def kernel (t : ℝ) : ℝ := t⁻¹/log t^2

private theorem kernel_cont (x y : ℝ) (hx : 2 ≤ x) : ContinuousOn kernel (Set.Icc x y) := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have hn : t ≠ 0 := by linarith [ht.1]
  have hl : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
  have hs : log t^2 ≠ 0 := pow_ne_zero 2 hl
  unfold kernel
  fun_prop

private theorem kernel_pos {t : ℝ} (ht : 2 ≤ t) : 0 ≤ kernel t := by
  have ht₀ : 0 ≤ t := by linarith
  unfold kernel
  positivity

private theorem kernel_mul_sum_integrable {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t => kernel t * logPrimeSum t) volume 2 x := by
  let c (p : ℕ) := if p.Prime then log (p : ℝ)/(p : ℝ) else 0
  have he (t : ℝ) : logPrimeSum t = ∑ p ∈ Finset.Icc 0 ⌊t⌋₊, c p := by
    rw [logPrimeSum,Nat.primesLE_eq_filter_Icc_zero,Finset.sum_filter]
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
  simp_rw [he]
  exact integrableOn_mul_sum_Icc c (by norm_num) (kernel_cont 2 x le_rfl).integrableOn_Icc

private theorem kernel_mul_log_integrable {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    IntervalIntegrable (fun t => kernel t * log t) volume x y :=
  ((kernel_cont x y hx).mul (continuousOn_log.mono (by
    intro t ht
    exact (show t ≠ 0 by linarith [ht.1])))).intervalIntegrable_of_Icc hxy

private theorem kernel_log_integral {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (∫ t in x..y, kernel t * log t) = log (log y)-log (log x) := by
  rw [← integral_inv_div_log (show 1 < x by linarith) (show 1 < y by linarith)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le hxy] at ht
  have hl : log t ≠ 0 := (log_pos (by linarith [ht.1])).ne'
  unfold kernel
  field_simp [hl]

theorem reciprocalPrimeSum_sub_eq_band {x y : ℝ} (hxy : x ≤ y) :
    reciprocalPrimeSum y-reciprocalPrimeSum x = bandMass x y := by
  have hs : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊y⌋₊ := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h₁.trans (Nat.floor_le_floor hxy),h₂⟩
  have h := Finset.sum_sdiff (f := fun p : ℕ => 1/(p : ℝ)) hs
  unfold reciprocalPrimeSum bandMass primeBand
  linarith only [h]

/-- A shrinking explicit error, uniformly over every upper endpoint y≥x≥2. -/
theorem reciprocal_band_loglog_error {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    |bandMass x y-(log (log y)-log (log x))| ≤ 2*mertensConstant/log x := by
  have hy := hx.trans hxy
  have hxl : 0 < log x := log_pos (by linarith)
  have hyl : 0 < log y := log_pos (by linarith)
  have habx := reciprocalPrimeSum_abel hx
  change reciprocalPrimeSum x = logPrimeSum x/log x +
    ∫ t in (2 : ℝ)..x, kernel t * logPrimeSum t at habx
  have haby := reciprocalPrimeSum_abel hy
  change reciprocalPrimeSum y = logPrimeSum y/log y +
    ∫ t in (2 : ℝ)..y, kernel t * logPrimeSum t at haby
  have hjx := kernel_mul_sum_integrable hx
  have hjy := kernel_mul_sum_integrable hy
  have hj : IntervalIntegrable (fun t => kernel t * logPrimeSum t) volume x y := hjy.mono_set (by
    rw [Set.uIcc_of_le hxy,Set.uIcc_of_le hy]
    exact Set.Icc_subset_Icc_left hx)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hjx hj
  have hgl := kernel_mul_log_integrable hx hxy
  have hK : IntervalIntegrable kernel volume x y := (kernel_cont x y hx).intervalIntegrable_of_Icc hxy
  have he : IntervalIntegrable (fun t => kernel t * (logPrimeSum t-log t)) volume x y := by
    simpa only [mul_sub] using (hj.sub hgl)
  have hE₁ : ∀ t ∈ Set.Icc x y, |kernel t * (logPrimeSum t-log t)| ≤ mertensConstant * kernel t := by
    intro t ht
    have hk := kernel_pos (hx.trans ht.1)
    rw [abs_mul,abs_of_nonneg hk,mul_comm mertensConstant]
    exact mul_le_mul_of_nonneg_left (mertens_first (hx.trans ht.1)) hk
  have hnorm : |∫ t in x..y, kernel t * (logPrimeSum t-log t)| ≤
      ∫ t in x..y, mertensConstant * kernel t :=
    (intervalIntegral.abs_integral_le_integral_abs hxy).trans
      (intervalIntegral.integral_mono_on hxy he.abs (hK.const_mul _) hE₁)
  have hplain : (∫ t in x..y, kernel t) = 1/log x-1/log y := by
    exact (integral_inv_div_log_sq (show 1 < x by linarith) (show 1 < y by linarith)).trans
      (by simp only [one_div])
  rw [intervalIntegral.integral_const_mul,hplain] at hnorm
  have hB : bandMass x y-(log (log y)-log (log x)) =
      (logPrimeSum y-log y)/log y-(logPrimeSum x-log x)/log x +
      ∫ t in x..y, kernel t * (logPrimeSum t-log t) := by
    rw [← reciprocalPrimeSum_sub_eq_band hxy,habx,haby]
    simp_rw [mul_sub,intervalIntegral.integral_sub hj hgl,kernel_log_integral hx hxy,sub_div,
      div_self hxl.ne',div_self hyl.ne']
    linarith only [hsplit]
  rw [hB]
  have h₁ : |(logPrimeSum x-log x)/log x| ≤ mertensConstant/log x := by
    rw [abs_div,abs_of_pos hxl]
    exact div_le_div_of_nonneg_right (mertens_first hx) hxl.le
  have h₂ : |(logPrimeSum y-log y)/log y| ≤ mertensConstant/log y := by
    rw [abs_div,abs_of_pos hyl]
    exact div_le_div_of_nonneg_right (mertens_first hy) hyl.le
  calc
    _ ≤ |(logPrimeSum y-log y)/log y-(logPrimeSum x-log x)/log x| +
        |∫ t in x..y, kernel t * (logPrimeSum t-log t)| := abs_add_le ..
    _ ≤ _ := by
      have h₃ := abs_sub_le ((logPrimeSum y-log y)/log y) 0 ((logPrimeSum x-log x)/log x)
      rw [sub_zero,zero_sub,abs_neg] at h₃
      linarith only [h₁,h₂,h₃,hnorm,mul_sub mertensConstant (1/log x) (1/log y),
        mul_one_div mertensConstant (log x),mul_one_div mertensConstant (log y),mul_div_assoc 2 mertensConstant (log x)]

/-- In logarithmic coordinates every fixed positive band tends to
the log ratio, and the error is uniform in its upper endpoint. -/
theorem reciprocal_power_band_error {D a b : ℝ} (hD : 1 < D) (ha : 0 < a)
    (hab : a ≤ b) (hDa : 2 ≤ D^a) :
    |bandMass (D^a) (D^b) - log (b/a)| ≤ 2*mertensConstant/(a*log D) := by
  have hD₀ : 0 < D := by linarith
  have hDlog := log_pos hD
  have hb : 0 < b := ha.trans_le hab
  have h := reciprocal_band_loglog_error hDa (rpow_le_rpow_of_exponent_le hD.le hab)
  rw [log_rpow hD₀,log_rpow hD₀,log_mul hb.ne' hDlog.ne',log_mul ha.ne' hDlog.ne',
    log_div hb.ne' ha.ne'] at *
  convert h using 2; ring

/-- Two-sided shrinking error for any pair of moving endpoints above
a fixed cutoff. This is the uniform finite-box interface. -/
theorem reciprocal_power_band_uniform {D a l r : ℝ} (hD : 1 < D) (ha : 0 < a)
    (hal : a ≤ l) (hlr : l ≤ r) (hDa : 2 ≤ D^a) :
    |bandMass (D^l) (D^r) - log (r/l)| ≤ 2*mertensConstant/(a*log D) := by
  have h := reciprocal_power_band_error hD (ha.trans_le hal) hlr
    (hDa.trans (rpow_le_rpow_of_exponent_le hD.le hal))
  have hDlog := log_pos hD
  have hC : 0 ≤ (2:ℝ)*mertensConstant := by unfold mertensConstant; positivity
  exact h.trans (div_le_div_of_nonneg_left hC (mul_pos ha hDlog)
    (mul_le_mul_of_nonneg_right hal hDlog.le))

#print axioms reciprocalPrimeSum_sub_eq_band
#print axioms reciprocal_band_loglog_error
#print axioms reciprocal_power_band_error
#print axioms reciprocal_power_band_uniform

end GreavesMertens

#print axioms GreavesMertens.kernel_cont

#print axioms GreavesMertens.kernel_pos

#print axioms GreavesMertens.kernel_mul_sum_integrable

#print axioms GreavesMertens.kernel_mul_log_integrable

#print axioms GreavesMertens.kernel_log_integral
