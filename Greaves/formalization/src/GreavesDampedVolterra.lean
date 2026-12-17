import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

open Set MeasureTheory Real intervalIntegral

namespace GreavesSupport

noncomputable def damp (a t : ℝ) : ℝ := 1 - exp (-a*t)

theorem damp_nonneg (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) : 0 ≤ damp a t := by
  have hp : -a*t ≤ 0 := by nlinarith
  have he := Real.exp_le_exp.mpr hp
  simpa [damp, Real.exp_zero, sub_nonneg] using he

theorem damp_le (a t : ℝ) : damp a t ≤ a*t := by
  have he := Real.add_one_le_exp (-a*t)
  unfold damp
  linarith only [he]

theorem deriv_linear (a t : ℝ) : HasDerivAt (fun u : ℝ => a*u) a t := by
  convert (hasDerivAt_const t a).mul (hasDerivAt_id t) using 1
  · funext u
    rfl
  · simp

theorem deriv_exp_linear (a t : ℝ) :
    HasDerivAt (fun u : ℝ => exp (a*u)) (a*exp (a*t)) t := by
  simpa only [mul_comm] using (deriv_linear a t).exp

theorem deriv_damp_affine (a t u : ℝ) :
    HasDerivAt (fun u : ℝ => -a*(t-u)) a u := by
  convert (deriv_linear a u).sub_const (a*t) using 1
  funext v
  ring

/-- The integrating-factor uniqueness step, for continuous Volterra densities. -/
theorem abs_zero_of_primitive_bound (a : ℝ) (r : ℝ → ℝ) (hr : Continuous r)
    (hb : ∀ t > 0, |r t| ≤ a * (∫ u in (0:ℝ)..t, |r u|)) :
    ∀ t > 0, r t = 0 := by
  let V : ℝ → ℝ := fun t => ∫ u in (0:ℝ)..t, |r u|
  let W : ℝ → ℝ := fun t => exp (-a*t) * V t
  have hv (t : ℝ) : HasDerivAt V (|r t|) t :=
    intervalIntegral.integral_hasDerivAt_right (hr.abs.intervalIntegrable _ _)
      hr.abs.aestronglyMeasurable.stronglyMeasurableAtFilter hr.abs.continuousAt
  have he (t : ℝ) := deriv_exp_linear (-a) t
  have hw (t : ℝ) : HasDerivAt W (exp (-a*t)*(|r t|-a*V t)) t := by
    convert (he t).mul (hv t) using 1 <;> ring
  have hac : AntitoneOn W (Ici (0:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · have hd : Differentiable ℝ W := fun t => (hw t).differentiableAt
      exact hd.continuous.continuousOn
    · exact fun t _ => (hw t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hw t).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_nonneg _) (sub_nonpos.mpr (hb t ht))
  intro t ht
  have hW0 : W 0 = 0 := by simp [W, V]
  have hWt : W t ≤ 0 := by
    rw [← hW0]
    exact hac (show (0:ℝ) ∈ Ici 0 by simp) (show t ∈ Ici 0 from ht.le) ht.le
  have hV0 : 0 ≤ V t := intervalIntegral.integral_nonneg ht.le (fun u _ => abs_nonneg (r u))
  have hePos := exp_pos (-a*t)
  have hVeq : V t = 0 := by
    apply le_antisymm _ hV0
    exact nonpos_of_mul_nonpos_right hWt hePos
  have hRt := hb t ht
  change |r t| ≤ a * V t at hRt
  rw [hVeq, mul_zero] at hRt
  exact le_antisymm ((le_abs_self _).trans hRt) (neg_nonpos.mp ((neg_le_abs _).trans hRt))

theorem damp_mul_continuous (a t : ℝ) (r : ℝ → ℝ) (hr : Continuous r) :
    Continuous (fun u => damp a (t-u)*r u) := by
  unfold damp
  fun_prop

/-- The same real Volterra uniqueness estimate works for either sign. -/
theorem signed_damped_volterra_unique (a σ : ℝ) (ha : 0 ≤ a) (hσ : |σ| ≤ 1)
    (q₁ q₂ : ℝ → ℝ) (hc₁ : Continuous q₁) (hc₂ : Continuous q₂)
    (h₁ : ∀ t > 0, t*q₁ t = σ*damp a t +
      σ*(∫ u in (0:ℝ)..t, damp a (t-u)*q₁ u))
    (h₂ : ∀ t > 0, t*q₂ t = σ*damp a t +
      σ*(∫ u in (0:ℝ)..t, damp a (t-u)*q₂ u)) :
    ∀ t > 0, q₁ t = q₂ t := by
  let r : ℝ → ℝ := fun t => q₁ t-q₂ t
  have hr : Continuous r := hc₁.sub hc₂
  have hb : ∀ t > 0, |r t| ≤ a * (∫ u in (0:ℝ)..t, |r u|) := by
    intro t ht
    have hi₁ := (damp_mul_continuous a t q₁ hc₁).intervalIntegrable (μ := volume) 0 t
    have hi₂ := (damp_mul_continuous a t q₂ hc₂).intervalIntegrable (μ := volume) 0 t
    have hi₃ : (∫ u in (0:ℝ)..t, damp a (t-u)*r u) =
        (∫ u in (0:ℝ)..t, damp a (t-u)*q₁ u) -
        (∫ u in (0:ℝ)..t, damp a (t-u)*q₂ u) := by
      rw [← intervalIntegral.integral_sub hi₁ hi₂]
      simp only [r, mul_sub]
    have hdiff : t*r t = σ*(∫ u in (0:ℝ)..t, damp a (t-u)*r u) := by
      rw [hi₃]
      calc
        _ = t*q₁ t - t*q₂ t := by dsimp [r]; ring
        _ = _ := by rw [h₁ t ht, h₂ t ht]; ring
    have hint₁ := (damp_mul_continuous a t r hr).abs.intervalIntegrable (μ := volume) 0 t
    have hint₂ := ((continuous_const (y := a*t)).mul hr.abs).intervalIntegrable (μ := volume) 0 t
    have hbound : (∫ u in (0:ℝ)..t, |damp a (t-u)*r u|) ≤
        ∫ u in (0:ℝ)..t, (a*t)*|r u| := by
      refine intervalIntegral.integral_mono_on ht.le hint₁ hint₂ ?_
      intro u hu
      have hv : 0 ≤ t-u := sub_nonneg.mpr hu.2
      have hku := damp_nonneg a (t-u) ha hv
      rw [abs_mul, abs_of_nonneg hku]
      exact mul_le_mul_of_nonneg_right
        ((damp_le a (t-u)).trans (mul_le_mul_of_nonneg_left (by linarith [hu.1]) ha))
        (abs_nonneg _)
    have htmp : t*|r t| ≤ t*(a*(∫ u in (0:ℝ)..t, |r u|)) := by
      calc
        _ = |t*r t| := by rw [abs_mul, abs_of_pos ht]
        _ = |σ| * |(∫ u in (0:ℝ)..t, damp a (t-u)*r u)| := by rw [hdiff, abs_mul]
        _ ≤ 1*|(∫ u in (0:ℝ)..t, damp a (t-u)*r u)| :=
          mul_le_mul_of_nonneg_right hσ (abs_nonneg _)
        _ ≤ (∫ u in (0:ℝ)..t, |damp a (t-u)*r u|) := by
          simpa using intervalIntegral.abs_integral_le_integral_abs
            (f := fun u => damp a (t-u)*r u) ht.le
        _ ≤ ∫ u in (0:ℝ)..t, (a*t)*|r u| := hbound
        _ = _ := by rw [intervalIntegral.integral_const_mul]; ring
    exact (mul_le_mul_iff_right₀ ht).mp htmp
  intro t ht
  exact sub_eq_zero.mp (abs_zero_of_primitive_bound a r hr hb t ht)

theorem damp_integral_constant (a t : ℝ) :
    (∫ u in (0:ℝ)..t, damp a (t-u)*a) = a*t - damp a t := by
  let g : ℝ → ℝ := fun u => a*u-exp (-a*(t-u))
  have hg (u : ℝ) : HasDerivAt g (damp a (t-u)*a) u := by
    have h₁ := deriv_linear a u
    have h₂ := deriv_damp_affine a t u
    convert h₁.sub h₂.exp using 1 <;> simp [g, damp, mul_sub] <;> ring
  have hcont : Continuous fun u => damp a (t-u)*a := damp_mul_continuous a t _ continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg u)
    (hcont.intervalIntegrable (μ := volume) 0 t)]
  simp [g, damp]
  ring

theorem damp_integral_negative_exp (a t : ℝ) :
    (∫ u in (0:ℝ)..t, damp a (t-u)*(-a*exp (-a*u))) =
      -damp a t + a*t*exp (-a*t) := by
  let g : ℝ → ℝ := fun u => exp (-a*u)+a*u*exp (-a*t)
  have hg (u : ℝ) : HasDerivAt g (damp a (t-u)*(-a*exp (-a*u))) u := by
    have h₁ := deriv_exp_linear (-a) u
    have h₂ : HasDerivAt (fun u => a*u*exp (-a*t)) (a*exp (-a*t)) u := by
      convert (deriv_linear a u).mul_const (exp (-a*t)) using 1
    have htimes : exp (-a*(t-u))*exp (-a*u) = exp (-a*t) := by
      rw [← exp_add]
      congr 1
      ring
    convert h₁.add h₂ using 1
    simp only [damp, sub_mul, one_mul]
    calc
      _ = -a*exp (-a*u) + a*(exp (-a*(t-u))*exp (-a*u)) := by ring
      _ = _ := by rw [htimes]
  have hcont : Continuous fun u => damp a (t-u)*(-a*exp (-a*u)) :=
    damp_mul_continuous a t _ (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hg u)
    (hcont.intervalIntegrable (μ := volume) 0 t)]
  simp [g, damp]
  ring

/-- Recognition of the positive exponent density from its Volterra equation. -/
theorem positive_exponential_density (a : ℝ) (ha : 0 ≤ a) (q : ℝ → ℝ)
    (hq : Continuous q)
    (h : ∀ t > 0, t*q t = damp a t+(∫ u in (0:ℝ)..t, damp a (t-u)*q u)) :
    ∀ t > 0, q t = a := by
  apply signed_damped_volterra_unique a 1 ha (by norm_num) q (fun _ => a) hq continuous_const
  · simpa using h
  · intro t ht
    simp only [one_mul, damp_integral_constant]
    ring

/-- Recognition of the negative exponent density from the same equation. -/
theorem negative_exponential_density (a : ℝ) (ha : 0 ≤ a) (q : ℝ → ℝ)
    (hq : Continuous q)
    (h : ∀ t > 0, t*q t = -damp a t-(∫ u in (0:ℝ)..t, damp a (t-u)*q u)) :
    ∀ t > 0, q t = -a*exp (-a*t) := by
  apply signed_damped_volterra_unique a (-1) ha (by norm_num) q _ hq (by fun_prop)
  · simpa only [neg_mul, one_mul, sub_eq_add_neg] using h
  · intro t ht
    rw [damp_integral_negative_exp]
    ring

#print axioms signed_damped_volterra_unique
#print axioms positive_exponential_density
#print axioms negative_exponential_density

end GreavesSupport
