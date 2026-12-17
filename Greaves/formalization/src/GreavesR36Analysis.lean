import GreavesR36Mark
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic

/-!
# Absolute-continuity step in R36 marked.tex

The derivative identity for the third density is an input to this lemma,
not a consequence of its conclusion. The measure is ordinary Lebesgue
volume; changing a representative on a null set is not a pointwise
differentiability assumption.
-/

open Filter MeasureTheory Set
open scoped Interval Topology

namespace GreavesR36Mark

/-- From the almost-everywhere derivative j'(x)=x+3m−3, absolute
continuity, and j(3/2)≥0, deduce the lower parabola used in R36. -/
theorem third_density_lower_parabola {j : ℝ → ℝ} {t m b : ℝ} (ht : t ≤ 3/2)
    (hj : AbsolutelyContinuousOnInterval j t (3/2))
    (hderiv : ∀ᵐ x : ℝ, x ∈ uIcc t (3/2) → HasDerivAt j (x+3*m-3) x)
    (hm : m ≤ 1/2+b) (hn : 0 ≤ j (3/2)) :
    (3/2-t)^2/2 - 3*b*(3/2-t) ≤ j t := by
  let P : ℝ → ℝ := fun x => x^2/2 + (3*m-3)*x
  have hP (x : ℝ) : HasDerivAt P (x+3*m-3) x := by
    have h₁ := ((hasDerivAt_id x).pow 2).div_const (2 : ℝ)
    have h₂ := (hasDerivAt_id x).const_mul (3*m-3)
    have hs := h₁.add h₂
    change HasDerivAt P ((2 : ℝ) * x^(2-1) * 1 / 2 + (3*m-3)*1) x at hs
    have hh : (2 : ℝ) * x^(2-1) * 1 / 2 + (3*m-3)*1 = x+3*m-3 := by
      norm_num
      ring
    rwa [hh] at hs
  have hP_ac : AbsolutelyContinuousOnInterval P t (3/2) := by
    have hP_smooth : ContDiff ℝ 1 P := by unfold P; fun_prop
    exact hP_smooth.contDiffOn.absolutelyContinuousOnInterval
  have hdiff : ∀ᵐ x : ℝ, x ∈ uIcc t (3/2) → HasDerivAt (j-P) 0 x := by
    filter_upwards [hderiv] with x hx hx'
    simpa only [sub_self] using (hx hx').sub (hP x)
  obtain ⟨c, hc⟩ := (hj.sub hP_ac).const_of_ae_hasDerivAt_zero hdiff
  have hleft : j t - P t = c := hc t (by simp)
  have hright : j (3/2)-P (3/2) = c := hc (3/2) (by simp)
  dsimp [P] at hleft hright
  have hprod := mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr ht)
  nlinarith only [hleft, hright, hprod, hn]

/-- A simple uniform lower bound on the portion of the third density used
in the final integral of R36. No continuity or pointwise values at t=1 are
assumed here. -/
theorem third_density_uniform_on_short_band {j : ℝ → ℝ} {t m b ε : ℝ}
    (h₁ : 1 ≤ t) (h₂ : t ≤ 1+ε) (hε : ε ≤ 1/2) (hb : 0 ≤ b)
    (hj : AbsolutelyContinuousOnInterval j t (3/2))
    (hderiv : ∀ᵐ x : ℝ, x ∈ uIcc t (3/2) → HasDerivAt j (x+3*m-3) x)
    (hm : m ≤ 1/2+b) (hn : 0 ≤ j (3/2)) :
    (1/2-ε)^2/2 - 3*b/2 ≤ j t := by
  have ht : t ≤ 3/2 := by linarith
  have hP := third_density_lower_parabola ht hj hderiv hm hn
  have hsq : (1/2-ε)^2 ≤ (3/2-t)^2 :=
    pow_le_pow_left₀ (by linarith : 0 ≤ (1/2-ε)) (by linarith) 2
  have hlin := mul_le_mul_of_nonneg_left (show 3/2-t ≤ 1/2 by linarith) hb
  nlinarith only [hP, hsq, hlin]

#print axioms third_density_lower_parabola
#print axioms third_density_uniform_on_short_band

/-- Integrate the cost of the short third-density band without requiring a
pointwise boundary value at t=1. -/
theorem integrate_third_density {j : ℝ → ℝ} {m b ε : ℝ} (hε : 0 ≤ ε)
    (hε' : ε ≤ 1/2) (hb : 0 ≤ b) (hm : m ≤ 1/2+b) (hn : 0 ≤ j (3/2))
    (hint : IntervalIntegrable j volume 1 (1+ε))
    (hac : ∀ t ∈ Ioo (1 : ℝ) (1+ε), AbsolutelyContinuousOnInterval j t (3/2))
    (hderiv : ∀ t ∈ Ioo (1 : ℝ) (1+ε),
      ∀ᵐ x : ℝ, x ∈ uIcc t (3/2) → HasDerivAt j (x+3*m-3) x) :
    ε*((1/2-ε)^2/2 - 3*b/2) ≤ ∫ t in (1 : ℝ)..(1+ε), j t := by
  let P : ℝ := (1/2-ε)^2/2 - 3*b/2
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (show (1 : ℝ) ≤ 1+ε by linarith)
    (intervalIntegrable_const (c := P)) hint (fun t ht =>
      third_density_uniform_on_short_band ht.1.le ht.2.le hε' hb
        (hac t ht) (hderiv t ht) hm hn)
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hmono
  exact hmono

/-- Scalar limit step of the one-mark argument, with the nontrivial
normalizing mass d allowed to depend on a and no limit assumption on d.
The derivative and measure arguments must supply the eventual bounds. -/
theorem incompatible_marked_budget (d : ℝ → ℝ)
    (hd : ∀ᶠ a : ℝ in atTop, 1 - Real.exp (-Real.sqrt a) ≤ d a)
    (hbudget : ∀ᶠ a : ℝ in atTop,
      let ε : ℝ := 1/10000
      let b : ℝ := (Real.sqrt a)⁻¹
      d a * (1 - Real.exp (-a)) * Real.log (1+ε) +
        d a * ε * ((1/2-ε)^2/2 - 3*b/2) / 162 ≤ ε+b+1/a) : False := by
  let ε : ℝ := 1/10000
  let b (a : ℝ) := (Real.sqrt a)⁻¹
  let F (a : ℝ) := (1 - Real.exp (-a)) * Real.log (1+ε) +
        ε * ((1/2-ε)^2/2 - 3*b a/2) / 162
  let K := Real.log (1+ε) + ε*(1/2-ε)^2/324
  have hK : ε < K := by
    have he : 0 < 1+ε := by dsimp [ε]; norm_num
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr he)
    rw [Real.log_inv] at hl
    have hnum : ε < 1 - (1+ε)⁻¹ + ε*(1/2-ε)^2/324 := by dsimp [ε]; norm_num
    dsimp [K]
    linarith only [hl,hnum]
  have heps : 0 < ε := by dsimp [ε]; norm_num
  have hexp : Tendsto (fun a : ℝ => Real.exp (-a)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hexp' : Tendsto (fun a : ℝ => Real.exp (-Real.sqrt a)) atTop (𝓝 0) :=
    hexp.comp Real.tendsto_sqrt_atTop
  have hb : Tendsto b atTop (𝓝 0) := tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hc : Tendsto (fun a : ℝ => 1/a) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0))
  have hF : Tendsto F atTop (𝓝 K) := by
    have h₁ := (tendsto_const_nhds (x := (1 : ℝ))).sub hexp |>.mul_const (Real.log (1+ε))
    have h₂ := (tendsto_const_nhds (x := ((1/2-ε)^2/2))).sub
      ((hb.const_mul (3 : ℝ)).div_const (2 : ℝ))
    have h₃ := (h₂.const_mul ε).div_const (162 : ℝ)
    have hs := h₁.add h₃
    change Tendsto F atTop _ at hs
    convert hs using 2
    dsimp [K]
    ring
  have hlow : Tendsto (fun a : ℝ => (1 - Real.exp (-Real.sqrt a)) * F a) atTop (𝓝 K) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp').mul hF
  have hright : Tendsto (fun a : ℝ => ε+b a+1/a) atTop (𝓝 ε) := by
    simpa using ((tendsto_const_nhds (x := ε)).add hb).add hc
  have hev := hF.eventually_const_lt (heps.trans hK)
  have horder : ∀ᶠ a : ℝ in atTop, (1 - Real.exp (-Real.sqrt a)) * F a ≤ ε+b a+1/a := by
    filter_upwards [hev, hd, hbudget] with a ha hd' hbudget'
    have hs := mul_le_mul_of_nonneg_right hd' ha.le
    have hupper : d a * F a ≤ ε+b a+1/a := by
      dsimp only [F, b]
      dsimp only at hbudget'
      change d a * (1 - Real.exp (-a)) * Real.log (1+ε) +
        d a * ε * ((1/2-ε)^2/2 - 3*(Real.sqrt a)⁻¹/2) / 162 ≤
          ε+(Real.sqrt a)⁻¹+1/a at hbudget'
      nlinarith only [hbudget']
    exact hs.trans hupper
  exact hK.not_ge (le_of_tendsto_of_tendsto hlow hright horder)

#print axioms integrate_third_density
#print axioms incompatible_marked_budget

/-- The contradiction from the exact one-mark integral budget and the
a.e. density derivative. Earlier R36 work still has to produce this data
from the continuous kernel; it is not postulated as an axiom. -/
theorem impossible_third_density_package (d m : ℝ → ℝ) (j : ℝ → ℝ → ℝ)
    (hd : ∀ᶠ a : ℝ in atTop, 1 - Real.exp (-Real.sqrt a) ≤ d a)
    (hlocal : ∀ᶠ a : ℝ in atTop,
      let ε : ℝ := 1/10000
      m a ≤ 1/2+(Real.sqrt a)⁻¹ ∧ 0 ≤ j a (3/2) ∧
      IntervalIntegrable (j a) volume 1 (1+ε) ∧
      (∀ t ∈ Ioo (1 : ℝ) (1+ε), AbsolutelyContinuousOnInterval (j a) t (3/2)) ∧
      (∀ t ∈ Ioo (1 : ℝ) (1+ε),
        ∀ᵐ x : ℝ, x ∈ uIcc t (3/2) → HasDerivAt (j a) (x+3*m a-3) x))
    (hbudget : ∀ᶠ a : ℝ in atTop,
      let ε : ℝ := 1/10000
      d a * (1-Real.exp (-a)) * Real.log (1+ε) +
        d a * (∫ t in (1 : ℝ)..(1+ε), j a t)/162 ≤ ε+(Real.sqrt a)⁻¹+1/a) :
    False := by
  apply incompatible_marked_budget d hd
  let ε : ℝ := 1/10000
  filter_upwards [hd, hlocal, hbudget] with a hda hla hba
  obtain ⟨hm, hn, hI, hAC, hder⟩ := hla
  have hd0 : 0 ≤ d a := (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (Real.sqrt_nonneg _)))).trans hda
  have hb : 0 ≤ (Real.sqrt a)⁻¹ := by positivity
  have hcost := integrate_third_density (show 0 ≤ ε by dsimp [ε]; norm_num)
    (show ε ≤ 1/2 by dsimp [ε]; norm_num) hb hm hn hI hAC hder
  have H := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hd0)
    (show (0 : ℝ) ≤ 162 by norm_num)
  change d a * (1-Real.exp (-a)) * Real.log (1+ε) +
      d a * ε * ((1/2-ε)^2/2 - 3*(Real.sqrt a)⁻¹/2)/162 ≤ ε+(Real.sqrt a)⁻¹+1/a
  calc
    _ ≤ d a * (1-Real.exp (-a)) * Real.log (1+ε) +
        d a * (∫ t in (1 : ℝ)..(1+ε), j a t)/162 := by
      exact add_le_add le_rfl (by simpa only [mul_assoc] using H)
    _ ≤ _ := hba

#print axioms impossible_third_density_package

end GreavesR36Mark
