import GreavesR36Analysis
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
R36 alternative: a quadratic test replaces the boundary distribution.
This file proves the sign extraction, the signed Laplace mixture from
ordinary integrability data, and the scalar passage to the needed mean
bound. It does not assume pointwise positivity of the pair interaction.
-/
open Filter MeasureTheory Set
open scoped Topology

namespace GreavesQuadratic

theorem leading_coefficient_nonneg (A B : ℝ)
    (h : ∀ n : ℕ, 0 ≤ 1 + (n:ℝ)*A + (n:ℝ)*((n:ℝ)-1)/2*B) : 0 ≤ B := by
  by_contra! hb
  obtain ⟨n, hn⟩ := exists_nat_gt (max (1:ℝ) (1 + 2*(A+1)/(-B)))
  obtain ⟨hn1, hden⟩ := max_lt_iff.mp hn
  have hneg : A + ((n:ℝ)-1)/2*B < -1 := by
    have h' : 2*(A+1)/(-B) < (n:ℝ)-1 := by linarith
    have h'' := (div_lt_iff₀ (by linarith : 0 < -B)).mp h'
    nlinarith only [h'']
  nlinarith only [h n, hn1, mul_lt_mul_of_pos_left hneg (by linarith : 0 < (n:ℝ))]

noncomputable def W (a x : ℝ) := a * Real.exp (-x*a) / x

theorem weight_mixture (a x l : ℝ) (hx : 0 < x) :
    (∫ s in Ioi a, a * Real.exp (-x*s) * l) = W a x * l := by
  rw [integral_mul_const, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hx)]
  unfold W
  ring

/-- A signed Fubini step. The nonnegative exponential tests imply positivity
for the singular weight W; the absolute-integrability input is for the
single weighted integral, not a joint-measure/Fubini assumption. -/
theorem signed_mixture_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [SFinite μ] (x L : Ω → ℝ) (hx : Measurable x) (hL : Measurable L)
    (hpos : ∀ᵐ z ∂μ, 0 < x z) {a : ℝ} (ha : 0 ≤ a)
    (habs : Integrable (fun z => W a (x z) * L z) μ)
    (htests : ∀ s : ℝ, a < s → 0 ≤ ∫ z, Real.exp (-(x z)*s) * L z ∂μ) :
    0 ≤ ∫ z, W a (x z) * L z ∂μ := by
  let F : Ω → ℝ → ℝ := fun z s => a * Real.exp (-(x z)*s) * L z
  have hmeas : Measurable (Function.uncurry F) := by
    change Measurable (fun z : Ω × ℝ => a * Real.exp (-(x z.1)*z.2) * L z.1)
    fun_prop
  have hf : Integrable (Function.uncurry F) (μ.prod (volume.restrict (Ioi a))) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hpos] with z hz
      exact ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hz) a).integrable.const_mul a).mul_const (L z)
    · refine habs.norm.congr ?_
      filter_upwards [hpos] with z hz
      change ‖W a (x z) * L z‖ = ∫ s in Ioi a, ‖a * Real.exp (-(x z)*s) * L z‖
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ha, abs_of_pos (Real.exp_pos _)]
      rw [weight_mixture a _ _ hz]
      have hw : 0 ≤ W a (x z) := by unfold W; positivity
      rw [abs_of_nonneg hw]
  have hchange : (∫ z, W a (x z) * L z ∂μ) = ∫ z, (∫ s in Ioi a, F z s) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hpos] with z hz
    exact (weight_mixture a (x z) (L z) hz).symm
  rw [hchange, integral_integral_swap hf]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  dsimp only [F]
  simp_rw [mul_assoc a]
  rw [integral_const_mul]
  exact mul_nonneg ha (htests s hs)

theorem eventual_small_tail (K : ℝ) (d : ℝ → ℝ)
    (hd : ∀ᶠ a : ℝ in atTop, 1 - Real.exp (-Real.sqrt a) ≤ d a) :
    ∀ᶠ a : ℝ in atTop, 0 < d a ∧ 2 * a * Real.exp (-Real.sqrt a) * K ≤ d a := by
  have h0 : Tendsto (fun a : ℝ => Real.exp (-Real.sqrt a)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp Real.tendsto_sqrt_atTop)
  have h1 : Tendsto (fun a : ℝ => a * Real.exp (-Real.sqrt a)) atTop (𝓝 0) := by
    refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
    simp only [Function.comp_apply, Real.sq_sqrt ha]
  have h2 : Tendsto (fun a : ℝ => 2 * a * Real.exp (-Real.sqrt a) * K) atTop (𝓝 0) := by
    simpa only [mul_assoc, mul_zero, zero_mul] using (h1.const_mul 2).mul_const K
  filter_upwards [hd, h0.eventually_lt_const (by norm_num : (0:ℝ) < 1/2),
    h2.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with a ha hb hc
  constructor <;> linarith

/-- The two square integrals of g can be compared separately with the
triangle. In particular we need neither an equality of these integrals
nor the old pointwise CDF inequality. -/
theorem mean_of_square_estimates {m d b tail G₁ G₂ L C : ℝ}
    (hd : 0 < d) (hb : 0 ≤ b) (hT : tail ≤ d)
    (h1 : d*(m-1/2) ≤ G₁) (h2 : d*(m-1/2) ≤ G₂)
    (hwall : G₁ + G₂ + L = C) (hL : 0 ≤ L)
    (hC : C ≤ b*d + b*tail) : m ≤ 1/2+b := by
  apply le_of_mul_le_mul_left _ hd
  nlinarith only [h1, h2, hwall, hL, hC, mul_le_mul_of_nonneg_left hT hb]

#print axioms leading_coefficient_nonneg
#print axioms weight_mixture
#print axioms signed_mixture_nonneg
#print axioms eventual_small_tail
#print axioms mean_of_square_estimates
end GreavesQuadratic

