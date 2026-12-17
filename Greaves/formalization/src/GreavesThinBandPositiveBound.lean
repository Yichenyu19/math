import GreavesThinBandPairBound

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped ENNReal BigOperators
noncomputable section
namespace GreavesQuadratic

/-- Quantitative thin-band bound for the positive part of the signed kernel.
In the ENNReal spectrum, ennKernel inserts a positive part already. -/
theorem evenBandMass_positive_thin_le {D : Kernel}
    (hD : ∀ n, Measurable (D n)) (hIgnore : ignoresLargeAE D (1/2))
    (hMany : nonpos_at_many_small D) {h : ℝ} (hp : 0 < h) (hh : h < 1/2) :
    evenBandMass (thinBand h) (ennKernel D) undampedWeight ≤
      ENNReal.ofReal h * (∫⁻ x in thinSmall, singletonThinCost D x) +
        ENNReal.ofReal (2*h^2*emptyPositive D) := by
  rw [thinBand_even_only_order_two hMany hh, thinBand_order_two_as_pair hD h]
  let J := ENNReal.ofReal h * ∫⁻ x in thinSmall, singletonThinCost D x
  let T := ENNReal.ofReal (4*emptyPositive D) * (ENNReal.ofReal h)^2
  have hMain : (∫⁻ z, pairThinIntegrand D h z ∂positiveAxis.prod positiveAxis) ≤ T+J+J := by
    have hBb := measurable_thinBigMajorant D h
    have hBm := measurable_thinMixedMajorant hD h
    let major (z : ℝ×ℝ) := thinBigMajorant D h z + thinMixedMajorant D h z +
      thinMixedMajorant D h z.swap
    have hI : (∫⁻ z, major z ∂(volume : Measure ℝ).prod volume) = T+J+J := by
      unfold major T J
      have hAdd : Measurable (fun z : ℝ×ℝ => thinBigMajorant D h z + thinMixedMajorant D h z) :=
        hBb.add hBm
      rw [lintegral_add_left hAdd (fun z : ℝ×ℝ => thinMixedMajorant D h z.swap),
        lintegral_add_left hBb,
        lintegral_thinMixedMajorant hD h, lintegral_thinMixedMajorant_swap hD h, lintegral_thinBigMajorant]
    rw [← hI]
    exact (lintegral_mono_ae (pairThinIntegrand_majorized hIgnore h)).trans
      (lintegral_mono' (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) le_rfl)
  apply (mul_le_mul_right hMain _).trans_eq
  have h₂ : (2:ℝ≥0∞)⁻¹ * 2 = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hhreal : (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) := by
    rw [ENNReal.ofReal_div_of_pos (show (0:ℝ) < 2 by norm_num), ENNReal.ofReal_one]
    norm_num
  calc
    _ = (2:ℝ≥0∞)⁻¹*T + ((2:ℝ≥0∞)⁻¹*2)*J := by ring
    _ = J + ENNReal.ofReal (2*h^2*emptyPositive D) := by
      rw [h₂, one_mul, add_comm]
      congr 1
      unfold T
      rw [hhreal, ← ENNReal.ofReal_pow hp.le,
        ← ENNReal.ofReal_mul (by unfold emptyPositive; positivity),
        ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
      congr 1
      ring

lemma ennKernel_positivePart_eq (D : Kernel) :
    ennKernel (fun n z => max (D n z) 0) = ennKernel D := by
  funext n z
  change ENNReal.ofReal (max (D n z) 0) = ENNReal.ofReal (D n z)
  by_cases h : 0 ≤ D n z
  · rw [max_eq_left h]
  · rw [max_eq_right (le_of_not_ge h), ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h), ENNReal.ofReal_zero]

theorem evenBandMass_explicit_positivePart_thin_le {D : Kernel}
    (hD : ∀ n, Measurable (D n)) (hIgnore : ignoresLargeAE D (1/2))
    (hMany : nonpos_at_many_small D) {h : ℝ} (hp : 0 < h) (hh : h < 1/2) :
    evenBandMass (Ioo 1 (1+h)) (ennKernel (fun n z => max (D n z) 0)) undampedWeight ≤
      ENNReal.ofReal h * (∫⁻ x in Ioo 0 (1/2),
        ENNReal.ofReal (max (kernelSingleton D x) 0/(x*(1-x)))) +
        ENNReal.ofReal (2*h^2*max (D 0 Fin.elim0) 0) := by
  rw [ennKernel_positivePart_eq]
  exact evenBandMass_positive_thin_le hD hIgnore hMany hp hh

#print axioms evenBandMass_positive_thin_le
#print axioms evenBandMass_explicit_positivePart_thin_le

end GreavesQuadratic
