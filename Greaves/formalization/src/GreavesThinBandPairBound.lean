import GreavesThinBandMajorants

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget Finset
open scoped ENNReal BigOperators
noncomputable section
namespace GreavesQuadratic

def thinPairTuple (z : ℝ×ℝ) : Fin 2 → ℝ := MeasurableEquiv.finTwoArrow.symm z

lemma measurable_thinPairTuple : Measurable thinPairTuple := MeasurableEquiv.finTwoArrow.symm.measurable

lemma thinPairTuple_zero (z : ℝ×ℝ) : thinPairTuple z 0 = z.1 := rfl
lemma thinPairTuple_one (z : ℝ×ℝ) : thinPairTuple z 1 = z.2 := rfl

lemma total_thinPairTuple (z : ℝ×ℝ) : total (thinPairTuple z) = z.1+z.2 := by
  simp [total, Fin.sum_univ_two, thinPairTuple_zero, thinPairTuple_one]

lemma thinPairTuple_preserving :
    MeasurePreserving thinPairTuple (positiveAxis.prod positiveAxis) (positiveBox 2) :=
  (measurePreserving_finTwoArrow positiveAxis).symm

def pairThinIntegrand (D : Kernel) (h : ℝ) (z : ℝ×ℝ) : ℝ≥0∞ :=
  (thinBand h).indicator (fun _ => (1:ℝ≥0∞)) (z.1+z.2) *
    (ENNReal.ofReal (D 2 (thinPairTuple z)) * (ENNReal.ofReal (z.1)⁻¹ * ENNReal.ofReal (z.2)⁻¹))

theorem thinBand_order_two_as_pair {D : Kernel} (hD : ∀ n, Measurable (D n)) (h : ℝ) :
    bandOrder (thinBand h) 2 (ennKernel D 2) (undampedWeight 2) =
      (2:ℝ≥0∞)⁻¹ * ∫⁻ z, pairThinIntegrand D h z ∂positiveAxis.prod positiveAxis := by
  unfold bandOrder
  rw [show ((2:ℕ).factorial : ℝ≥0∞) = 2 by norm_num]
  have hm : Measurable (fun z : Fin 2 → ℝ =>
    (thinBand h).indicator (fun _ => (1:ℝ≥0∞)) (total z) *
      (ennKernel D 2 z * ∏ i, ENNReal.ofReal (z i)⁻¹) * undampedWeight 2 z) :=
    measurable_bandOrderIntegrand (show MeasurableSet (thinBand h) from measurableSet_Ioo)
      (hD 2).ennreal_ofReal measurable_const
  rw [← thinPairTuple_preserving.lintegral_comp hm]
  simp [Fin.prod_univ_two, pairThinIntegrand, total_thinPairTuple, ennKernel, undampedWeight,
    thinPairTuple_zero,thinPairTuple_one]

lemma thinPair_ae_coordinates (b : ℝ) :
    ∀ᵐ z : ℝ×ℝ ∂positiveAxis.prod positiveAxis, 0 < z.1 ∧ 0 < z.2 ∧ z.1 ≠ b ∧ z.2 ≠ b := by
  have hp : ∀ᵐ t ∂positiveAxis, 0 < t := ae_restrict_mem measurableSet_Ioi
  have hne : ∀ᵐ t ∂positiveAxis, t ≠ b := ae_iff.mpr (by
    have h : positiveAxis {b} ≤ (volume : Measure ℝ) {b} := Measure.restrict_le_self _
    simpa using h.trans_eq (measure_singleton b))
  have h₁ : ∀ᵐ z : ℝ×ℝ ∂positiveAxis.prod positiveAxis, 0 < z.1 ∧ z.1 ≠ b :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (hp.and hne)
  have h₂ : ∀ᵐ z : ℝ×ℝ ∂positiveAxis.prod positiveAxis, 0 < z.2 ∧ z.2 ≠ b :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually (hp.and hne)
  filter_upwards [h₁,h₂] with _ h₁ h₂
  exact ⟨h₁.1,h₂.1,h₁.2,h₂.2⟩

lemma thinPair_smallLabels_empty {z : ℝ×ℝ} (hx : 1/2 < z.1) (hy : 1/2 < z.2) :
    smallLabels (1/2) (thinPairTuple z) = ∅ := by
  ext i
  fin_cases i
  · simp [smallLabels, thinPairTuple_zero]; simpa [one_div] using hx
  · simp [smallLabels, thinPairTuple_one]; simpa [one_div] using hy

lemma thinPair_smallLabels_left {z : ℝ×ℝ} (hx : z.1 < 1/2) (hy : 1/2 < z.2) :
    smallLabels (1/2) (thinPairTuple z) = {0} := by
  ext i
  fin_cases i
  · simp [smallLabels, thinPairTuple_zero]; simpa [one_div] using hx.le
  · simp [smallLabels, thinPairTuple_one]; simpa [one_div] using hy

lemma thinPair_smallLabels_right {z : ℝ×ℝ} (hx : 1/2 < z.1) (hy : z.2 < 1/2) :
    smallLabels (1/2) (thinPairTuple z) = {1} := by
  ext i
  fin_cases i
  · simp [smallLabels, thinPairTuple_zero]; simpa [one_div] using hx
  · simp [smallLabels, thinPairTuple_one]; simpa [one_div] using hy.le

private lemma pair_bound_big {d x y : ℝ} (hx : 1/2 < x) (hy : 1/2 < y) :
    ENNReal.ofReal d * (ENNReal.ofReal x⁻¹ * ENNReal.ofReal y⁻¹) ≤
      ENNReal.ofReal (4 * max d 0) := by
  have hx' : x⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (lt_trans (by norm_num) hx)]
    linarith
  have hy' : y⁻¹ ≤ 2 := by
    rw [← one_div, div_le_iff₀ (lt_trans (by norm_num) hy)]
    linarith
  calc
    _ ≤ ENNReal.ofReal (max d 0) * (ENNReal.ofReal 2 * ENNReal.ofReal 2) := by
      gcongr
      exact le_max_left _ _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
        ← ENNReal.ofReal_mul (le_max_right _ _)]
      congr 1
      ring

private lemma pair_bound_mixed {d x y : ℝ} (hx : 0 < x) (hsmall : x < 1/2) (hy : 1-x < y) :
    ENNReal.ofReal d * (ENNReal.ofReal x⁻¹ * ENNReal.ofReal y⁻¹) ≤
      ENNReal.ofReal (max d 0 / (x*(1-x))) := by
  have hh : 0 < 1-x := by linarith
  have hy' : y⁻¹ ≤ (1-x)⁻¹ := inv_anti₀ hh hy.le
  calc
    _ ≤ ENNReal.ofReal (max d 0) * (ENNReal.ofReal x⁻¹ * ENNReal.ofReal (1-x)⁻¹) := by
      gcongr
      exact le_max_left _ _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le), ← ENNReal.ofReal_mul (le_max_right _ _)]
      congr 1
      simp [div_eq_mul_inv, mul_inv_rev, mul_comm]

theorem pairThinIntegrand_majorized {D : Kernel} (hD : ignoresLargeAE D (1/2)) (h : ℝ) :
    ∀ᵐ z ∂positiveAxis.prod positiveAxis,
      pairThinIntegrand D h z ≤
        thinBigMajorant D h z + thinMixedMajorant D h z + thinMixedMajorant D h z.swap := by
  have hi := thinPairTuple_preserving.quasiMeasurePreserving.ae (hD 2)
  filter_upwards [hi, thinPair_ae_coordinates (1/2)] with z hz hxy
  obtain ⟨hxpos,hypos,hxne,hyne⟩ := hxy
  unfold pairThinIntegrand
  by_cases ht : z.1+z.2 ∈ thinBand h
  · rw [Set.indicator_of_mem ht, one_mul]
    by_cases hx : z.1 < 1/2
    · have hy : 1/2 < z.2 := by linarith [ht.1]
      have hyL : 1-z.1 < z.2 := by linarith [ht.1]
      have hyR : z.2 < 1+h-z.1 := by linarith [ht.2]
      have hm : z ∈ thinMixedSet h := ⟨⟨hxpos,hx⟩,⟨hyL,hyR⟩⟩
      rw [thinPair_smallLabels_left hx hy, kernelOnPacket_singleton, thinPairTuple_zero] at hz
      rw [hz, thinMixedMajorant, Set.indicator_of_mem hm]
      exact (pair_bound_mixed hxpos hx hyL).trans
        (le_trans (le_add_of_nonneg_left bot_le) (le_add_of_nonneg_right bot_le))
    · have hx' : 1/2 < z.1 := lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hxne)
      by_cases hy : z.2 < 1/2
      · have hxL : 1-z.2 < z.1 := by linarith [ht.1]
        have hxR : z.1 < 1+h-z.2 := by linarith [ht.2]
        have hm : z.swap ∈ thinMixedSet h := ⟨⟨hypos,hy⟩,⟨hxL,hxR⟩⟩
        rw [thinPair_smallLabels_right hx' hy, kernelOnPacket_singleton, thinPairTuple_one] at hz
        have hmr : thinMixedMajorant D h z.swap = singletonThinCost D z.2 :=
          Set.indicator_of_mem hm _
        rw [hz, hmr, mul_comm (ENNReal.ofReal (z.1)⁻¹)]
        exact (pair_bound_mixed hypos hy hxL).trans (le_add_of_nonneg_left bot_le)
      · have hy' : 1/2 < z.2 := lt_of_le_of_ne (le_of_not_gt hy) (Ne.symm hyne)
        have hxR : z.1 < 1/2+h := by linarith [ht.2]
        have hyR : z.2 < 1/2+h := by linarith [ht.2]
        have hm : z ∈ thinStrip h ×ˢ thinStrip h := ⟨⟨hx',hxR⟩,⟨hy',hyR⟩⟩
        rw [thinPair_smallLabels_empty hx' hy', kernelOnPacket_empty] at hz
        rw [hz, thinBigMajorant, Set.indicator_of_mem hm]
        exact (pair_bound_big hx' hy').trans
          (le_trans (le_add_of_nonneg_right bot_le) (le_add_of_nonneg_right bot_le))
  · rw [Set.indicator_of_notMem ht, zero_mul]
    exact bot_le

#print axioms thinBand_order_two_as_pair
#print axioms pairThinIntegrand_majorized

end GreavesQuadratic

#print axioms GreavesQuadratic.pair_bound_big

#print axioms GreavesQuadratic.pair_bound_mixed
