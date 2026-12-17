import GreavesMarkedBudget
import GreavesAffineSlice
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace GreavesMarkedBudget
noncomputable section

def simplexMass (ε : ℝ) (D : (Fin 3 → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ z, (if total z ∈ Ioo 1 (1+ε) then D z else 0) ∂box 3

theorem keptKernel_ge_third {a y : ℝ} (ha : 2 ≤ a) (hy : y ∈ Ioo 0 (2 : ℝ)) :
    ENNReal.ofReal (1/3 : ℝ) ≤ keptKernel a y := by
  have hpos : 0 < 1+a*y := by nlinarith [mul_nonneg (show 0 ≤ a by linarith) hy.1.le]
  have he : Real.exp (-a*y) ≤ (1+a*y)⁻¹ := by
    rw [le_inv_comm₀ (Real.exp_pos _) hpos, ← Real.exp_neg]
    rw [show 1+a*y = a*y+1 by ring]
    simpa only [neg_mul, neg_neg] using Real.add_one_le_exp (a*y)
  have h1 : y / 3 ≤ 1 - (1+a*y)⁻¹ := by
    have h2 : y/3 * (1+a*y) ≤ 1+a*y-1 := by
      nlinarith [mul_nonneg (show 0 ≤ a-1 by linarith) hy.1.le,
        mul_nonneg (mul_nonneg (show 0 ≤ a by linarith) hy.1.le) (sub_nonneg.mpr hy.2.le)]
    apply (le_div_iff₀ hpos).mpr at h2
    calc
      y / 3 ≤ (1+a*y-1)/(1+a*y) := h2
      _ = 1-(1+a*y)⁻¹ := by field_simp
  have h : (1/3 : ℝ) ≤ keep a y / y := by
    apply (le_div_iff₀ hy.1).mpr
    unfold keep
    linarith only [h1, he]
  unfold keptKernel
  exact ENNReal.ofReal_le_ofReal h

lemma measurable_depletedKernel {n : ℕ} (a b : ℝ) {C : (Fin n.succ → ℝ) → ℝ≥0∞}
    (hC : Measurable C) : Measurable (depletedKernel a b C) := by
  have hcons : Measurable (fun p : (Fin n → ℝ) × ℝ => Fin.cons (α := fun _ : Fin n.succ => ℝ) p.2 p.1) := by
    apply Measurable.of_eval
    intro i
    induction i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using (measurable_snd : Measurable (Prod.snd : (Fin n → ℝ) × ℝ → ℝ))
    | succ j =>
      simp only [Fin.cons_succ]
      change Measurable ((fun f : Fin n → ℝ => f j) ∘ (Prod.fst : (Fin n → ℝ) × ℝ → Fin n → ℝ))
      exact (measurable_pi_apply j).comp measurable_fst
  have hm : Measurable
      (fun p : (Fin n → ℝ) × ℝ => singleMarkKernel a p.2 * C (Fin.cons (α := fun _ : Fin n.succ => ℝ) p.2 p.1)) := by
    apply Measurable.mul _ (hC.comp hcons)
    unfold singleMarkKernel
    fun_prop
  exact hm.lintegral_prod_right'

theorem third_budget_lower {a b ε : ℝ} (ha : 2 ≤ a)
    (C : (Fin 4 → ℝ) → ℝ≥0∞) (hC : Measurable C) :
    (ENNReal.ofReal (1/162 : ℝ) * simplexMass ε (depletedKernel a b C)) ≤
      retainedBudget a b ε 3 C := by
  unfold simplexMass retainedBudget
  have h : (∫⁻ z, (if total z ∈ Ioo 1 (1+ε) then depletedKernel a b C z else 0) ∂box 3)
       * ENNReal.ofReal (1/27 : ℝ) ≤
      ∫⁻ z, (if total z ∈ Ioo 1 (1+ε) then depletedKernel a b C z *
        ∏ i, keptKernel a (z i) else 0) ∂box 3 := by
    rw [← lintegral_mul_const _ (Measurable.ite
      (measurable_total measurableSet_Ioo) (measurable_depletedKernel a b hC) measurable_const)]
    apply lintegral_mono_ae
    filter_upwards [box_ae_mem 3] with z hz
    split_ifs with ht
    · apply mul_le_mul_right
      calc
        _ = ∏ _j : Fin 3, ENNReal.ofReal (1/3 : ℝ) := by
          rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by norm_num)]
          norm_num [Fin.prod_univ_three]
        _ ≤ _ := Finset.prod_le_prod (fun j _ => keptKernel_ge_third ha (hz j))
    · simp
  calc
    _ = ((↑(Nat.factorial 3) : ℝ≥0∞)⁻¹) *
        ((∫⁻ z, (if total z ∈ Ioo 1 (1+ε) then depletedKernel a b C z else 0) ∂box 3) *
          ENNReal.ofReal (1/27 : ℝ)) := by
            have hc : (↑(Nat.factorial 3) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/6 : ℝ) := by
              rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
              norm_num [Nat.factorial]
            rw [hc, mul_comm (∫⁻ _, _ ∂box 3), ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
            norm_num
    _ ≤ _ := mul_le_mul_right h _

theorem lintegral_inv_on_band {ε : ℝ} (he : 0 < ε) :
    (∫⁻ y in Ioo 1 (1+ε), ENNReal.ofReal y⁻¹ ∂(volume : Measure ℝ)) =
      ENNReal.ofReal (Real.log (1+ε)) := by
  have hle : (1 : ℝ) ≤ 1+ε := by linarith
  have hc : ContinuousOn (fun y : ℝ => y⁻¹) (Icc 1 (1+ε)) :=
    continuousOn_id.inv₀ (fun y hy => by change y ≠ 0; linarith [hy.1])
  have hi := (hc.intervalIntegrable_of_Icc (μ := volume) hle).1
  have hj : Integrable (fun y : ℝ => y⁻¹) ((volume : Measure ℝ).restrict (Ioo 1 (1+ε))) :=
    hi.mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hj
    (by filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hy
        exact inv_nonneg.mpr (by linarith [hy.1]))]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hle,
      integral_inv_of_pos (by norm_num) (by linarith), div_one]

theorem first_budget_lower {a b ε d : ℝ} (ha : 0 ≤ a)
    (he : 0 < ε) (he' : ε < 1) (hd : 0 ≤ d)
    (C : (Fin 2 → ℝ) → ℝ≥0∞)
    (hD : ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioo 1 (1+ε))),
      depletedKernel a b C (fun _ => y) = ENNReal.ofReal d) :
    ENNReal.ofReal (d * keep a 1 * Real.log (1+ε)) ≤ retainedBudget a b ε 1 C := by
  unfold retainedBudget
  norm_num [Nat.factorial]
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hem : MeasurePreserving e.symm (window 2) (box 1) :=
    (measurePreserving_piUnique (fun _ : Fin 1 => window 2)).symm
  rw [← hem.lintegral_comp_emb e.symm.measurableEmbedding]
  have heq (y : ℝ) : e.symm y = fun _ => y := by
    funext i; fin_cases i; rfl
  simp only [heq, total, Fin.sum_univ_one]
  change _ ≤ ∫⁻ y, (if y ∈ Ioo 1 (1+ε) then
      depletedKernel a b C (fun _ => y) * keptKernel a y else 0) ∂window 2
  rw [show (fun y : ℝ => if y ∈ Ioo 1 (1+ε) then
      depletedKernel a b C (fun _ => y) * keptKernel a y else 0) =
      (Ioo 1 (1+ε)).indicator (fun y => depletedKernel a b C (fun _ => y) * keptKernel a y)
    from funext (fun y => by rw [Set.indicator_apply])]
  rw [lintegral_indicator measurableSet_Ioo]
  change _ ≤ ∫⁻ y, _ ∂((volume.restrict (Ioo (0:ℝ) 2)).restrict (Ioo 1 (1+ε)))
  rw [Measure.restrict_restrict_of_subset (show Ioo (1:ℝ) (1+ε) ⊆ Ioo 0 2 from
    fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)]
  have hlower : (∫⁻ y in Ioo 1 (1+ε),
        ENNReal.ofReal (d * keep a 1) * ENNReal.ofReal y⁻¹ ∂(volume : Measure ℝ)) ≤
      ∫⁻ y in Ioo 1 (1+ε), depletedKernel a b C (fun _ => y) * keptKernel a y ∂(volume : Measure ℝ) := by
    apply lintegral_mono_ae
    filter_upwards [hD, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hDy hy
    rw [hDy, ENNReal.ofReal_mul hd, mul_assoc]
    apply mul_le_mul_right
    rw [← ENNReal.ofReal_mul (keep_nonneg ha (by norm_num))]
    apply ENNReal.ofReal_le_ofReal
    rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr (by linarith [hy.1]))
    unfold keep
    apply sub_le_sub_left
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hy.1.le)]
  rw [lintegral_const_mul _ (by fun_prop), lintegral_inv_on_band he,
    ← ENNReal.ofReal_mul (mul_nonneg hd (keep_nonneg ha (by norm_num)))] at hlower
  exact hlower

#print axioms third_budget_lower
#print axioms keptKernel_ge_third
#print axioms measurable_depletedKernel
#print axioms lintegral_inv_on_band
#print axioms first_budget_lower

end
end GreavesMarkedBudget
