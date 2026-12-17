import GreavesMajorantDominates
import GreavesMarkerCost
import GreavesPreBalanceToScale

open Filter MeasureTheory GreavesSecondOrder GreavesMarkedBudget GreavesSupport Set
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

theorem cutIntegral_singleton {D : Kernel} (hmD : ∀ n, Measurable (D n)) (L : ℝ) :
    cutIntegral D L 1 = ∫⁻ x, ENNReal.ofReal (kernelSingleton D x) *
      ENNReal.ofReal x⁻¹ ∂cutoffAxis L := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hem : MeasurePreserving e.symm (cutoffAxis L) (tupleMeasure (cutoffAxis L) 1) :=
    (measurePreserving_piUnique (fun _ : Fin 1 => cutoffAxis L)).symm
  have hg : Measurable (fun z : Fin 1 → ℝ => ennKernel D 1 z * ∏ j, ENNReal.ofReal (z j)⁻¹) :=
    (hmD 1).ennreal_ofReal.mul (by fun_prop)
  unfold cutIntegral
  rw [← hem.lintegral_comp hg]
  apply lintegral_congr
  intro x
  have he : e.symm x = fun _ => x := by funext i; fin_cases i; rfl
  simp only [he, Fin.prod_univ_one]
  rfl

theorem positiveHead_finite {D : Kernel} {r : ℝ}
    (hmD : ∀ n, Measurable (D n)) (hr : 0 < r)
    (hfD : cutoffCost (1/2) D < ∞) : headMoment (positiveHead D r) (1/2) < ∞ := by
  have hc : cutIntegral D (1/2) 1 < ∞ := by
    rw [cutoffCost_as_packet_integrals] at hfD
    apply lt_of_le_of_lt _ hfD
    change _ ≤ ∑' n, (↑(n.factorial):ℝ≥0∞)⁻¹ * cutIntegral D (1/2) n
    simpa using (ENNReal.le_tsum (f := fun n =>
      (↑(n.factorial):ℝ≥0∞)⁻¹ * cutIntegral D (1/2) n) 1)
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top
    (ENNReal.ofReal_lt_top (r := r⁻¹)) hc)
  rw [cutIntegral_singleton hmD, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  dsimp only
  rw [← mul_assoc]
  apply mul_le_mul_left
  unfold positiveHead
  split_ifs with h
  · rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (inv_nonneg.mpr hr.le)]
    by_cases hh : kernelSingleton D x ≤ 0
    · rw [max_eq_right hh, ENNReal.ofReal_of_nonpos hh]
      simp
    · rw [max_eq_left (le_of_not_ge hh)]
  · simp

theorem linearKernel_cost_le {F G : Kernel} {a : ℝ} (L : ℝ) (ha : 0 ≤ a)
    (hm : ∀ n, Measurable (F n)) :
    cutoffCost L (linearKernel F G a) ≤ ENNReal.ofReal a * cutoffCost L F + cutoffCost L G := by
  simp only [cutoffCost_as_packet_integrals, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [mul_left_comm (ENNReal.ofReal a), ← mul_add]
  apply mul_le_mul_right
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm' : Measurable (fun z : Fin n → ℝ => ENNReal.ofReal a *
      (ennKernel F n z * ∏ i, ENNReal.ofReal (z i)⁻¹)) :=
    measurable_const.mul ((hm n).ennreal_ofReal.mul (by fun_prop))
  rw [← lintegral_add_left hm']
  apply lintegral_mono
  intro z
  dsimp only
  rw [← mul_assoc, ← add_mul]
  apply mul_le_mul_left
  unfold ennKernel linearKernel
  rw [← ENNReal.ofReal_mul ha]
  exact ENNReal.ofReal_add_le

theorem majorant_finite {D F : Kernel} {r : ℝ}
    (hmD : ∀ n, Measurable (D n)) (hmF : ∀ n, Measurable (F n)) (hr : 0 < r)
    (hnF : positiveNonneg F) (hfD : cutoffCost (1/2) D < ∞)
    (hfF : cutoffCost (1/2) F < ∞) : cutoffCost (1/2) (majorant D F r) < ∞ := by
  refine lt_of_le_of_lt (linearKernel_cost_le _
    (div_nonneg (le_max_right _ _) hr.le) hmF) ?_
  rw [marker_cost hmF (positiveHead_measurable hmD _) hnF (positiveHead_nonneg D hr)]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfF,
    ENNReal.mul_lt_top (positiveHead_finite hmD hr hfD) hfF⟩

theorem subtract_finite {D H : Kernel} (hmH : ∀ n, Measurable (H n))
    (hfH : cutoffCost (1/2) H < ∞) (hfD : cutoffCost (1/2) (negKernel D) < ∞) :
    cutoffCost (1/2) (subtractKernel H D) < ∞ := by
  have he : subtractKernel H D = linearKernel H (negKernel D) 1 := by
    funext n z
    simp only [linearKernel,negKernel,subtractKernel,one_mul,sub_eq_add_neg]
  rw [he]
  exact lt_of_le_of_lt (linearKernel_cost_le _ zero_le_one hmH)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfH,hfD⟩)

#print axioms cutIntegral_singleton
#print axioms positiveHead_finite
#print axioms linearKernel_cost_le
#print axioms majorant_finite
#print axioms subtract_finite
end GreavesQuadratic
