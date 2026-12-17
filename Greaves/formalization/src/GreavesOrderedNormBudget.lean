import GreavesActualRetainedBudget

open Set Finset Filter MeasureTheory GreavesQuadratic GreavesSecondOrder GreavesMarkedBudget GreavesSupport
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace GreavesMertens

private def weightedSmallOrder (P : Kernel) (n : ℕ) : ℝ≥0∞ :=
  (n.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ z, (ENNReal.ofReal (P n z) * ∏ i, ENNReal.ofReal (z i)⁻¹)
      ∂tupleMeasure correctionBase n

private lemma weightedSmallOrder_zero (P : Kernel) :
    weightedSmallOrder P 0 = ENNReal.ofReal (P 0 Fin.elim0) := by
  unfold weightedSmallOrder
  have heq (z : Fin 0 → ℝ) : P 0 z = P 0 Fin.elim0 :=
    congrArg (P 0) (Subsingleton.elim _ _)
  simp_rw [heq, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  simp [Measure.pi_empty_univ]

private lemma weightedSmallOrder_one (P : Kernel) (hP : Measurable (P 1)) :
    weightedSmallOrder P 1 =
      ∫⁻ x, ENNReal.ofReal (kernelSingleton P x) * ENNReal.ofReal x⁻¹ ∂correctionBase := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hmp : MeasurePreserving e.symm correctionBase (tupleMeasure correctionBase 1) :=
    (measurePreserving_piUnique (fun _ : Fin 1 => correctionBase)).symm
  have ht : Measurable (fun z : Fin 1 → ℝ =>
      ENNReal.ofReal (P 1 z) * ∏ i, ENNReal.ofReal (z i)⁻¹) :=
    hP.ennreal_ofReal.mul (by fun_prop)
  have hEq (x : ℝ) : e.symm x = fun _ => x := by funext i; fin_cases i; rfl
  unfold weightedSmallOrder
  rw [← hmp.lintegral_comp ht]
  simp [hEq, kernelSingleton]

theorem low_order_mass_le_smallPacketMass (P : Kernel) (hP : Measurable (P 1)) :
    ENNReal.ofReal (P 0 Fin.elim0) +
      (∫⁻ x, ENNReal.ofReal (kernelSingleton P x) * ENNReal.ofReal x⁻¹ ∂correctionBase)
      ≤ smallPacketMass P := by
  have hT := ENNReal.sum_le_tsum (s := ({0,1} : Finset ℕ)) (f := weightedSmallOrder P)
  rw [sum_insert (by simp : 0 ∉ ({1} : Finset ℕ)), sum_singleton,
    weightedSmallOrder_zero, weightedSmallOrder_one P hP] at hT
  exact hT

theorem orderedDefectLimits_rn_budget_of_low_order {s : ActualR36DefectSequence}
    (L : OrderedDefectLimits s)
    (hNorm : (1/2 : ℝ≥0∞) ≤ ENNReal.ofReal (L.u true 0 Fin.elim0) +
      (∫⁻ x, ENNReal.ofReal (kernelSingleton (L.u true) x) * ENNReal.ofReal x⁻¹ ∂correctionBase)) :
    smallPacketMass (L.u true) < ∞ ∧
      smallPacketMass (L.u false) + jointCorrectionCost (L.v true) ≤ smallPacketMass (L.u true) :=
  orderedDefectLimits_rn_budget_of_retention L
    (hNorm.trans (low_order_mass_le_smallPacketMass (L.u true) (L.u_measurable true 1)))

#print axioms low_order_mass_le_smallPacketMass
#print axioms orderedDefectLimits_rn_budget_of_low_order

end GreavesMertens

#print axioms GreavesMertens.weightedSmallOrder_zero

#print axioms GreavesMertens.weightedSmallOrder_one
