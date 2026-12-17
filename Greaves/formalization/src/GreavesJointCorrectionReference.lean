import GreavesJointCorrectionMeasure
import GreavesR36References

open MeasureTheory Set Filter GreavesSecondOrder GreavesMarkedBudget GreavesQuadratic
open scoped ENNReal BigOperators
namespace GreavesMertens
noncomputable section

theorem smallPrimeReference_eq_correctionWeightedAtom :
    smallPrimeReference = correctionWeightedAtom := by
  unfold smallPrimeReference correctionWeightedAtom correctionAtomWeight
  simp [correctionBase,openWindowBase,one_div]

theorem markPrimeReference_eq_correctionWeightedBase :
    markPrimeReference = correctionWeightedBase := by
  unfold markPrimeReference correctionWeightedBase correctionScaleWeight
  simp [correctionBase,openWindowBase,one_div]

theorem orderedCorrectionReference_eq_correctionWeightedJoint (n : ℕ) :
    orderedCorrectionReference n = correctionWeightedJoint n := by
  unfold orderedCorrectionReference orderedSmallReference
  rw [markPrimeReference_eq_correctionWeightedBase,smallPrimeReference_eq_correctionWeightedAtom]

theorem jointCorrectionCost_orderedReference {C : ℝ → Kernel}
    (hm : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ) => C p.1 n p.2)) :
    jointCorrectionCost C = ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ p, ENNReal.ofReal (C p.1 n p.2) ∂orderedCorrectionReference n := by
  simp_rw [orderedCorrectionReference_eq_correctionWeightedJoint]
  exact jointCorrectionCost_weighted_measure hm

theorem correction_ae_of_orderedReference {n : ℕ} {p : (ℝ × (Fin n → ℝ)) → Prop}
    (h : ∀ᵐ z ∂orderedCorrectionReference n, p z) :
    ∀ᵐ z ∂correctionBase.prod (correctionTuple n), p z := by
  rw [orderedCorrectionReference_eq_correctionWeightedJoint] at h
  exact ae_iff.mpr (correction_joint_absolutelyContinuous n (ae_iff.mp h))

theorem orderedReference_ae_of_correction {n : ℕ} {p : (ℝ × (Fin n → ℝ)) → Prop}
    (h : ∀ᵐ z ∂correctionBase.prod (correctionTuple n), p z) :
    ∀ᵐ z ∂orderedCorrectionReference n, p z := by
  rw [orderedCorrectionReference_eq_correctionWeightedJoint]
  exact ae_iff.mpr (correction_weighted_absolutelyContinuous n (ae_iff.mp h))

#print axioms smallPrimeReference_eq_correctionWeightedAtom
#print axioms markPrimeReference_eq_correctionWeightedBase
#print axioms orderedCorrectionReference_eq_correctionWeightedJoint
#print axioms jointCorrectionCost_orderedReference
#print axioms correction_ae_of_orderedReference
#print axioms orderedReference_ae_of_correction
end
end GreavesMertens
