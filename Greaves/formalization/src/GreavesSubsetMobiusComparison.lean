import GreavesSubsetCoordinateLift
import GreavesDiscreteMobiusLift

/-! Exact local signed Möbius comparisons on the actual subset lifts.
The finite error measure charges repetitions instead of dividing by a
possibly positive mass that does not tend to zero. -/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Topology ENNReal NNReal

namespace GreavesMertens

theorem signedWeight_toNNReal_diff (r : ℝ) :
    ((signedWeight true r).toNNReal : ℝ) - ((signedWeight false r).toNNReal : ℝ) = r := by
  rw [Real.coe_toNNReal _ (signedWeight_bounds _ _).1,Real.coe_toNNReal _ (signedWeight_bounds _ _).1]
  by_cases h : 0 ≤ r
  · simp [signedWeight,posPart,negPart,max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  · have hh : r ≤ 0 := le_of_not_ge h
    simp [signedWeight,posPart,negPart,max_eq_right hh,max_eq_left (neg_nonneg.mpr hh)]

noncomputable def subsetMobiusParity {I : Type*} [Fintype I] (T : Finset I) : Bool := by
  classical
  exact decide (Even (Fintype.card I-T.card))

theorem subsetMobiusParity_to_real {I : Type*} [Fintype I] (T : Finset I) :
    (if subsetMobiusParity T then (1:ℝ) else -1) = (-1:ℝ)^(Fintype.card I-T.card) := by
  classical
  rw [neg_one_pow_eq_ite]
  simp [subsetMobiusParity]

variable {I P X : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] [MeasurableSpace X]

noncomputable def localTupleCollisionError (x : P → X) (w : P → ℝ≥0) (F : Finset P → ℝ) :
    FiniteMeasure (I → X) := by
  classical
  exact finiteAtoms Finset.univ (fun (z : I → P) => x ∘ z)
    (fun z => if Function.Injective z then 0 else
      ∑ T : Finset I, (fullLiftWeight w F T true z + fullLiftWeight w F T false z))

noncomputable def localSubsetSignedLift (x : P → X) (w : P → ℝ≥0) (F : Finset P → ℝ)
    (positive : Bool) (T : Finset I) : FiniteMeasure (I → X) :=
  packetLift (subsetMerge T) (selectedTupleAtoms x w F T positive) (freeTupleAtoms x w T)

theorem actual_local_subset_mobius_comparison (x : P → X) (w : P → ℝ≥0) (F : Finset P → ℝ)
    {G : Set (I → X)} (hG : MeasurableSet G)
    (hidentity : ∀ z : I → P, (x ∘ z) ∈ G → Function.Injective z →
      (∑ T : Finset I, (-1:ℝ)^(Fintype.card I-T.card)*F (T.image z)) = 0) :
    let P₀ := alternatingPositive Finset.univ subsetMobiusParity
      (localSubsetSignedLift x w F true) (localSubsetSignedLift x w F false)
    let N₀ := alternatingNegative Finset.univ subsetMobiusParity
      (localSubsetSignedLift x w F true) (localSubsetSignedLift x w F false)
    let E := (localTupleCollisionError x w F : FiniteMeasure (I → X))
    (P₀ : Measure (I → X)).restrict G ≤ ((N₀+E : FiniteMeasure (I → X)) : Measure (I → X)).restrict G ∧
    (N₀ : Measure (I → X)).restrict G ≤ ((P₀+E : FiniteMeasure (I → X)) : Measure (I → X)).restrict G := by
  classical
  unfold localTupleCollisionError localSubsetSignedLift
  simp_rw [selected_lift_as_full_atoms]
  apply atomic_mobius_local_error (Good:=Function.Injective) _ _ _ _ _ _ hG
  intro z hz hgz hinj
  simp_rw [fullLiftWeight_of_injective w F _ _ hinj,NNReal.coe_mul,← mul_sub,
    signedWeight_toNNReal_diff,subsetMobiusParity_to_real]
  simp_rw [mul_left_comm ((-1:ℝ) ^ _) (↑(tupleProductWeight w z) : ℝ) _]
  rw [← Finset.mul_sum,hidentity z hgz hinj,mul_zero]

#print axioms actual_local_subset_mobius_comparison
end GreavesMertens
