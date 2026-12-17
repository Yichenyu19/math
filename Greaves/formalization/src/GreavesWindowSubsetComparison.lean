import GreavesSubsetMobiusComparison

/-!
Open-window subset comparisons with different background weights.
Actual selected packet measures are unchanged; only freely added
coordinates are truncated to the fixed window. This avoids global
bounds on the divergent sum of small prime reciprocal weights.
-/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Topology ENNReal NNReal

namespace GreavesMertens

variable {I P X : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] [MeasurableSpace X]

noncomputable def windowLiftWeight (w v : P → ℝ≥0) (F : Finset P → ℝ) (T : Finset I)
    (positive : Bool) (z : I → P) : ℝ≥0 :=
  selectedTupleWeight w F positive (fun i : T => z i) *
    tupleProductWeight v (fun i : Remaining T => z i)

noncomputable def windowSubsetSignedLift (x : P → X) (w v : P → ℝ≥0) (F : Finset P → ℝ)
    (positive : Bool) (T : Finset I) : FiniteMeasure (I → X) :=
  packetLift (subsetMerge T) (selectedTupleAtoms x w F T positive) (freeTupleAtoms x v T)

theorem window_subset_lift_as_atoms (x : P → X) (w v : P → ℝ≥0) (F : Finset P → ℝ)
    (T : Finset I) (positive : Bool) :
    windowSubsetSignedLift x w v F positive T =
      finiteAtoms Finset.univ (fun (z : I → P) => x ∘ z) (windowLiftWeight w v F T positive) := by
  classical
  unfold windowSubsetSignedLift selectedTupleAtoms freeTupleAtoms
  rw [finiteAtoms_lift_exact,Finset.univ_product_univ]
  unfold finiteAtoms
  let e := Equiv.piEquivPiSubtypeProd (fun i : I => i ∈ T) (fun _ => P)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  change windowLiftWeight w v F T positive z •
    finiteAtom (subsetMerge T (x ∘ (e z).1, x ∘ (e z).2)) = _
  congr 3
  funext i
  simp only [subsetMerge,MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,e,Equiv.piEquivPiSubtypeProd_apply]
  split_ifs <;> rfl

theorem windowLiftWeight_eq_on (w v : P → ℝ≥0) (F : Finset P → ℝ) (T : Finset I)
    (positive : Bool) (z : I → P) (hlocal : ∀ i, v (z i) = w (z i)) :
    windowLiftWeight w v F T positive z = fullLiftWeight w F T positive z := by
  classical
  unfold windowLiftWeight selectedTupleWeight fullLiftWeight
  have hv : tupleProductWeight v (fun i : Remaining T => z i) =
      tupleProductWeight w (fun i : Remaining T => z i) := by
    unfold tupleProductWeight
    exact Finset.prod_congr rfl fun i _ => hlocal i
  rw [hv]
  by_cases hi : Set.InjOn z T
  · have hi' := (selectedTuple_injective_iff T z).mpr hi
    rw [if_pos hi,if_pos hi',selectedTuple_set_eq_image]
    have h := Fintype.prod_subtype_mul_prod_subtype (fun i : I => i ∈ T) (fun i => w (z i))
    have h' : tupleProductWeight w (fun i : T => z i)*tupleProductWeight w (fun i : Remaining T => z i) =
        tupleProductWeight w z := by
      unfold tupleProductWeight
      convert h using 1 <;> congr <;> exact Subsingleton.elim _ _
    rw [← h']
    ring
  · have hi' := mt (selectedTuple_injective_iff T z).mp hi
    rw [if_neg hi,if_neg hi',zero_mul]

noncomputable def windowTupleCollisionError (x : P → X) (w v : P → ℝ≥0) (F : Finset P → ℝ) :
    FiniteMeasure (I → X) := by
  classical
  exact finiteAtoms Finset.univ (fun (z : I → P) => x ∘ z)
    (fun z => if Function.Injective z then 0 else
      ∑ T : Finset I, (windowLiftWeight w v F T true z + windowLiftWeight w v F T false z))

theorem window_actual_local_mobius_comparison (x : P → X) (w v : P → ℝ≥0) (F : Finset P → ℝ)
    {G : Set (I → X)} (hG : MeasurableSet G) (hwv : ∀ z : I → P, (x ∘ z) ∈ G → ∀ i, v (z i) = w (z i))
    (hidentity : ∀ z : I → P, (x ∘ z) ∈ G → Function.Injective z →
      (∑ T : Finset I, (-1:ℝ)^(Fintype.card I-T.card)*F (T.image z)) = 0) :
    let P₀ := alternatingPositive Finset.univ subsetMobiusParity
      (windowSubsetSignedLift x w v F true) (windowSubsetSignedLift x w v F false)
    let N₀ := alternatingNegative Finset.univ subsetMobiusParity
      (windowSubsetSignedLift x w v F true) (windowSubsetSignedLift x w v F false)
    let E := (windowTupleCollisionError x w v F : FiniteMeasure (I → X))
    (P₀ : Measure (I → X)).restrict G ≤ ((N₀+E : FiniteMeasure (I → X)) : Measure (I → X)).restrict G ∧
    (N₀ : Measure (I → X)).restrict G ≤ ((P₀+E : FiniteMeasure (I → X)) : Measure (I → X)).restrict G := by
  classical
  unfold windowTupleCollisionError
  have hl (positive : Bool) :
      windowSubsetSignedLift x w v F positive =
        fun T => finiteAtoms Finset.univ (fun (z : I → P) => x ∘ z) (windowLiftWeight w v F T positive) :=
    funext (fun T => window_subset_lift_as_atoms x w v F T positive)
  rw [hl true,hl false]
  apply atomic_mobius_local_error (Good:=Function.Injective) _ _ _ _ _ _ hG
  intro z hz hgz hinj
  simp_rw [windowLiftWeight_eq_on w v F _ _ z (hwv z hgz),
    fullLiftWeight_of_injective w F _ _ hinj,NNReal.coe_mul,← mul_sub,
    signedWeight_toNNReal_diff,subsetMobiusParity_to_real]
  simp_rw [mul_left_comm ((-1:ℝ) ^ _) (↑(tupleProductWeight w z) : ℝ) _]
  rw [← Finset.mul_sum,hidentity z hgz hinj,mul_zero]

#print axioms window_subset_lift_as_atoms
#print axioms windowLiftWeight_eq_on
#print axioms window_actual_local_mobius_comparison
end GreavesMertens
