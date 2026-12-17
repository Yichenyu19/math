import GreavesAtomicPacketProduct
import GreavesActualOrderedLimits

/-! Finite subset lifts over one and the same full label tuple.
The local Möbius relation now compares atoms in literally the same
space rather than assuming that projection commutes with a limit. -/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Topology ENNReal NNReal

namespace GreavesMertens

section TupleSplit

variable {I P X : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] [MeasurableSpace X]

abbrev Remaining (T : Finset I) := {i : I // i ∉ T}

def subsetMerge (T : Finset I) :
    ((T → X) × (Remaining T → X)) ≃ᵐ (I → X) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => X) (fun i => i ∈ T)).symm

def subsetLabelSet (T : Finset I) (z : I → P) : Finset P := T.image z

noncomputable def tupleProductWeight {J : Type*} [Fintype J] (w : P → ℝ≥0) (z : J → P) : ℝ≥0 :=
  ∏ i : J, w (z i)

noncomputable def selectedTupleWeight (w : P → ℝ≥0) (F : Finset P → ℝ)
    {J : Type*} [Fintype J] (positive : Bool) (z : J → P) : ℝ≥0 := by
  classical
  exact if Function.Injective z then tupleProductWeight w z *
    (signedWeight positive (F (Finset.univ.image z))).toNNReal else 0

noncomputable def selectedTupleAtoms (x : P → X) (w : P → ℝ≥0) (F : Finset P → ℝ)
    (T : Finset I) (positive : Bool) : FiniteMeasure (T → X) :=
  finiteAtoms Finset.univ (fun (z : T → P) => x ∘ z) (selectedTupleWeight w F positive)

noncomputable def freeTupleAtoms (x : P → X) (w : P → ℝ≥0)
    (T : Finset I) : FiniteMeasure (Remaining T → X) :=
  finiteAtoms Finset.univ (fun (z : Remaining T → P) => x ∘ z) (tupleProductWeight w)

noncomputable def fullLiftWeight (w : P → ℝ≥0) (F : Finset P → ℝ)
    (T : Finset I) (positive : Bool) (z : I → P) : ℝ≥0 := by
  classical
  exact if Set.InjOn z T then tupleProductWeight w z *
    (signedWeight positive (F (subsetLabelSet T z))).toNNReal else 0

theorem selectedTuple_set_eq_image (T : Finset I) (z : I → P) :
    (Finset.univ.image fun i : T => z i) = subsetLabelSet T z := by
  classical
  ext a
  rw [Finset.mem_image,subsetLabelSet,Finset.mem_image]
  constructor
  · rintro ⟨i,_,rfl⟩
    exact ⟨i.val,i.property,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩

theorem selectedTuple_injective_iff (T : Finset I) (z : I → P) :
    Function.Injective (fun i : T => z i) ↔ Set.InjOn z T := by
  constructor
  · intro h i hi j hj h'
    exact congrArg Subtype.val (h (show z (⟨i,hi⟩:T) = z (⟨j,hj⟩:T) from h'))
  · intro h i j hij
    exact Subtype.ext (h i.property j.property hij)

/-- Exact product factorization of a subset lift in full-tuple
coordinates, with the injectivity condition only on the selected
subpacket. Free variables may coincide, and are not discarded here. -/
theorem selected_lift_as_full_atoms (x : P → X) (w : P → ℝ≥0) (F : Finset P → ℝ)
    (T : Finset I) (positive : Bool) :
    packetLift (subsetMerge T) (selectedTupleAtoms x w F T positive) (freeTupleAtoms x w T) =
      finiteAtoms Finset.univ (fun (z : I → P) => x ∘ z) (fullLiftWeight w F T positive) := by
  classical
  unfold selectedTupleAtoms freeTupleAtoms
  rw [finiteAtoms_lift_exact]
  rw [Finset.univ_product_univ]
  unfold finiteAtoms
  let e := Equiv.piEquivPiSubtypeProd (fun i : I => i ∈ T) (fun _ => P)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro z hz
  have he_coord : (subsetMerge T) (x ∘ (e z).1,x ∘ (e z).2) = x ∘ z := by
    funext i
    simp only [subsetMerge,MeasurableEquiv.symm_apply_apply,
      MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,e,Equiv.piEquivPiSubtypeProd_apply]
    split_ifs <;> rfl
  change (selectedTupleWeight w F positive (e z).1 * tupleProductWeight w (e z).2) •
    finiteAtom (subsetMerge T (x ∘ (e z).1, x ∘ (e z).2)) =
      fullLiftWeight w F T positive z • finiteAtom (x ∘ z)
  rw [he_coord]
  have hsel : selectedTupleWeight w F positive (e z).1 * tupleProductWeight w (e z).2 =
      fullLiftWeight w F T positive z := by
    unfold selectedTupleWeight fullLiftWeight
    change (if Function.Injective (fun i : T => z i) then
      tupleProductWeight w (fun i : T => z i) *
        (signedWeight positive (F (Finset.univ.image (fun i : T => z i)))).toNNReal else 0) *
      tupleProductWeight w (fun i : Remaining T => z i) =
      (if Set.InjOn z T then tupleProductWeight w z*(signedWeight positive (F (subsetLabelSet T z))).toNNReal else 0)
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
  rw [hsel]

theorem fullLiftWeight_of_injective (w : P → ℝ≥0) (F : Finset P → ℝ)
    (T : Finset I) (positive : Bool) {z : I → P} (hz : Function.Injective z) :
    fullLiftWeight w F T positive z = tupleProductWeight w z*(signedWeight positive (F (T.image z))).toNNReal := by
  unfold fullLiftWeight subsetLabelSet
  have h : Set.InjOn z T := fun _ _ _ _ h => hz h
  rw [ite_eq_left h]

end TupleSplit

#print axioms selected_lift_as_full_atoms
#print axioms fullLiftWeight_of_injective
end GreavesMertens
