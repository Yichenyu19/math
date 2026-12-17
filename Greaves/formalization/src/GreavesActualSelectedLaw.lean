import GreavesActualTupleEnumeration
import GreavesWindowSubsetComparison

/-! The selected atom factors are exactly coordinate reindexings of
the actual ordered packet measures, not a second measure extracted
independently on the overlap. -/

open Finset Set Filter Real MeasureTheory
open scoped BigOperators NNReal ENNReal Topology

namespace GreavesMertens

noncomputable def primeSubtypeCoeff (S : Finset ℕ) (F : Finset ℕ → ℝ) (T : Finset S) : ℝ :=
  F (T.image Subtype.val)

theorem orderedPacket_as_all_tuples (S : Finset ℕ) (x w : ℕ → ℝ) (k : ℕ)
    (F : Finset ℕ → ℝ) (positive : Bool) (hw : ∀ p ∈ S, 0 ≤ w p) :
    orderedPacketPositiveMeasure S x k (fun T => packetWeight w T*signedWeight positive (F T)) =
      finiteAtoms Finset.univ (fun (z : Fin k → S) => x ∘ Subtype.val ∘ z)
        (selectedTupleWeight (fun p : S => (w p.val).toNNReal) (primeSubtypeCoeff S F) positive) := by
  classical
  rw [orderedPacket_as_injective_tuples]
  unfold finiteAtoms
  let f (z : Fin k → S) :=
    (packetWeight w (tuplePrimeSet z)*signedWeight positive (F (tuplePrimeSet z))).toNNReal •
      finiteAtom (fun i => x ((z i).val))
  change (∑ z ∈ @Finset.univ {z : Fin k → S // Function.Injective z} (Fintype.ofFinite _), f z.val) = _
  have hf : Fintype.ofFinite {z : Fin k → S // Function.Injective z} =
      (inferInstance : Fintype {z : Fin k → S // Function.Injective z}) := Subsingleton.elim _ _
  rw [hf]
  rw [← Finset.subtype_univ Function.Injective,Finset.sum_subtype_eq_sum_filter]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hj : Function.Injective z
  · rw [if_pos hj]
    unfold f selectedTupleWeight
    rw [if_pos hj]
    congr 1
    have hImg : (Finset.univ.image z).image Subtype.val = tuplePrimeSet z := by
      rw [Finset.image_image]; rfl
    unfold primeSubtypeCoeff
    rw [hImg]
    apply NNReal.eq
    have hnon : 0 ≤ packetWeight w (tuplePrimeSet z) := by
      unfold packetWeight
      apply Finset.prod_nonneg
      intro p hp
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
      exact hw _ (z i).property
    rw [Real.coe_toNNReal _ (mul_nonneg hnon (signedWeight_bounds positive (F (tuplePrimeSet z))).1)]
    rw [NNReal.coe_mul]
    have hprod : (tupleProductWeight (fun p : S => (w p.val).toNNReal) z : ℝ) =
        packetWeight w (tuplePrimeSet z) := by
      unfold tupleProductWeight packetWeight tuplePrimeSet
      rw [Finset.prod_image]
      · push_cast
        apply Finset.prod_congr rfl
        intro i _
        exact Real.coe_toNNReal _ (hw _ (z i).property)
      · intro i _ j _ h
        exact hj (Subtype.ext h)
    rw [hprod,Real.coe_toNNReal _ (signedWeight_bounds positive (F (tuplePrimeSet z))).1]
  · rw [if_neg hj]
    simp [selectedTupleWeight,hj]

theorem orderedPacket_coordinate_reindex {I : Type*} [Fintype I] [LinearOrder I]
    (T : Finset I) (S : Finset ℕ) (x w : ℕ → ℝ) (F : Finset ℕ → ℝ) (positive : Bool)
    (hw : ∀ p ∈ S, 0 ≤ w p) :
    selectedTupleAtoms (x ∘ Subtype.val) (fun p : S => (w p.val).toNNReal) (primeSubtypeCoeff S F) T positive =
      (orderedPacketPositiveMeasure S x T.card
        (fun P => packetWeight w P * signedWeight positive (F P))).map
          (MeasurableEquiv.piCongrLeft (fun _ : T => ℝ) (T.orderIsoOfFin rfl).toEquiv) := by
  classical
  let e := (T.orderIsoOfFin rfl).toEquiv
  let eR := MeasurableEquiv.piCongrLeft (fun _ : T => ℝ) e
  let eP := e.piCongrLeft (fun _ : T => S)
  have hc (z : Fin T.card → S) :
      eR (fun i => x (z i).val) = fun i => x (eP z i).val := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [MeasurableEquiv.piCongrLeft_apply_apply,Equiv.piCongrLeft_apply_apply]
  have hw' (z : Fin T.card → S) :
      selectedTupleWeight (fun p : S => (w p.val).toNNReal) (primeSubtypeCoeff S F) positive z =
      selectedTupleWeight (fun p : S => (w p.val).toNNReal) (primeSubtypeCoeff S F) positive (eP z) := by
    have he (i : Fin T.card) : eP z (e i) = z i := Equiv.piCongrLeft_apply_apply _ _ _ _
    have hi : Function.Injective z ↔ Function.Injective (eP z) := by
      constructor
      · intro hz i j h
        obtain ⟨i,rfl⟩ := e.surjective i
        obtain ⟨j,rfl⟩ := e.surjective j
        exact congrArg e (hz (by simpa only [he] using h))
      · intro hz i j h
        exact e.injective (hz (by simpa only [he] using h : eP z (e i) = eP z (e j)))
    unfold selectedTupleWeight
    by_cases hz : Function.Injective z
    · rw [if_pos hz,if_pos (hi.mp hz)]
      have hp : tupleProductWeight (fun p : S => (w p.val).toNNReal) z =
          tupleProductWeight (fun p : S => (w p.val).toNNReal) (eP z) := by
        unfold tupleProductWeight
        rw [← e.prod_comp (fun i => (w (eP z i).val).toNNReal)]
        simp_rw [he]
      have ht : Finset.univ.image z = Finset.univ.image (eP z) := by
        ext q
        simp only [Finset.mem_image,Finset.mem_univ,true_and]
        constructor
        · rintro ⟨i,rfl⟩
          exact ⟨e i,he i⟩
        · rintro ⟨i,rfl⟩
          obtain ⟨j,rfl⟩ := e.surjective i
          exact ⟨j,(he j).symm⟩
      rw [hp,ht]
    · rw [if_neg hz,if_neg (mt hi.mpr hz)]
  change _ = (orderedPacketPositiveMeasure S x T.card
      (fun P => packetWeight w P * signedWeight positive (F P))).map eR
  rw [orderedPacket_as_all_tuples S x w T.card F positive hw,finiteAtoms_map _ _ _ _ eR.measurable]
  unfold selectedTupleAtoms finiteAtoms
  let f (z : T → S) := selectedTupleWeight (fun p : S => (w p.val).toNNReal)
    (primeSubtypeCoeff S F) positive z • finiteAtom (fun i => x (z i).val)
  change (∑ z, f z) = _
  rw [← eP.sum_comp f]
  apply Finset.sum_congr rfl
  intro z _
  unfold f
  rw [← hw' z]
  simp only [Function.comp_apply, ← hc z]
  rfl

#print axioms orderedPacket_as_all_tuples
#print axioms orderedPacket_coordinate_reindex
end GreavesMertens
