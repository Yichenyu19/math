import GreavesWindowSubsetComparison
import GreavesFreeCoordinateCollision

/-! The genuine common collision error in a window is controlled by
the norm of each selected signed ordered measure, uniformly without
any pointwise bound on its density. -/

open Finset Set Filter Real MeasureTheory
open scoped BigOperators NNReal ENNReal Topology

namespace GreavesMertens

variable {I P X : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P] [MeasurableSpace X]

theorem window_single_subset_collision_le (x : P → X) (w v : P → ℝ≥0) (F : Finset P → ℝ)
    (T : Finset I) (positive : Bool) (p₀ : P) (ε L : ℝ≥0) (hv : ∀ p, v p ≤ ε) (hL : 1 ≤ L)
    (hW : (∑ p : P, v p) ≤ L) :
    (∑ z : I → P, if Function.Injective z then 0 else windowLiftWeight w v F T positive z) ≤
       ((Fintype.card (Remaining T) : ℝ≥0) * (Fintype.card I : ℝ≥0) * ε *
         L^(Fintype.card (Remaining T))) * (selectedTupleAtoms x w F T positive).mass := by
  classical
  let e := Equiv.piEquivPiSubtypeProd (fun i : I => i ∈ T) (fun _ => P)
  let old (a : T → P) := selectedTupleWeight w F positive a
  let z' (a : T → P) (b : Remaining T → P) := e.symm (a,b)
  let key (a : T → P) (i : Remaining T) (k : I)
      (r : {j : Remaining T // j ≠ i} → P) : P :=
    if hk : k ∈ T then a ⟨k,hk⟩ else
      if hki : (⟨k,hk⟩ : Remaining T) = i then p₀ else r ⟨⟨k,hk⟩,hki⟩
  -- The self-key is arbitrary and never needed to witness a collision.
  have hB (a : T → P) (b : Remaining T → P)
      (hbad : ¬Function.Injective (z' a b)) (ho : old a ≠ 0) :
      ∃ i : Remaining T, ∃ k : I, b i = key a i k (fun j => b j) := by
    have ha : Function.Injective a := by
      by_contra hh
      exact ho (by simp [old,selectedTupleWeight,hh])
    rw [Function.Injective,not_forall] at hbad
    obtain ⟨i,hbad⟩ := hbad
    rw [not_forall] at hbad
    obtain ⟨j,hbad⟩ := hbad
    have hpair := not_imp.mp hbad
    have h' (i j : I) (hij : i ≠ j) (heq : z' a b i = z' a b j) (hi : i ∉ T) :
        ∃ i : Remaining T, ∃ k : I, b i = key a i k (fun j => b j) := by
      refine ⟨⟨i,hi⟩,j,?_⟩
      by_cases hj : j ∈ T
      · simpa [z',e,key,Equiv.piEquivPiSubtypeProd_symm_apply,hi,hj] using heq
      · have hsub : (⟨j,hj⟩ : Remaining T) ≠ ⟨i,hi⟩ :=
          fun h => hij (congrArg Subtype.val h).symm
        simpa [z',e,key,Equiv.piEquivPiSubtypeProd_symm_apply,hi,hj,hsub] using heq
    by_cases hi : i ∈ T
    · by_cases hj : j ∈ T
      · have he : a ⟨i,hi⟩ = a ⟨j,hj⟩ := by
          simpa [z',e,Equiv.piEquivPiSubtypeProd_symm_apply,hi,hj] using hpair.1
        exact (hpair.2 (congrArg Subtype.val (ha he))).elim
      · exact h' j i (fun he => hpair.2 he.symm) hpair.1.symm hj
    · exact h' i j hpair.2 hpair.1 hi
  have hreindex :
      (∑ z : I → P, if Function.Injective z then 0 else windowLiftWeight w v F T positive z) =
      ∑ a : T → P, ∑ b : Remaining T → P,
        if ¬Function.Injective (z' a b) then old a * tupleProductWeight v b else 0 := by
    let g (t : (T → P) × (Remaining T → P)) :=
      if ¬Function.Injective (z' t.1 t.2) then old t.1 * tupleProductWeight v t.2 else 0
    change _ = ∑ a, ∑ b, g (a,b)
    rw [← Fintype.sum_prod_type g]
    rw [← e.sum_comp g]
    apply Finset.sum_congr rfl
    intro z _
    unfold g z'
    rw [show e.symm ((e z).1,(e z).2) = z from e.symm_apply_apply z]
    change (if Function.Injective z then 0 else windowLiftWeight w v F T positive z) =
      if ¬Function.Injective z then windowLiftWeight w v F T positive z else 0
    by_cases hz : Function.Injective z <;> simp [hz]
  rw [hreindex,selectedTupleAtoms,finiteAtoms_mass]
  exact dependent_free_collision_union_bound old v ε L hv hL hW key
    (fun a b => ¬Function.Injective (z' a b)) hB

theorem window_total_collision_mass_le (x : P → X) (w v : P → ℝ≥0) (F : Finset P → ℝ)
    (p₀ : P) (ε L C : ℝ≥0) (hv : ∀ p, v p ≤ ε) (hL : 1 ≤ L)
    (hW : (∑ p : P, v p) ≤ L)
    (hC : ∀ (T : Finset I) positive, (selectedTupleAtoms x w F T positive).mass ≤ C) :
    (windowTupleCollisionError x w v F : FiniteMeasure (I → X)).mass ≤
      ε * (2 * (Fintype.card (Finset I) : ℝ≥0) * (Fintype.card I : ℝ≥0)^2 *
        L^(Fintype.card I) * C) := by
  classical
  let N := Fintype.card I
  let D := ε * (N : ℝ≥0)^2 * L^N * C
  have h_single (T : Finset I) (positive : Bool) :
      (∑ z : I → P, if Function.Injective z then 0 else windowLiftWeight w v F T positive z) ≤ D := by
    refine (window_single_subset_collision_le x w v F T positive p₀ ε L hv hL hW).trans ?_
    have hf : Fintype.card (Remaining T) ≤ N :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hf' : (Fintype.card (Remaining T) : ℝ≥0) ≤ (N : ℝ≥0) := by exact_mod_cast hf
    have hp := pow_le_pow_right' hL hf
    calc
      _ ≤ ((N : ℝ≥0)*(N : ℝ≥0)*ε*L^N)*C := by gcongr <;> exact hC T positive
      _ = D := by ring
  unfold windowTupleCollisionError
  rw [finiteAtoms_mass]
  have he (z : I → P) :
      (if Function.Injective z then 0 else ∑ T : Finset I,
         (windowLiftWeight w v F T true z+windowLiftWeight w v F T false z)) =
      ∑ T : Finset I, ((if Function.Injective z then 0 else windowLiftWeight w v F T true z)+
         (if Function.Injective z then 0 else windowLiftWeight w v F T false z)) := by
    split_ifs <;> simp
  simp_rw [he]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _T : Finset I, (D+D) := by
      apply Finset.sum_le_sum
      intro T _
      rw [Finset.sum_add_distrib]
      exact add_le_add (h_single T true) (h_single T false)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,D,N]; ring

#print axioms window_single_subset_collision_le
#print axioms window_total_collision_mass_le
end GreavesMertens
