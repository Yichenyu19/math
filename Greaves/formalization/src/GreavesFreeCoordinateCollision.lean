import GreavesSubsetCoordinateLift
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A collision restricted to a free coordinate costs its largest atom.
No bound on pointwise values of the old signed density is required. -/

open Finset Set Real
open scoped BigOperators NNReal

namespace GreavesMertens

theorem sum_tupleProductWeight {J P : Type*} [Fintype J] [Fintype P] [DecidableEq J]
    (w : P → ℝ≥0) :
    (∑ z : J → P, tupleProductWeight w z) = (∑ p : P, w p)^(Fintype.card J) := by
  unfold tupleProductWeight
  rw [← Fintype.prod_sum]
  simp

theorem tupleProductWeight_splitAt {J P : Type*} [Fintype J] [DecidableEq J]
    (w : P → ℝ≥0) (i : J) (z : J → P) :
    tupleProductWeight w z =
      w (z i) * tupleProductWeight w (fun j : {j : J // j ≠ i} => z j) := by
  unfold tupleProductWeight
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : J => j = i)]
  congr 1
  have hh := Fintype.prod_subsingleton (fun j : {j : J // j=i} => w (z j)) ⟨i,rfl⟩
  first | exact hh | (convert hh using 1 <;> congr <;> exact Subsingleton.elim _ _)

theorem free_coordinate_hyperplane_mass {J P : Type*} [Fintype J] [Fintype P]
    [DecidableEq J] [DecidableEq P] (i : J) (w : P → ℝ≥0) (ε : ℝ≥0) (hw : ∀ p, w p ≤ ε)
    (key : ({j : J // j ≠ i} → P) → P) :
    (∑ z : J → P, if z i = key (fun j => z j) then tupleProductWeight w z else 0) ≤
      ε * (∑ p : P, w p)^(Fintype.card {j : J // j ≠ i}) := by
  classical
  let e := Equiv.funSplitAt i P
  have hf (z : J → P) :
      (if z i = key (fun j => z j) then tupleProductWeight w z else 0) =
      (fun a : P × ({j : J // j ≠ i} → P) =>
        if a.1=key a.2 then w a.1 * tupleProductWeight w a.2 else 0) (e z) := by
    rw [tupleProductWeight_splitAt w i z]
    rfl
  let g (a : P × ({j : J // j ≠ i} → P)) :=
    if a.1 = key a.2 then w a.1 * tupleProductWeight w a.2 else 0
  simp_rw [hf]
  change (∑ z, g (e z)) ≤ _
  rw [e.sum_comp g,Fintype.sum_prod_type,Finset.sum_comm]
  unfold g
  conv_lhs =>
    arg 2
    intro b
    change (∑ x : P, if x = key b then w x * tupleProductWeight w b else 0)
    simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← sum_tupleProductWeight,Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hw (key b)) (zero_le)

theorem dependent_free_collision_union_bound {A J K P : Type*} [Fintype A] [Fintype J] [Fintype K]
    [Fintype P] [DecidableEq J] [DecidableEq P] (old : A → ℝ≥0) (w : P → ℝ≥0)
    (ε L : ℝ≥0) (hw : ∀ p, w p ≤ ε) (hL : 1 ≤ L)
    (hW : (∑ p : P, w p) ≤ L)
    (key : (a : A) → (i : J) → K → ({j : J // j ≠ i} → P) → P)
    (bad : A → (J → P) → Prop) [∀ a z, Decidable (bad a z)]
    (hbad : ∀ a z, bad a z → old a ≠ 0 → ∃ i : J, ∃ k : K, z i = key a i k (fun j => z j)) :
    (∑ a : A, ∑ z : J → P, if bad a z then old a * tupleProductWeight w z else 0) ≤
       ((Fintype.card J : ℝ≥0) * (Fintype.card K : ℝ≥0) * ε * L^(Fintype.card J))
       * ∑ a : A, old a := by
  classical
  have hdiag (a : A) (i : J) (k : K) :
      (∑ z : J → P, if z i = key a i k (fun j => z j) then tupleProductWeight w z else 0)
        ≤ ε * L^(Fintype.card J) := by
    refine (free_coordinate_hyperplane_mass i w ε hw (key a i k)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (zero_le)
    have hcard : Fintype.card {j : J // j ≠ i} ≤ Fintype.card J :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    exact (pow_le_pow_left' hW _).trans (pow_le_pow_right' hL hcard)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  calc
    _ ≤ ∑ z : J → P, old a * ∑ i : J, ∑ k : K,
        if z i = key a i k (fun j => z j) then tupleProductWeight w z else 0 := by
      apply Finset.sum_le_sum
      intro z _
      split_ifs with hh
      · by_cases ho : old a = 0
        · simp [ho]
        obtain ⟨i,k,hik⟩ := hbad a z hh ho
        apply mul_le_mul_of_nonneg_left _ (zero_le)
        have hk : (if z i = key a i k (fun j => z j) then tupleProductWeight w z else 0)
          ≤ ∑ k' : K, if z i = key a i k' (fun j => z j) then tupleProductWeight w z else 0 :=
          Finset.single_le_sum (f := fun k' => if z i = key a i k' (fun j => z j) then tupleProductWeight w z else 0) (fun _ _ => zero_le) (Finset.mem_univ k)
        rw [if_pos hik] at hk
        exact hk.trans (Finset.single_le_sum (f := fun i' => ∑ k' : K, if z i' = key a i' k' (fun j => z j) then tupleProductWeight w z else 0) (fun _ _ => zero_le) (Finset.mem_univ i))
      · exact zero_le
    _ = old a * ∑ i : J, ∑ k : K, ∑ z : J → P,
        if z i = key a i k (fun j => z j) then tupleProductWeight w z else 0 := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ old a * ∑ _i : J, ∑ _k : K, ε * L^(Fintype.card J) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hdiag a i k) (zero_le)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring

#print axioms dependent_free_collision_union_bound
#print axioms sum_tupleProductWeight
#print axioms tupleProductWeight_splitAt
#print axioms free_coordinate_hyperplane_mass
end GreavesMertens
