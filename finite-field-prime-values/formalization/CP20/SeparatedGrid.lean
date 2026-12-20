import CP20.CoefficientPatch
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Arbitrarily large unit-separated grids
-/
noncomputable section
open Finset
namespace CP20.Tate
variable {K F : Type} [NormedField K] [Field F] [Fintype F]

theorem finite_unit (f : F →+* K) (x : F) (hx : x ≠ 0) : ‖f x‖ = 1 := by
  have hn := Fintype.one_lt_card (α:=F)
  have hp : Fintype.card F-1 ≠ 0 := by omega
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) hp,← norm_pow,
    ← map_pow,FiniteField.pow_card_sub_one_eq_one _ hx,map_one,norm_one]

theorem separated_grid (K : Type) [NormedField K] [IsAlgClosed K] [CharP K 2] (n : ℕ) :
    ∃ S : Finset K, n < S.card ∧ (∀ x ∈ S, ‖x‖ ≤ 1) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖x-y‖ = 1 := by
  classical
  let := ZMod.algebra K 2
  let F := GaloisField 2 (n+1)
  let : Fintype F := Fintype.ofFinite F
  let f : F →+* K := (IsAlgClosed.lift (R:=ZMod 2) (S:=F) (M:=K)).toRingHom
  refine ⟨univ.image f,?_,?_,?_⟩
  · rw [card_image_of_injective _ f.injective,card_univ,← Nat.card_eq_fintype_card,
      GaloisField.card 2 _ (Nat.succ_ne_zero _)]
    exact Nat.lt_succ_self n |>.trans Nat.lt_two_pow_self
  · intro x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    by_cases h : a = 0
    · simp [h]
    exact (finite_unit f _ h).le
  intro x hx y hy hne
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  rw [← map_sub]
  exact finite_unit f _ (sub_ne_zero.mpr (fun h => hne (congrArg f h)))

end CP20.Tate
