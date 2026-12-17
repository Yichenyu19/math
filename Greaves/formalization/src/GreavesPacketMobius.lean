import GreavesSecondOrder

/-! Möbius inversion on occurrence subsets, rather than on the
multiset of values modulo equality. -/
namespace GreavesSecondOrder
open Finset
open scoped BigOperators

noncomputable def packetMobius {ι : Type*} [DecidableEq ι]
    (C : Finset ι → ℝ) (T : Finset ι) : ℝ :=
  ∑ S ∈ T.powerset, (-1:ℝ)^(T.card-S.card) * C S

/-- Pair the subsets with and without the newly marked label. -/
theorem packetMobius_insert {ι : Type*} [DecidableEq ι]
    (C : Finset ι → ℝ) {T : Finset ι} {a : ι} (ha : a ∉ T) :
    packetMobius C (insert a T) =
      packetMobius (fun S => C (insert a S)) T - packetMobius C T := by
  unfold packetMobius
  rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha]
  have hMinus :
      (∑ S ∈ T.powerset, (-1:ℝ)^(T.card+1-S.card)*C S) =
        -(∑ S ∈ T.powerset, (-1:ℝ)^(T.card-S.card)*C S) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro S hS
    have hc := Finset.card_le_card (Finset.mem_powerset.mp hS)
    rw [show T.card+1-S.card = T.card-S.card+1 by omega, pow_succ]
    ring
  have hSame :
      (∑ S ∈ T.powerset, (-1:ℝ)^(T.card+1-(insert a S).card)*C (insert a S)) =
        ∑ S ∈ T.powerset, (-1:ℝ)^(T.card-S.card)*C (insert a S) := by
    refine Finset.sum_congr rfl ?_
    intro S hS
    have hN := Finset.notMem_mono (Finset.mem_powerset.mp hS) ha
    rw [Finset.card_insert_of_notMem hN]
    have he : T.card + 1 - (S.card + 1) = T.card - S.card := by omega
    rw [he]
  rw [hMinus, hSame]
  ring

theorem packetMobius_inversion {ι : Type*} [DecidableEq ι]
    (C : Finset ι → ℝ) (T : Finset ι) :
    C T = ∑ S ∈ T.powerset, packetMobius C S := by
  induction T using Finset.induction_on generalizing C with
  | empty => simp [packetMobius]
  | insert a T ha ih =>
    rw [Finset.sum_powerset_insert ha]
    have h1 := ih C
    have h2 := ih (fun S => C (insert a S))
    have he :
        (∑ S ∈ T.powerset, packetMobius C (insert a S)) =
          (∑ S ∈ T.powerset, packetMobius (fun B => C (insert a B)) S) -
            ∑ S ∈ T.powerset, packetMobius C S := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl ?_
      intro S hS
      exact packetMobius_insert C (Finset.notMem_mono (Finset.mem_powerset.mp hS) ha)
    rw [he, ← h1, ← h2]
    ring

/-- Direct use of the alternating definition of the level-one
coefficients; no separate inversion premise remains. -/
theorem labelled_quadratic_expansion_mobius {ι : Type*} [LinearOrder ι] (T : Finset ι)
    (y : ι → ℝ) (C : Finset ι → ℝ) (hEmpty : C ∅ = 1)
    (hLevel : ∀ S ⊆ T, 1 < ∑ i ∈ S, y i → packetMobius C S = 0)
    (hY : ∀ i ∈ T, (1:ℝ)/3 < y i) :
    C T = 1 + (∑ i ∈ T, (C {i} - 1)) +
      ∑ z ∈ orderedPairs T, (C {z.1,z.2} - C {z.1} - C {z.2} + 1) :=
  labelled_quadratic_expansion T y C (packetMobius C) hEmpty
    (fun S _ => packetMobius_inversion C S) hLevel hY

#print axioms packetMobius_insert
#print axioms packetMobius_inversion
#print axioms labelled_quadratic_expansion_mobius
end GreavesSecondOrder
