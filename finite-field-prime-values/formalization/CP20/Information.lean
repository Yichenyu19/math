import CP20.IncidenceBound

/-!
# Coordinate slices for a varying kernel

A kernel of dimension at most r can be killed by fixing at most r
coordinates. We may vary the choice of coordinates point by point.
The cost of the varying choice is at most 2^m, with no factor of q.
-/
noncomputable section
open scoped Classical
namespace CP20.Separation
variable {K ι α : Type} [Field K] [Fintype ι]

theorem information_set (W : Submodule K (ι → K)) :
    ∃ P : Finset ι, P.card ≤ Module.finrank K W ∧
      ∀ v ∈ W, (∀ i ∈ P, v i = 0) → v = 0 := by
  by_cases h : W = ⊥
  · subst W
    exact ⟨∅,by simp,fun v hv _ => Submodule.mem_bot _ |>.mp hv⟩
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := not_forall.mp (fun he => hv0 (funext he))
  let W' := W ⊓ (LinearMap.proj i : (ι → K) →ₗ[K] K).ker
  have hlt : W' < W := lt_of_le_not_ge inf_le_left (fun he => hi (he hv).2)
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  obtain ⟨P,hP,hz⟩ := information_set W'
  refine ⟨insert i P,(Finset.card_insert_le _ _).trans (by omega),?_⟩
  intro u hu hu0
  exact hz u ⟨hu,hu0 i (Finset.mem_insert_self _ _)⟩
    (fun j hj => hu0 j (Finset.mem_insert_of_mem hj))
termination_by Module.finrank K W

theorem finite_slicing {β : Type} [DecidableEq β] (B : Finset α) (T : Finset β) (f : α → β)
    (hf : ∀ a ∈ B, f a ∈ T) {N : ℕ}
    (h : ∀ b ∈ T, (B.filter (fun a => f a = b)).card ≤ N) :
    B.card ≤ T.card*N := by
  rw [Finset.card_eq_sum_card_fiberwise (f:=f) (s:=B) (t:=T) hf]
  exact Finset.sum_le_card_nsmul T _ _ h

variable [Fintype K] [Fintype α]

theorem coordinate_slices (x : α → ι → K) (P : α → Finset ι) {r N : ℕ}
    (hP : ∀ a, (P a).card ≤ r)
    (h : ∀ B : Finset ι, ∀ W : Finset α, (∀ a ∈ W, P a = B) →
      (∀ a ∈ W, ∀ b ∈ W, ∀ i ∈ B, x a i = x b i) → W.card ≤ N) :
    Fintype.card α ≤ 2^Fintype.card ι * (Fintype.card K ^ r * N) := by
  let T := (Finset.univ : Finset ι).powerset.filter (fun B => B.card ≤ r)
  have ht : T.card ≤ 2^Fintype.card ι := by
    simpa [T] using Finset.card_filter_le (Finset.univ : Finset ι).powerset (fun B => B.card ≤ r)
  refine le_trans ?_ (Nat.mul_le_mul_right _ ht)
  rw [← Finset.card_univ]
  refine finite_slicing _ T P (fun a _ => by simp [T,hP a]) ?_
  intro B hB
  let f (a : α) (i : ↥B) := x a i
  have hb : (Finset.univ : Finset (↥B → K)).card ≤ Fintype.card K ^ r := by
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_coe]
    exact Nat.pow_le_pow_right Fintype.card_pos (Finset.mem_filter.mp hB).2
  refine le_trans ?_ (Nat.mul_le_mul_right _ hb)
  refine finite_slicing _ _ f (fun a _ => Finset.mem_univ _) ?_
  intro u _
  refine h B _ (fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2) ?_
  intro a ha b hb i hi
  exact congrFun ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) ⟨i,hi⟩

end CP20.Separation
