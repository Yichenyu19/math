import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Independent action on the largest block

A simple target remains a quotient after restricting to the kernel
of arbitrarily many smaller finite targets (finitely many factors).
The source need not be finite.
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm Subgroup Function
namespace CP20.Monodromy
variable {G A B ι : Type} [Group G] [Group A] [Group B]

theorem onto_kernel [Finite B] [IsSimpleGroup A]
    (f : G →* A) (g : G →* B) (hf : Surjective f)
    (hb : Nat.card B < Nat.card A) :
    Surjective (f.comp g.ker.subtype) := by
  have hn := g.normal_ker.map f hf
  rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,g.ker.subtype_range]
  apply (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hn).resolve_left
  intro h
  obtain ⟨u,hu⟩ := hf.hasRightInverse
  have hi : Injective (g ∘ u) := by
    intro x y he
    have hmem : (u x)⁻¹ * u y ∈ g.ker := by
      rw [MonoidHom.mem_ker,map_mul,map_inv,inv_mul_eq_one]
      exact he
    have he' := (Subgroup.map_eq_bot_iff _).mp h hmem
    rw [MonoidHom.mem_ker,map_mul,map_inv,hu x,hu y,inv_mul_eq_one] at he'
    exact he'
  exact hb.not_ge (Nat.card_le_card_of_injective _ hi)

variable {D : ι → Type} [∀ i, Group (D i)] [∀ i, Finite (D i)]

theorem simple_product [IsSimpleGroup A]
    (f : G →* A) (g : ∀ i, G →* D i) (hf : Surjective f)
    (hs : ∀ i, Nat.card (D i) < Nat.card A)
    (s : Finset ι) (a : A) : ∃ x : G, f x = a ∧ ∀ i ∈ s, g i x = 1 := by
  induction s using Finset.induction_on generalizing G with
  | empty =>
    obtain ⟨x,hx⟩ := hf a
    exact ⟨x,hx,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx,hk⟩ := ih (f.comp (g i).ker.subtype)
      (fun j => (g j).comp (g i).ker.subtype) (onto_kernel _ _ hf (hs i))
    refine ⟨x.val,hx,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact x.property
    exact hk j h

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]

theorem smaller_symmetric (h5 : 5 ≤ Nat.card α) (hb : Nat.card β < Nat.card α) :
    Nat.card (Perm β) < Nat.card (alternatingGroup α) := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [← Nat.card_eq_fintype_card];omega)
  have h1 : Nat.card α - 1 + 1 = Nat.card α := by omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2)
  rw [two_mul_nat_card_alternatingGroup,Nat.card_perm,Nat.card_perm]
  calc
    _ ≤ 2 * (Nat.card α-1).factorial := Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))
    _ < (Nat.card α-1+1)*(Nat.card α-1).factorial :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.factorial_pos _)
    _ = _ := by rw [← Nat.factorial_succ,h1]

theorem independent_block {Y : ι → Type} [Fintype ι] [∀ i, Fintype (Y i)]
    (f : G →* Perm α) (g : ∀ i, G →* Perm (Y i))
    (hf : alternatingGroup α ≤ f.range)
    (h5 : 5 ≤ Nat.card α) (hs : ∀ i, Nat.card (Y i) < Nat.card α)
    (π : Perm α) (hπ : π ∈ alternatingGroup α) :
    ∃ x : G, f x = π ∧ ∀ i, g i x = 1 := by
  have : IsSimpleGroup (alternatingGroup α) := alternatingGroup.isSimpleGroup h5
  let H := (alternatingGroup α).comap f
  let r : H →* alternatingGroup α :=
    (f.comp H.subtype).codRestrict _ (fun x => x.property)
  have hr : Surjective r := by
    intro a
    obtain ⟨u,hu⟩ := hf a.property
    exact ⟨⟨u,show f u ∈ alternatingGroup α by rw [hu];exact a.property⟩,Subtype.ext hu⟩
  obtain ⟨x,hx,hk⟩ := simple_product r (fun i => (g i).comp H.subtype) hr
    (fun i => smaller_symmetric h5 (hs i)) Finset.univ ⟨π,hπ⟩
  exact ⟨x.val,congrArg Subtype.val hx,fun i => hk i (Finset.mem_univ _)⟩

end CP20.Monodromy
