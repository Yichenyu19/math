import CP20.ThreeCycle
import Mathlib.Tactic.Ring

/-!
# Section 6: the finite permutation criterion

The last step in Lemma small-support needs only double transitivity.
The geometric part must still produce the action and a small mover.
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm MulAction
namespace CP20.Monodromy
variable {α : Type} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)} {f : Perm α}

theorem avoid_others (ht : IsMultiplyPretransitive G α 2)
    {a : α} {A : Finset α} (ha : a ∈ A)
    (hsmall : (A.card-1)^2 < Fintype.card α - 1) :
    ∃ g : Perm α, g ∈ G ∧ g a = a ∧ (∀ x ∈ A, x ≠ a → g x ∉ A) := by
  let H := stabilizer G a
  let S := A.erase a
  let B := Finset.univ.erase a
  have fixed (g : H) : g • a = a := mem_stabilizer_iff.mp g.property
  have hm (g : H) (x : α) (hx : x ∈ B) : g • x ∈ B :=
    Finset.mem_erase.mpr ⟨fun he => (Finset.mem_erase.mp hx).1
      (MulAction.injective g (he.trans (fixed g).symm)),Finset.mem_univ _⟩
  have ho (x : α) (hx : x ∈ B) (y : α) (hy : y ∈ B) : ∃ g : H, g • x = y := by
    obtain ⟨g,hga,hg⟩ := is_two_pretransitive_iff.mp ht (Finset.mem_erase.mp hx).1.symm
      (Finset.mem_erase.mp hy).1.symm
    exact ⟨⟨g,mem_stabilizer_iff.mpr hga⟩,hg⟩
  have hc : S.card^2 < B.card := by
    rw [Finset.card_erase_of_mem ha,Finset.card_erase_of_mem (Finset.mem_univ a),Finset.card_univ]
    exact hsmall
  obtain ⟨g,hg⟩ := displace_small (Finset.erase_subset_erase a (Finset.subset_univ A)) hm ho hc
  refine ⟨g.val.val,g.val.property,fixed g,?_⟩
  intro x hx he hin
  exact hg x (Finset.mem_erase.mpr ⟨he,hx⟩) (Finset.mem_erase.mpr
    ⟨fun hh => he (MulAction.injective g (hh.trans (fixed g).symm)),hin⟩)

theorem small_support (ht : IsMultiplyPretransitive G α 2) (hf : f ∈ G)
    (hn : f ≠ 1) (hsmall : (f.support.card-1)^2 < Fintype.card α - 1) :
    alternatingGroup α ≤ G := by
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp hn)
  obtain ⟨g,hg,hga,hg'⟩ := avoid_others ht ha hsmall
  let t := g*f*g⁻¹
  have ht' : t ∈ G := G.mul_mem (G.mul_mem hg hf) (G.inv_mem hg)
  have hs : t.support = f.support.map g.toEmbedding := support_conj
  have hta : a ∈ t.support := by rw [hs];exact Finset.mem_map.mpr ⟨a,ha,hga⟩
  have hi (x : α) (hx : x ∈ f.support) (hx' : x ∈ t.support) : x = a := by
    rw [hs] at hx'
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx'
    exact (congrArg g (by_contra fun he => hg' y hy he hx)).trans hga
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    (isPreprimitive_of_is_two_pretransitive ht) (hit_commutator ha hta hi)
    (G.mul_mem (G.mul_mem (G.mul_mem hf ht') (G.inv_mem hf)) (G.inv_mem ht'))

theorem small_support_paper {E s : ℕ} (he : E ≤ s) (hs : 0 < s)
    (hsize : 10^6 * s^6 ≤ Fintype.card α) (ht : IsMultiplyPretransitive G α 3)
    (hf : f ∈ G) (hn : f ≠ 1) (hm : f.support.card ≤ 16*E^2) :
    alternatingGroup α ≤ G := by
  have h1 : 0 < s^6 := pow_pos hs _
  have h2 : 3 ≤ Nat.card α := by rw [Nat.card_eq_fintype_card];omega
  have h3 := isMultiplyPretransitive_of_le (G:=G) (by decide : 2 ≤ 3) h2
  refine small_support h3 hf hn ?_
  have hx : (f.support.card-1)^2 ≤ 256*s^6 := by
    calc
      _ ≤ (16*E^2)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 256*E^4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left he _).trans
        (Nat.pow_le_pow_right hs (by decide : 4 ≤ 6)))
  omega

end CP20.Monodromy
