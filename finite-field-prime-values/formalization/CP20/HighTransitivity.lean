import CP20.IsolatedOrbit
import Mathlib.NumberTheory.Bertrand

/-!
# Large multiple transitivity implies the alternating group

No hypothesis on inertia, local fields, characteristic or the
classification of finite simple groups is needed. The prime used
here is an auxiliary prime chosen by Bertrand's postulate.
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm MulAction Subgroup
namespace CP20.Monodromy
variable {α : Type} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)} {f : Perm α}
variable {t : ℕ}

theorem avoid_by_tuples (ht : IsMultiplyPretransitive G α t) (hn : t ≤ Nat.card α)
    {a : α} {A : Finset α} (ha : a ∈ A) (hs : 2*A.card ≤ t) :
    ∃ g : Perm α, g ∈ G ∧ g a = a ∧ (∀ x ∈ A, x ≠ a → g x ∉ A) := by
  let S := A.erase a
  have hc : Fintype.card ↥S ≤ Fintype.card ↥(Aᶜ) := by
    rw [Fintype.card_coe,Fintype.card_coe,Finset.card_compl,Finset.card_erase_of_mem ha]
    rw [Nat.card_eq_fintype_card] at hn
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  let r := fun x : α => if h : x ∈ S then (e ⟨x,h⟩).val else a
  have hr : r a = a := dite_eq_right (Finset.notMem_erase a A)
  have h1 (x : α) (hx : x ∈ S) : r x ∉ A := by
    rw [show r x = (e ⟨x,hx⟩).val from dite_eq_left hx]
    exact Finset.mem_compl.mp (e ⟨x,hx⟩).property
  have hi : Set.InjOn r (A : Set α) := by
    intro x hx y hy he
    by_cases hx' : x = a
    · subst x
      by_contra hy'
      exact h1 y (Finset.mem_erase.mpr ⟨Ne.symm hy',hy⟩) (by rw [← he,hr];exact ha)
    by_cases hy' : y = a
    · subst y
      exact False.elim (h1 x (Finset.mem_erase.mpr ⟨hx',hx⟩) (by rw [he,hr];exact ha))
    have hxx : x ∈ S := Finset.mem_erase.mpr ⟨hx',hx⟩
    have hyy : y ∈ S := Finset.mem_erase.mpr ⟨hy',hy⟩
    simp only [r,dite_eq_left hxx,dite_eq_left hyy] at he
    exact congrArg Subtype.val (e.injective (Subtype.ext he))
  obtain ⟨g,hg⟩ := prescribe ht hn _ (by rw [Set.ncard_coe_finset];omega) r hi
  refine ⟨g.val,g.property,(hg a ha).trans hr,fun x hx hx' => ?_⟩
  change g • x ∉ A
  rw [hg x hx]
  exact h1 x (Finset.mem_erase.mpr ⟨hx',hx⟩)

theorem tuple_support (ht : IsMultiplyPretransitive G α t) (hn : t ≤ Nat.card α)
    (ht' : 2 ≤ t) (hf : f ∈ G) (hf' : f ≠ 1) (hs : 2*f.support.card ≤ t) :
    alternatingGroup α ≤ G := by
  have ht2 := isMultiplyPretransitive_of_le (G:=G) ht' hn
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty_iff.mp hf')
  obtain ⟨g,hg,hga,hg'⟩ := avoid_by_tuples ht hn ha hs
  let t := g*f*g⁻¹
  have ht' : t ∈ G := G.mul_mem (G.mul_mem hg hf) (G.inv_mem hg)
  have hs : t.support = f.support.map g.toEmbedding := support_conj
  have hta : a ∈ t.support := by rw [hs];exact Finset.mem_map.mpr ⟨a,ha,hga⟩
  have hi (x : α) (hx : x ∈ f.support) (hx' : x ∈ t.support) : x = a := by
    rw [hs] at hx'
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hx'
    exact (congrArg g (by_contra fun he => hg' y hy he hx)).trans hga
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    (isPreprimitive_of_is_two_pretransitive ht2) (hit_commutator ha hta hi)
    (G.mul_mem (G.mul_mem (G.mul_mem hf ht') (G.inv_mem hf)) (G.inv_mem ht'))


theorem highly_transitive_alternating (ht : IsMultiplyPretransitive G α t)
    (hn : t ≤ Nat.card α) (ht' : 8 ≤ t) (hs : Nat.card α ≤ (t/4)^2) :
    alternatingGroup α ≤ G := by
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (t/4) (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have he : Nat.card α < p^2 := hs.trans_lt (Nat.pow_lt_pow_left hl (by decide))
  obtain ⟨f,hf,hf',hs'⟩ := prime_support ht hn (by omega) he (by omega)
  exact tuple_support ht hn (by omega) hf hf' (by omega)

end CP20.Monodromy
