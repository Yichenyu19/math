import CP20.TinyAction

/-!
# Reversing one small orbit while fixing another

An action transitive on t-tuples realizes any injective prescription
on at most t points. On an abelian orbit, inversion about a chosen
origin is well-defined independently of the representative.
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm MulAction Subgroup
namespace CP20.Monodromy
variable {G α : Type} [Group G] [MulAction G α]
variable {p t : ℕ} [Fact p.Prime]

def reversal (G : Type) [Group G] [MulAction G α] (y z : α) : α :=
  if h : z ∈ orbit G y then (mem_orbit_iff.mp h).choose⁻¹ • y else z

theorem reversal_smul (hc : ∀ u v : G, ∀ x : α, u • v • x = v • u • x)
    (y : α) (v : G) : reversal G y (v • y) = v⁻¹ • y := by
  have h := mem_orbit y v
  rw [reversal,dite_eq_left h]
  let u := (mem_orbit_iff.mp h).choose
  have he : u • y = v • y := (mem_orbit_iff.mp h).choose_spec
  change u⁻¹ • y = v⁻¹ • y
  rw [inv_smul_eq_iff,hc,he,inv_smul_smul]

theorem reverse_involution (hc : ∀ u v : G, ∀ x : α, u • v • x = v • u • x) (y : α) :
    Function.Involutive (reversal G y) := by
  intro z
  by_cases hz : z ∈ orbit G y
  · obtain ⟨v,rfl⟩ := mem_orbit_iff.mp hz
    rw [reversal_smul hc,reversal_smul hc,inv_inv]
  · simp [reversal,hz]

variable [Finite α]

theorem prescribe (ht : IsMultiplyPretransitive G α t) (hn : t ≤ Nat.card α)
    (A : Set α) (ha : A.ncard ≤ t) (f : α → α) (hf : Set.InjOn f A) :
    ∃ g : G, ∀ x ∈ A, g • x = f x := by
  let e := (Finite.equivFin ↥A).symm
  have hh := isMultiplyPretransitive_of_le (G:=G)
    (by rwa [Nat.card_coe_set_eq] : Nat.card ↥A ≤ t) hn
  let u : ↥A ↪ α := ⟨Subtype.val,Subtype.val_injective⟩
  let v : ↥A ↪ α := ⟨fun x => f x.val,fun x y h =>
    Subtype.ext (hf x.property y.property h)⟩
  obtain ⟨g,hg⟩ := isMultiplyPretransitive_iff.mp hh (e.toEmbedding.trans u) (e.toEmbedding.trans v)
  refine ⟨g,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  have he := DFunLike.congr_fun hg i
  rw [Function.Embedding.smul_apply] at he
  change g • (e i).val = f (e i).val at he
  rwa [hi] at he

theorem reverse_pair [Finite G] (ht : IsMultiplyPretransitive G α t)
    (hn : t ≤ Nat.card α) (hp : 2*p ≤ t) (hn' : Nat.card α < p^2)
    (P : Subgroup G) (hg : IsPGroup p P) {x y : α} (hy : y ∉ orbit P x) :
    ∃ g : G, (∀ u : P, g • u • x = u • x) ∧ (∀ u : P, g • u • y = u⁻¹ • y) := by
  have ho (a : α) : (orbit P a).ncard ≤ p := by
    rcases tiny_orbit hg hn' a with h|h <;> rw [h]
    · exact (Fact.out : p.Prime).pos
  have hb : (orbit P x ∪ orbit P y).ncard ≤ t :=
    (Set.ncard_union_le _ _).trans ((Nat.add_le_add (ho x) (ho y)).trans (by omega))
  have hc := tiny_commute hg hn'
  obtain ⟨g,hg'⟩ := prescribe ht hn _ hb (reversal P y)
    ((reverse_involution hc y).injective.injOn)
  refine ⟨g,fun u => ?_,fun u => (hg' _ (Or.inr (mem_orbit y u))).trans (reversal_smul hc y u)⟩
  have hd : u • x ∉ orbit P y := by
    intro h
    have he := (orbit_eq_iff.mpr h).symm.trans (orbit_eq_iff.mpr (mem_orbit x u))
    exact hy (orbit_eq_iff.mp he)
  exact (hg' _ (Or.inl (mem_orbit x u))).trans (dite_eq_right hd)

end CP20.Monodromy
