import Mathlib.GroupTheory.GroupAction.Jordan

/-!
# Section 6: the small-support argument, orbit counting

Double-count a collision in a finite transitive orbit. No probability
space and no divisibility assumptions on the group order are needed.
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm MulAction
namespace CP20.Monodromy
variable {G α : Type} [Group G] [MulAction G α] [Fintype G] [DecidableEq α]

def transporters (G : Type) [Group G] [Fintype G] [MulAction G α] (x y : α) : Finset G :=
  Finset.univ.filter (fun g => g • x = y)

theorem transporter_card {B : Finset α}
    (hm : ∀ g : G, ∀ x ∈ B, g • x ∈ B)
    (ht : ∀ y ∈ B, ∀ z ∈ B, ∃ g : G, g • y = z)
    {x y : α} (hx : x ∈ B) (hy : y ∈ B) :
    B.card * (transporters G x y).card = Fintype.card G := by
  have eq (z : α) (hz : z ∈ B) : (transporters G x z).card = (transporters G x y).card := by
    obtain ⟨g,hg⟩ := ht z hz y hy
    refine Finset.card_bij (fun a _ => g*a) ?_ (fun _ _ _ _ he => mul_left_cancel he) ?_
    · intro a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
        rw [mul_smul,(Finset.mem_filter.mp ha).2,hg]⟩
    · intro b hb
      refine ⟨g⁻¹*b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,mul_inv_cancel_left g b⟩
      rw [mul_smul,(Finset.mem_filter.mp hb).2,← hg,inv_smul_smul]
  calc
    _ = ∑ _ ∈ B, (transporters G x y).card := by rw [Finset.sum_const,smul_eq_mul]
    _ = ∑ z ∈ B, (transporters G x z).card :=
      Finset.sum_congr rfl fun z hz => (eq z hz).symm
    _ = _ := by
      rw [← Finset.card_univ]
      exact (Finset.card_eq_sum_card_fiberwise (f:=fun g : G => g • x)
        (s:=Finset.univ) (t:=B) (fun g _ => hm g x hx)).symm

theorem displace_small {A B : Finset α} (ha : A ⊆ B)
    (hm : ∀ g : G, ∀ x ∈ B, g • x ∈ B)
    (ht : ∀ y ∈ B, ∀ z ∈ B, ∃ g : G, g • y = z)
    (hc : A.card^2 < B.card) :
    ∃ g : G, ∀ x ∈ A, g • x ∉ A := by
  by_contra! h
  let C (z : α × α) := transporters G z.1 z.2
  have hs : Finset.univ ⊆ (A ×ˢ A).biUnion C := by
    intro g _
    obtain ⟨x,hx,hg⟩ := h g
    exact Finset.mem_biUnion.mpr ⟨(x,g • x),Finset.mem_product.mpr ⟨hx,hg⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have he : B.card * Fintype.card G ≤ A.card^2 * Fintype.card G := by
    calc
      _ ≤ B.card * ∑ z ∈ A ×ˢ A, (C z).card := Nat.mul_le_mul_left _ (by
        rw [← Finset.card_univ]
        exact (Finset.card_le_card hs).trans Finset.card_biUnion_le)
      _ = ∑ _ ∈ A ×ˢ A, Fintype.card G := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z hz => transporter_card hm ht
          (ha (Finset.mem_product.mp hz).1) (ha (Finset.mem_product.mp hz).2)
      _ = _ := by rw [Finset.sum_const,smul_eq_mul,Finset.card_product,pow_two]
  exact hc.not_ge (Nat.le_of_mul_le_mul_right he Fintype.card_pos)

end CP20.Monodromy
