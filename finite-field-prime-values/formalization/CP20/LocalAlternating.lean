import CP20.IndependentBlock
import CP20.ThreeCycle

/-!
# Moving points inside a supported alternating group
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm MulAction Subgroup
namespace CP20.Monodromy
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Subgroup (Perm α)} {A : Finset α}

def LocalAlternating (G : Subgroup (Perm α)) (A : Finset α) : Prop :=
  ∀ f ∈ alternatingGroup α, f.support ⊆ A → f ∈ G

theorem local_alternating_iff :
    LocalAlternating G A ↔
      ∀ f ∈ alternatingGroup ↥A, Equiv.Perm.ofSubtype f ∈ G := by
  constructor
  · intro h f hf
    apply h
    · rwa [mem_alternatingGroup,sign_ofSubtype,← mem_alternatingGroup]
    exact ((alternatingGroup.mem_range_ofSubtype_iff A
      (alternatingGroup.ofSubtype A ⟨f,hf⟩)).mp ⟨_,rfl⟩)
  intro h f hf hs
  obtain ⟨u,hu⟩ := (alternatingGroup.mem_range_ofSubtype_iff A ⟨f,hf⟩).mpr hs
  have he : Equiv.Perm.ofSubtype u.val = f := congrArg Subtype.val hu
  rw [← he]
  exact h _ u.property

theorem local_cycle (hh : LocalAlternating G A) (hs : 3 < A.card)
    {x y : α} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) (r : α) :
    ∃ f ∈ G, f.IsThreeCycle ∧ f x = y ∧
      (x ≠ r → y ≠ r → f r = r) := by
  have hc : ({x,y,r} : Finset α).card < A.card := Finset.card_le_three.trans_lt hs
  obtain ⟨z,hz,hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hz'
  replace hz' : z ≠ x ∧ z ≠ y ∧ z ≠ r := hz'
  let f := swap x y * swap y z
  have ht : f.support = {x,y,z} := support_swap_mul_swap (by simp [hne,hz'.1.symm,hz'.2.1.symm])
  have he : f.IsThreeCycle := card_support_eq_three_iff.mp
    (by rw [ht,Finset.card_insert_of_notMem (by simp [hne,hz'.1.symm]),Finset.card_pair hz'.2.1.symm])
  refine ⟨f,hh _ he.mem_alternatingGroup ?_,he,?_,?_⟩
  · rw [ht]
    exact Finset.insert_subset hx (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hz))
  · rw [show f = _ from rfl,Perm.mul_apply,swap_apply_of_ne_of_ne hne hz'.1.symm,swap_apply_left]
  intro hr hr'
  rw [← notMem_support,ht]
  simp [hr.symm,hr'.symm,hz'.2.2.symm]

theorem local_point (hh : LocalAlternating G A) (hs : 3 < A.card)
    {x y r : α} (hx : x ∈ A) (hy : y ∈ A) (hr : x ≠ r) (hr' : y ≠ r) :
    ∃ f ∈ G, f x = y ∧ f r = r := by
  by_cases h : x = y
  · exact ⟨1,G.one_mem,h,rfl⟩
  obtain ⟨f,hf,_,he,ht⟩ := local_cycle hh hs hx hy h r
  exact ⟨f,hf,he,ht hr hr'⟩

omit [Fintype α] in
theorem bridge_transitive {r a : α}
    (hh : ∀ x : α, x ≠ r → ∃ f ∈ G, f x = a ∧ f r = r)
    {u : Perm α} (hu : u ∈ G) (he : u a = r) :
    IsMultiplyPretransitive G α 2 := by
  have h1 (x : α) : ∃ f ∈ G, f x = r := by
    by_cases h : x = r
    · exact ⟨1,G.one_mem,h⟩
    obtain ⟨f,hf,hx,_⟩ := hh x h
    exact ⟨u*f,G.mul_mem hu hf,by rw [Perm.mul_apply,hx,he]⟩
  have h2 (x y : α) (hxy : x ≠ y) : ∃ f ∈ G, f x = r ∧ f y = a := by
    obtain ⟨f,hf,hx⟩ := h1 x
    obtain ⟨g,hg,hy,hr⟩ := hh (f y) (by rw [← hx];exact f.injective.ne hxy.symm)
    exact ⟨g*f,G.mul_mem hg hf,by rw [Perm.mul_apply,hx,hr],hy⟩
  rw [is_two_pretransitive_iff]
  intro x y z w hxy hzw
  obtain ⟨f,hf,hx,hy⟩ := h2 x y hxy
  obtain ⟨g,hg,hz,hw⟩ := h2 z w hzw
  exact ⟨⟨g⁻¹*f,G.mul_mem (G.inv_mem hg) hf⟩,
    inv_eq_iff_eq.mpr (hx.trans hz.symm),inv_eq_iff_eq.mpr (hy.trans hw.symm)⟩

end CP20.Monodromy
