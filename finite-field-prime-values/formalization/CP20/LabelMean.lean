import CP20.LabelMap

/-!
# Equal fibers and invariance of the joint parity average (§1)

The sign-constancy input is stated separately. The admissible classes
are actual polynomial labels, and the fiber sizes need not be assumed.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Classes
variable {K ι : Type} [Field K] [Fintype K] [Fintype ι]
variable {Q : K[X][X]} {F S T : K[X]} {D b m : ℕ}

theorem project_fibers (hs : S.Monic) (ht : T.Monic)
    (hw : b+m+(S*T).natDegree ≤ D) (a : Data Q F S D b) :
    (Finset.univ.filter (fun z : Data Q F (S*T) D (b+m) => project z = a)).card =
      localProduct Q S T * Fintype.card K ^ (m+T.natDegree-(fresh S T).natDegree) := by
  let U := inputs Q F 1 (S*T) D
  let C := U.filter (fun Y => label 1 S D b Y = a.val)
  let π := label 1 (S*T) D (b+m)
  let L := Finset.univ.filter (fun z : Data Q F (S*T) D (b+m) => project z = a)
  have hd := hs.natDegree_mul ht
  have hi : L.image Subtype.val = C.image π := by
    ext u
    rw [Finset.mem_image,Finset.mem_image]
    constructor
    · rintro ⟨z,hz,rfl⟩
      have he := congrArg Subtype.val (Finset.mem_filter.mp hz).2
      exact ⟨_,Finset.mem_filter.mpr ⟨(representative_spec z).1,he⟩,(representative_spec z).2⟩
    · rintro ⟨Y,hy,rfl⟩
      obtain ⟨hY,he⟩ := Finset.mem_filter.mp hy
      let z : Data Q F (S*T) D (b+m) := ⟨_,Finset.mem_image.mpr ⟨Y,hY,rfl⟩⟩
      exact ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext
        ((project_spec z hs ht (by omega) (Y:=Y) rfl).trans he)⟩,rfl⟩
  have hf : ∀ u ∈ C.image π, (C.filter fun Z => π Z = u).card =
      Fintype.card K ^ (D-(b+m)-(S*T).natDegree) := by
    intro u hu
    obtain ⟨Y,hy,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hY,he⟩ := Finset.mem_filter.mp hy
    have hset : C.filter (fun Z => π Z = π Y) = U.filter (fun Z => π Z = π Y) := by
      ext Z
      rw [Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
        ⟨⟨h.1,(forget_label hs ht (by omega) h.2).trans he⟩,h.2⟩⟩
    rw [hset]
    exact congrArg Finset.card (label_fiber monic_one (hs.mul ht) hw hY) |>.trans
      (card_progression _ (monic_one.mul (hs.mul ht)).ne_zero _)
  have hh := Finset.card_eq_sum_card_fiberwise (s:=C) (t:=C.image π)
    (f:=π) (fun _ hy => Finset.mem_image_of_mem _ hy)
  rw [Finset.sum_congr rfl hf,Finset.sum_const,smul_eq_mul,← hi,
    Finset.card_image_of_injective _ Subtype.val_injective] at hh
  have hC : C = inputs Q (representative a) S T (D-b-S.natDegree) :=
    old_label_inputs a hs (by omega)
  have ha := (Finset.mem_filter.mp (representative_spec a).1).2
  rw [one_mul] at ha
  have hm := natDegree_le_of_dvd (fresh_props S ht).2.1 ht.ne_zero
  apply Nat.eq_of_mul_eq_mul_right
    (pow_pos (Fintype.card_pos (α:=K)) (D-(b+m)-(S*T).natDegree))
  change L.card * _ = _
  rw [← hh,hC,inputs_card hs ht ha (by omega),fresh_count Q S ht,mul_assoc,← pow_add,
    show m+T.natDegree-(fresh S T).natDegree+(D-(b+m)-(S*T).natDegree) =
      D-b-S.natDegree-(fresh S T).natDegree by omega]

open Parity

theorem mean_invariant (hq : Q.IsPrimitive) (hl : Q.natDegree < Fintype.card K)
    (hs : S.Monic) (ht : T.Monic) (hw : b+m+(S*T).natDegree ≤ D)
    {R : Submodule B (ι → B)} {μ : Data Q F S D b → ι → ℤ}
    {ν : Data Q F (S*T) D (b+m) → ι → ℤ}
    (hc : ∀ z, ∀ x ∈ R, epsilon (ν z) x = epsilon (μ (project z)) x) :
    classMean R ν = classMean R μ := by
  have hd := hs.natDegree_mul ht
  have hp : 0 < (labels Q F 1 S D b).card := labels_positive hq hl monic_one hs
    isCoprime_one_left (by omega)
  obtain ⟨u,hu⟩ := Finset.card_pos.mp hp
  have : Nonempty (Data Q F S D b) := ⟨⟨u,hu⟩⟩
  exact classMean_refinement project
    (Nat.mul_pos (localProduct_pos hq hl _ ht) (pow_pos Fintype.card_pos _))
    (project_fibers hs ht hw) hc

end CP20.Classes
