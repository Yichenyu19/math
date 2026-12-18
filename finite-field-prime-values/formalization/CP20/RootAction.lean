import CP20.InertiaSupport
import CP20.MoveRoots

/-!
# Section 6: the actual action of field automorphisms on roots
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Monodromy
variable {K E : Type} [Field K] [Field E] [Algebra K E] {m : ℕ}
variable {A P : E[X]} {H B : K[X]} {c : K}

abbrev Letters (P : E[X]) := ↥P.roots.toFinset

def rootGroup (K : Type) [Field K] [Algebra K E] (A P : E[X]) :
    Subgroup (Equiv.Perm (Letters P)) where
  carrier := {π | ∃ σ : E ≃ₐ[K] E, (∀ j, σ (A.coeff j) = A.coeff j) ∧
    ∀ x : Letters P, σ x.val = (π x).val}
  one_mem' := ⟨AlgEquiv.refl,fun _ => rfl,fun _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨σ,hσ,he⟩ ⟨τ,hτ,hf⟩
    exact ⟨τ.trans σ,fun j => by rw [AlgEquiv.trans_apply,hτ,hσ],fun x => by
      rw [AlgEquiv.trans_apply,hf,he,Equiv.Perm.mul_apply]⟩
  inv_mem' := by
    rintro f ⟨σ,hσ,he⟩
    refine ⟨σ.symm,fixed_symm σ hσ,fun x => σ.injective ?_⟩
    rw [σ.apply_symm_apply,he]
    exact congrArg Subtype.val (f.apply_symm_apply x).symm

theorem letter_root (hp : P ≠ 0) (x : Letters P) : P.IsRoot x.val :=
  (mem_roots hp).mp (Multiset.mem_toFinset.mp x.property)

theorem family_separable (hb : derivative B = 0) (hc : c ≠ 0) :
    (family B H c A).Separable := by
  rw [separable_def]
  have he : derivative (family B H c A) = -C (algebraMap K E c) := by
    rw [family,Polynomial.derivative_sub,derivative_comp,derivative_map,hb,Polynomial.map_zero,
      zero_mul,derivative_C_mul_X,zero_sub]
  rw [he]
  exact (isCoprime_zero_left.mpr (IsUnit.neg (isUnit_C.mpr ((isUnit_iff_ne_zero).mpr
    ((map_ne_zero_iff _ (algebraMap K E).injective).mpr hc))))).of_isCoprime_of_dvd_left (dvd_zero _)

theorem letter_count [IsAlgClosed E] (hp : P.Separable) :
    Fintype.card (Letters P) = P.natDegree := by
  rw [Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots hp),
    (IsAlgClosed.splits P).natDegree_eq_card_roots]

def letterMove (hp : family B H c A ≠ 0) (σ : E ≃ₐ[K] E)
    (hf : ∀ j, σ (A.coeff j) = A.coeff j) (x : Letters (family B H c A)) :
    Letters (family B H c A) :=
  ⟨σ x.val,Multiset.mem_toFinset.mpr ((mem_roots hp).mpr
    (fixed_family_root σ hf (letter_root hp x)))⟩

theorem realizes_permutation (hp : family B H c A ≠ 0) (σ : E ≃ₐ[K] E)
    (hf : ∀ j, σ (A.coeff j) = A.coeff j) :
    ∃ f : rootGroup K A (family B H c A), ∀ x, σ x.val = (f.val x).val := by
  let t : Equiv.Perm (Letters (family B H c A)) :=
    { toFun := letterMove hp σ hf
      invFun := letterMove hp σ.symm (fixed_symm σ hf)
      left_inv := fun x => Subtype.ext (σ.symm_apply_apply x.val)
      right_inv := fun x => Subtype.ext (σ.apply_symm_apply x.val) }
  exact ⟨⟨t,σ,hf,fun _ => rfl⟩,fun _ => rfl⟩

theorem generic_transitivity [IsAlgClosed E] (hb : derivative B = 0)
    (hc : c ≠ 0) (hd : A.degree < (m:WithBot ℕ))
    (ha : IsTranscendenceBasis K (low A m)) :
    MulAction.IsMultiplyPretransitive (rootGroup K A (family B H c A))
      (Letters (family B H c A)) m := by
  refine MulAction.isMultiplyPretransitive_iff.mpr ?_
  intro u v
  have hp : family B H c A ≠ 0 := (family_separable hb hc).squarefree.ne_zero
  obtain ⟨σ,hf,he⟩ := move_roots hc hd ha
    (Subtype.val_injective.comp u.injective) (Subtype.val_injective.comp v.injective)
    (fun i => letter_root hp (u i)) (fun i => letter_root hp (v i))
  obtain ⟨g,hg⟩ := realizes_permutation hp σ hf
  refine ⟨g,Function.Embedding.ext (fun i => Subtype.ext ?_)⟩
  exact (hg (u i)).symm.trans (he i)

end CP20.Monodromy
