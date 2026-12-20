import CP20.RootInterpolation

/-!
# Section 6: generic root tuples are conjugate

The ambient algebraic closure automorphism first moves the root
coordinates. Equality of the low polynomial is forced afterwards by
uniqueness of interpolation. Thus it fixes all the parameters.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Monodromy
variable {K E : Type} [Field K] [Field E] [Algebra K E] {m : ℕ}
variable {A : E[X]} {H B : K[X]} {c : K}

theorem map_family_root (σ : E ≃ₐ[K] E) {z : E}
    (hz : (family B H c A).IsRoot z) :
    (family B H c (A.map σ.toRingEquiv.toRingHom)).IsRoot (σ z) := by
  rw [family_root,aeval_algHom_apply]
  let g := σ.toRingEquiv.toRingHom
  change (A.map g).eval (g (aeval z B)) = _
  rw [eval_map_apply]
  change σ _ = _
  rw [family_root.mp hz,map_sub,map_mul,σ.commutes,aeval_algHom_apply σ (aeval z B) H]

theorem move_roots [IsAlgClosed E] (hc : c ≠ 0) (hd : A.degree < (m:WithBot ℕ))
    (ha : IsTranscendenceBasis K (low A m))
    {z w : Fin m → E} (hi : Function.Injective z) (hj : Function.Injective w)
    (hz : ∀ i, (family B H c A).IsRoot (z i))
    (hw : ∀ i, (family B H c A).IsRoot (w i)) :
    ∃ σ : E ≃ₐ[K] E, (∀ j, σ (A.coeff j) = A.coeff j) ∧ ∀ i, σ (z i) = w i := by
  obtain ⟨σ,hσ⟩ := move_basis (root_basis hc hd ha hi hz) (root_basis hc hd ha hj hw)
  have he : A.map σ.toRingEquiv.toRingHom = A := by
    refine eq_of_degrees_lt_of_eval_index_eq Finset.univ (distinct_nodes hc hj hw).injOn
      (degree_map_le.trans_lt (by simpa using hd)) (by simpa using hd) ?_
    intro i _
    have hs := map_family_root σ (hz i)
    rw [hσ] at hs
    exact (family_root.mp hs).trans (family_root.mp (hw i)).symm
  refine ⟨σ,fun j => ?_,hσ⟩
  have hh := congrArg (fun P : E[X] => P.coeff j) he
  change (A.map σ.toRingEquiv.toRingHom).coeff j = A.coeff j at hh
  rw [coeff_map] at hh
  exact hh

theorem fixed_family_root (σ : E ≃ₐ[K] E) (hf : ∀ j, σ (A.coeff j) = A.coeff j)
    {z : E} (hz : (family B H c A).IsRoot z) : (family B H c A).IsRoot (σ z) := by
  have h : A.map σ.toRingEquiv.toRingHom = A := by
    ext j
    rw [coeff_map]
    exact hf j
  simpa only [h] using map_family_root σ hz

theorem fixed_symm (σ : E ≃ₐ[K] E) (hf : ∀ j, σ (A.coeff j) = A.coeff j) :
    ∀ j, σ.symm (A.coeff j) = A.coeff j := fun j =>
  σ.injective ((σ.apply_symm_apply _).trans (hf j).symm)

end CP20.Monodromy
