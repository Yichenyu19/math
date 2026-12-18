import CP20.RecoverLinear

/-!
# Section 6: moving ordered pairs on different residual nodes

Unlike the single-block generic family there is now no linear
perturbation in the root variable, so injectivity of the node map is
neither required nor asserted on the whole root set.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Monodromy
variable {K E : Type} [Field K] [Field E] [Algebra K E] {t : ℕ}
variable {x : Fin t → E} {H B : K[X]} {ht : 2 ≤ t}

theorem upper_transport (σ : E ≃ₐ[K] E) (hf : ∀ i ∈ highSet ht, σ (x i) = x i) (z : E) :
    σ ((upper ht H x).eval z) = (upper ht H x).eval (σ z) := by
  simp only [upper,eval_add,eval_map_algebraMap,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    _root_.map_add,_root_.map_sum,aeval_algHom_apply σ z H]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro i hi
  rw [_root_.map_mul,hf i hi,_root_.map_pow]

theorem recover_fixes (σ : E ≃ₐ[K] E) (hf : ∀ i ∈ highSet ht, σ (x i) = x i)
    {z w : E} (hne : z ≠ w) (hz : (pencil H x).IsRoot z) (hw : (pencil H x).IsRoot w)
    (hz' : (pencil H x).IsRoot (σ z)) (hw' : (pencil H x).IsRoot (σ w)) :
    ∀ i, σ (x i) = x i := by
  obtain ⟨h1,h0⟩ := recover_linear hne ((pencil_root ht H x _).mp hz)
    ((pencil_root ht H x _).mp hw)
  obtain ⟨h1',h0'⟩ := recover_linear (σ.injective.ne hne) ((pencil_root ht H x _).mp hz')
    ((pencil_root ht H x _).mp hw')
  have hm : σ (x (oneIdx ht)) = x (oneIdx ht) := by
    calc
      _ = _ := congrArg σ h1
      _ = _ := by rw [map_div₀,map_sub,map_sub,upper_transport σ hf,upper_transport σ hf,h1']
  intro i
  by_cases hi : i = zeroIdx ht
  · subst i
    calc
      _ = _ := congrArg σ h0
      _ = _ := by rw [map_neg,map_add,map_mul,upper_transport σ hf,hm,h0']
  by_cases hj : i = oneIdx ht
  · subst i
    exact hm
  exact hf i (Finset.mem_erase.mpr ⟨hj,Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩⟩)

theorem residual_pair [IsAlgClosed E] (ht : 2 ≤ t) (hx : IsTranscendenceBasis K x)
    {z w z' w' : E} (hne : aeval z B ≠ aeval w B) (hne' : aeval z' B ≠ aeval w' B)
    (hz : (pencil H x).IsRoot (aeval z B)) (hw : (pencil H x).IsRoot (aeval w B))
    (hz' : (pencil H x).IsRoot (aeval z' B)) (hw' : (pencil H x).IsRoot (aeval w' B)) :
    ∃ σ : E ≃ₐ[K] E, (∀ i, σ (x i) = x i) ∧ σ z = z' ∧ σ w = w' := by
  obtain ⟨σ,hσ⟩ := move_basis (two_parameter_basis ht hx hne hz hw)
    (two_parameter_basis ht hx hne' hz' hw')
  have hu : σ z = z' := hσ (zeroIdx ht)
  have hv : σ w = w' := hσ (oneIdx ht)
  have hf (i) (hi : i ∈ highSet ht) : σ (x i) = x i := by
    simpa only [splice_high hi] using hσ i
  refine ⟨σ,recover_fixes σ hf hne hz hw ?_ ?_,hu,hv⟩
  · rw [← aeval_algHom_apply,hu]
    exact hz'
  · rw [← aeval_algHom_apply,hv]
    exact hw'

end CP20.Monodromy
