import CP20.GenericAlternating

/-!
# Independent variables inside an actual algebraic closure
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Monodromy
variable {K E : Type} [Field K] [Field E] {t : ℕ}

def parameters (x : Fin t → E) : E[X] := ∑ i, C (x i) * X ^ i.val

theorem parameters_low (x : Fin t → E) : low (parameters x) t = x := by
  funext i
  rw [low,parameters,finsetSum_coeff,Finset.sum_eq_single i]
  · rw [coeff_C_mul_X_pow,ite_eq_left rfl]
  · intro j _ hj
    rw [coeff_C_mul_X_pow,ite_eq_right (fun h => hj (Fin.ext h.symm))]
  · simp

theorem parameters_short (x : Fin t → E) : (parameters x).degree < (t : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro n hn
  rw [parameters,finsetSum_coeff]
  exact Finset.sum_eq_zero fun i _ => by rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]

section
variable (K t)

abbrev RationalParameters := FractionRing (MvPolynomial (Fin t) K)
abbrev Ambient := AlgebraicClosure (RationalParameters K t)

def coordinate : Fin t → Ambient K t :=
  algebraMap (RationalParameters K t) (Ambient K t) ∘
  algebraMap (MvPolynomial (Fin t) K) (RationalParameters K t) ∘ MvPolynomial.X

theorem coordinate_basis : IsTranscendenceBasis K (coordinate K t) := by
  have := IsLocalization.isAlgebraic (RationalParameters K t) (nonZeroDivisors (MvPolynomial (Fin t) K))
  have h : IsTranscendenceBasis K
      (algebraMap (MvPolynomial (Fin t) K) (RationalParameters K t) ∘ MvPolynomial.X) :=
    (IsTranscendenceBasis.mvPolynomial (Fin t) K).algebraMap_comp
  exact h.algebraMap_comp

end

theorem fixes_parameters [Algebra K E] (x : Fin t → E) (σ : E ≃ₐ[K] E) :
    (∀ j, σ ((parameters x).coeff j) = (parameters x).coeff j) ↔ ∀ i, σ (x i) = x i := by
  have hx (i : Fin t) : (parameters x).coeff i.val = x i := congrFun (parameters_low x) i
  constructor
  · intro h i
    rw [← hx i,h]
  intro h j
  by_cases hj : j < t
  · have he := hx ⟨j,hj⟩
    change (parameters x).coeff j = _ at he
    rw [he,h]
  rw [(degree_lt_iff_coeff_zero _ _).mp (parameters_short x) j (le_of_not_gt hj),map_zero]

end CP20.Monodromy
