import CP20.IndependentVariables

/-!
# Section 6, first lemma, for the literal polynomial over K(ξ)

The ambient field used here is the algebraic closure of the fraction
field of a polynomial algebra in exactly m−7 independent variables.
The conclusion gives actual automorphisms fixing each variable.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Monodromy
variable {K E : Type} [Field K] [Field E] {m e s p : ℕ}
variable {B : K[X]} {a c τ : K}

def localPolynomial (B : K[X]) (a c : K) (e m : ℕ) : (Ambient K (m-7))[X] :=
  let i := algebraMap K (Ambient K (m-7))
  C (i a) * B.map i ^ (e*m) +
    (∑ j : Fin (m-7), C (coordinate K (m-7) j) * B.map i ^ (e*j.val)) - C (i c)*X

theorem localPolynomial_eq :
    localPolynomial B a c e m =
      family (B^e) (C a*X^m) c (parameters (coordinate K (m-7))) := by
  simp only [localPolynomial,family,parameters,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X,add_comp,C_mul_comp,pow_comp,X_comp,sum_comp,pow_mul]

theorem input_bounds (hm : 10^6*s^6 ≤ m) (he : 0 < e) (hs : e ≤ s)
    (hb : B = X ∨ B = X*(X-C τ)) :
    0 < B.natDegree ∧ 50 ≤ m ∧ 25*(e*B.natDegree) ≤ m := by
  have hs' : 0 < s := he.trans_le hs
  have h1 : s ≤ s^6 := Nat.le_self_pow (by decide) _
  have hb' : B.natDegree = 1 ∨ B.natDegree = 2 := by
    rcases hb with rfl|rfl
    · exact Or.inl natDegree_X
    right
    rw [natDegree_X_mul (X_sub_C_ne_zero τ),natDegree_X_sub_C]
  rcases hb' with h|h <;> rw [h] <;> omega

theorem paper_small_support [CharP K p] (hp : p ∣ e) (he : 0 < e) (hs : e ≤ s)
    (hm : 10^6*s^6 ≤ m) (hb : B = X ∨ B = X*(X-C τ)) (ha : a ≠ 0) (hc : c ≠ 0) :
    Fintype.card (Letters (localPolynomial B a c e m)) = B.natDegree * (e*m) ∧
    ∀ π ∈ alternatingGroup (Letters (localPolynomial B a c e m)),
      ∃ σ : Ambient K (m-7) ≃ₐ[K] Ambient K (m-7),
        (∀ j, σ (coordinate K (m-7) j) = coordinate K (m-7) j) ∧
        ∀ z : Letters (localPolynomial B a c e m), σ z.val = (π z).val := by
  obtain ⟨hB,hM,hD⟩ := input_bounds hm he hs hb
  have hp' : (e:K) = 0 := (CharP.cast_eq_zero_iff K p e).mpr hp
  let x := coordinate K (m-7)
  have hx : IsTranscendenceBasis K (low (parameters x) (m-7)) := by
    rw [parameters_low]
    exact coordinate_basis K _
  rw [localPolynomial_eq]
  constructor
  · have hd : derivative (B^e) = 0 := by rw [derivative_pow,hp',map_zero,zero_mul,zero_mul]
    have hl : m ≤ m*(e*B.natDegree) := Nat.le_mul_of_pos_right _ (Nat.mul_pos he hB)
    rw [letter_count (family_separable hd hc),
      family_degree hc (by omega : 0 < m-7) (parameters_short x)
        (by rw [natDegree_C_mul_X_pow _ a ha];omega)
        (by rw [natDegree_C_mul_X_pow _ a ha,natDegree_pow];omega),
      natDegree_C_mul_X_pow _ a ha,natDegree_pow]
    ring
  intro π hπ
  obtain ⟨σ,hσ,hπ'⟩ := section_six_alternating he hp' hB ha hc
    (parameters_short x) hx hM hD hπ
  exact ⟨σ,(fixes_parameters x σ).mp hσ,hπ'⟩

end CP20.Monodromy
