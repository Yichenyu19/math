import CP20.LogResponse

/-!
# Polynomial test and its linear variation, in reciprocal coordinates
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] {W V U : K[X]} {d k : ℕ}

def tracePoly (W U : K[X]) : K[X] := Polynomial.X * (Polynomial.derivative W * U)^2

def responsePoly (W V U : K[X]) : K[X] := (V-W) * Polynomial.derivative W * U^2

theorem rev_two (h : U.natDegree ≤ k) : rev (2*k) (U^2) = (rev k U)^2 := by
  rw [two_mul,sq,sq,rev_mul h h]

theorem rev_variable : rev 1 (Polynomial.X : K[X]) = 1 := by
  simpa only [pow_one] using rev_X (K:=K) 1

variable [CharP K 2]

theorem rev_trace (hd : 0 < d) (he : 2 ∣ d) (hw : W.natDegree ≤ d)
    (hu : U.natDegree ≤ k) :
    (tracePoly W U).natDegree ≤ 1+2*(d-1+k) ∧
    rev (1+2*(d-1+k)) (tracePoly W U) = (euler (rev d W)*rev k U)^2 := by
  have hw' := (Polynomial.natDegree_derivative_le W).trans (Nat.sub_le_sub_right hw 1)
  have h1 : (Polynomial.derivative W * U).natDegree ≤ d-1+k :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add hw' hu)
  have h2 : ((Polynomial.derivative W * U)^2).natDegree ≤ 2*(d-1+k) :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1)
  unfold tracePoly
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add Polynomial.natDegree_X.le h2),?_⟩
  rw [rev_mul Polynomial.natDegree_X.le h2,rev_variable,one_mul,rev_two h1,rev_mul hw' hu,
    euler_rev W he hd hw]

theorem rev_response (hd : 0 < d) (he : 2 ∣ d) (hw : W.natDegree ≤ d)
    (hv : V.natDegree ≤ d) (hu : U.natDegree ≤ k) :
    (responsePoly W V U).natDegree ≤ 1+2*(d-1+k) ∧
    rev (1+2*(d-1+k)) (responsePoly W V U) =
      (rev d V - rev d W) * euler (rev d W) * rev k U ^ 2 := by
  have hw' := (Polynomial.natDegree_derivative_le W).trans (Nat.sub_le_sub_right hw 1)
  have h₀ : (V-W).natDegree ≤ d := (Polynomial.natDegree_sub_le V W).trans (max_le hv hw)
  have h1 : ((V-W)*Polynomial.derivative W).natDegree ≤ d+(d-1) :=
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add h₀ hw')
  have h2 : (U^2).natDegree ≤ 2*k :=
    Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ hu)
  rw [show 1+2*(d-1+k) = d+(d-1)+2*k by omega]
  unfold responsePoly
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 h2),?_⟩
  rw [rev_mul h1 h2,rev_mul h₀ hw',rev_sub,rev_two hu,euler_rev W he hd hw]

end CP20.Tate
