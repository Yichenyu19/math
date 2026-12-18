import CP20.ArtinStable

/-!
# Removing a square coboundary or a constant from a dominant odd-term test
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2] {c : K} {n : ℕ} {r : ℝ}

theorem odd_square_test (ho : ¬2 ∣ n) (hc : 1 ≤ ‖c‖) (hr : r < ‖c‖) :
    ¬∃ A : PowerSeries K, Fades A ∧
      ∀ x, ‖x‖ ≤ 1 → ‖value A x ^ 2 + value A x - (c*x^n)^2‖ ≤ r := by
  rintro ⟨A,hA,h⟩
  apply odd_monomial_test ho hc hr
  let P : K[X] := Polynomial.C c*Polynomial.X^n
  refine ⟨A+(P:PowerSeries K),hA.add (fades_poly P),?_⟩
  intro x hx
  rw [hA.add_value (fades_poly P) hx,value_poly _ hx,show P = _ from rfl,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X,CharTwo.add_sq,
    ← add_assoc,add_sub_cancel_right,add_right_comm,← CharTwo.sub_eq_add]
  exact h x hx

theorem linear_plus_constant_test (hc : 1 ≤ ‖c‖) (hr : r < ‖c‖) (b : K) :
    ¬∃ A : PowerSeries K, Fades A ∧
      ∀ x, ‖x‖ ≤ 1 → ‖value A x ^ 2 + value A x - (b+c*x)‖ ≤ r := by
  rintro ⟨A,hA,h⟩
  apply odd_monomial_test (n:=1) (by decide) hc hr
  have h0 := h 0 (by simp)
  rw [mul_zero,add_zero] at h0
  have ht : Fades (C (value A 0)) := by rw [← Polynomial.coe_C];exact fades_poly _
  refine ⟨A-C (value A 0),hA.sub ht,?_⟩
  intro x hx
  rw [hA.sub_value ht hx,value_C,pow_one,CharTwo.sub_eq_add (value A x),CharTwo.add_sq,
    ← CharTwo.sub_eq_add (value A x ^ 2),← CharTwo.sub_eq_add (value A x)]
  rw [show value A x^2-value A 0^2+(value A x-value A 0)-c*x =
      (value A x^2+value A x-(b+c*x))-(value A 0^2+value A 0-b) by ring]
  exact (minus_bound _ _).trans (max_le (h x hx) h0)

end CP20.Tate
