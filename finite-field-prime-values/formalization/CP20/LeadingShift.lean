import CP20.Isolate

/-!
# A constant contribution from the other cluster cannot mask an odd weight
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {a : PowerSeries K} {F : K[X]} {g v : K} {m : ℕ} {r : ℝ}

theorem leading_test_shift (hf : Allowed F (coeff 0 a) m) (hm : 2 ≤ m) (he : 2 ∣ m)
    (hv : ‖v‖ = 1) (hs : ‖S (rev m F) m‖ = 1) (d c : K)
    (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hr : r < (‖g‖⁻¹)^2) :
    ¬∃ A : PowerSeries K, Fades A ∧ ∀ x, ‖x‖ ≤ 1 →
      Near r (value A x ^ 2 + value A x)
        (leadingPart (headPoly (weightLine a F m x) 0 m) m g d v + c) := by
  let Q := leadingSignal F m g d v + Polynomial.C c
  have hh (i) (hi : m-1 ≤ i) : Q.coeff i = (leadingSignal F m g d v).coeff i := by
    rw [Polynomial.coeff_add,Polynomial.coeff_C,ite_eq_right (by omega),add_zero]
  have hq := leading_unit (by omega : 0 < m) hv hs g d
  have hq' : ‖Q.coeff (m-1)‖ = (‖g‖⁻¹)^2 := by rw [hh _ le_rfl,hq]
  intro h
  refine any_odd_test (n:=m-1) (Q:=Q)
    (fun j hj h' => (hh _ hj).trans (leading_odd (by omega) he _ _ _ _ j h'))
    ((leading_big hg hg').le.trans_eq hq'.symm) (hr.trans_eq hq'.symm) ?_
  obtain ⟨A,hA,h⟩ := h
  refine ⟨A,hA,?_⟩
  intro x hx
  rw [Polynomial.eval_add,Polynomial.eval_C,leading_eval hf (by omega)]
  exact h x hx

end CP20.Tate
