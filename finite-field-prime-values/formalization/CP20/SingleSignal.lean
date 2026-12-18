import CP20.AnyOdd

/-!
# The two independent odd weights in the separated main term
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NontriviallyNormedField K]
variable {a : PowerSeries K} {F : K[X]} {g d v : K} {m : ℕ} {r : ℝ}

def leadingSignal (F : K[X]) (m : ℕ) (g d v : K) :=
  Polynomial.C ((g⁻¹)^2*d^2*P (rev m F) m)*Polynomial.X^(2*m-1) +
    Polynomial.C ((g⁻¹)^2*v*S (rev m F) m)*Polynomial.X^(m-1)

theorem leading_eval (hf : Allowed F (coeff 0 a) m) (hm : 0 < m) (g d v x : K) :
    (leadingSignal F m g d v).eval x =
      leadingPart (headPoly (weightLine a F m x) 0 m) m g d v := by
  rw [leadingPart,weight_head hf,rev_scale hf.degree,weight_S x (rev_ne hf.degree hm),
    weight_P x (rev_ne hf.degree hm)]
  simp only [leadingSignal,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_C]
  ring

theorem leading_odd (hm : 0 < m) (he : 2 ∣ m) (F : K[X]) (g d v : K)
    (j : ℕ) (hj : 2 ∣ j) : (leadingSignal F m g d v).coeff j = 0 := by
  rw [leadingSignal,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X_pow,ite_eq_right (by omega),ite_eq_right (by omega),add_zero]

theorem leading_unit (hm : 0 < m) (hv : ‖v‖ = 1) (hs : ‖S (rev m F) m‖ = 1) (g d : K) :
    ‖(leadingSignal F m g d v).coeff (m-1)‖ = (‖g‖⁻¹)^2 := by
  rw [leadingSignal,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X_pow,ite_eq_right (by omega),ite_eq_left rfl,zero_add,
    norm_mul,norm_mul,hs,hv,mul_one,mul_one,norm_pow,norm_inv]

theorem leading_big (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) : 1 < (‖g‖⁻¹)^2 :=
  one_lt_pow₀ ((one_lt_inv₀ hg).mpr hg') (by decide)

variable [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K 2]

theorem leading_test (hf : Allowed F (coeff 0 a) m) (hm : 0 < m) (he : 2 ∣ m)
    (hv : ‖v‖ = 1) (hs : ‖S (rev m F) m‖ = 1) (d : K)
    (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hr : r < (‖g‖⁻¹)^2) :
    ¬∃ A : PowerSeries K, Fades A ∧ ∀ x, ‖x‖ ≤ 1 →
      Near r (value A x ^ 2 + value A x)
        (leadingPart (headPoly (weightLine a F m x) 0 m) m g d v) := by
  simp only [← leading_eval hf hm,Near]
  have hh := leading_unit hm hv hs g d
  apply any_odd_test (n:=m-1) (fun j _ hj => leading_odd hm he F g d v j hj)
  · rw [hh];exact (leading_big hg hg').le
  rwa [hh]

end CP20.Tate
