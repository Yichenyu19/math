import CP20.DiscFactors
import CP20.EulerOdd
import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Even series and projection of coefficient bounds in characteristic two
-/
noncomputable section
open IsUltrametricDist PowerSeries Filter Topology Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild (euler euler_coeff euler_mul euler_add odd_part)
variable {K : Type} [NormedField K] {W U A B : PowerSeries K} {P : K[X]}
variable {d : ℕ} {b η : ℝ}

abbrev twice (A : PowerSeries K) := expand 2 (by decide) A
def evenPart (A : PowerSeries K) := A - euler A

theorem twice_poly (P : K[X]) :
    twice (P : PowerSeries K) = (Polynomial.expand K 2 P : K[X]) := by
  ext n
  rw [twice,coeff_expand,Polynomial.coeff_coe,Polynomial.coeff_coe,
    Polynomial.coeff_expand (by decide)]

theorem Cap.twice_bound (h : Cap A b) : Cap (twice A) b := by
  intro n
  rw [twice,coeff_expand]
  split
  · exact h _
  rw [norm_zero]
  exact h.nonneg

theorem Fades.twice_bound (h : Fades A) : Fades (twice A) := by
  rw [Fades,Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp h ε hε
  refine ⟨2*N,fun n hn => ?_⟩
  rw [twice,coeff_expand]
  split
  · exact hN _ (by omega)
  rw [dist_self]
  exact hε

theorem Distinguished.twice_monic (h : Distinguished W d) : Distinguished (twice W) (2*d) where
  bounded := h.bounded.twice_bound
  top := by rw [twice,coeff_expand_mul,h.top]
  high := by
    intro i hi
    rw [twice,coeff_expand]
    split
    · apply h.high;omega
    rfl

theorem Prepared.twice_prepared (h : Prepared W U d η) :
    Prepared (twice W) (twice U) (2*d) η where
  monic := h.monic.twice_monic
  unit := by rw [twice,constantCoeff_expand,h.unit]
  tail := by
    intro i hi
    rw [twice,coeff_expand]
    split
    · apply h.tail;omega
    rw [norm_zero];exact h.nonneg
  vanish := h.vanish.twice_bound
  small := h.small
  nonneg := h.nonneg

variable [CharP K 2]

theorem deriv_twice (A : PowerSeries K) : derivative (twice A) = 0 := by
  ext n
  rw [coeff_derivative,← Nat.cast_succ,map_zero]
  by_cases h : 2 ∣ n.succ
  · rw [(CharP.cast_eq_zero_iff K 2 _).mpr h,mul_zero]
  rw [twice,coeff_expand_of_not_dvd _ _ _ h,zero_mul]

theorem euler_twice (A : PowerSeries K) : euler (twice A) = 0 := by
  rw [euler,deriv_twice,mul_zero]

theorem coeff_even (A : PowerSeries K) (n : ℕ) :
    coeff n (evenPart A) = if 2 ∣ n then coeff n A else 0 := by
  rw [evenPart,map_sub]
  split
  next h =>
    rw [euler_coeff,(CharP.cast_eq_zero_iff K 2 _).mpr h,mul_zero,sub_zero]
  next h => rw [odd_part h,sub_self]

theorem Cap.even_bound (h : Cap A b) : Cap (evenPart A) b := by
  intro n
  rw [coeff_even]
  split
  · exact h _
  rw [norm_zero]
  exact h.nonneg

theorem Fades.even_bound (h : Fades A) : Fades (evenPart A) := by
  apply squeeze_zero_norm _ (tendsto_zero_iff_norm_tendsto_zero.mp h)
  intro n
  rw [coeff_even]
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

theorem Low.even_bound (h : Low A d) : Low (evenPart A) d := by
  intro n hn
  rw [coeff_even,h n hn,ite_self]

omit [CharP K 2] in
theorem even_sub (A B : PowerSeries K) : evenPart (A-B) = evenPart A-evenPart B := by
  rw [evenPart,evenPart,evenPart,euler,euler,euler,map_sub,mul_sub]
  ring

theorem even_linear (L R U W : PowerSeries K) :
    evenPart (L*twice U+twice W*R) = evenPart L*twice U + twice W*evenPart R := by
  rw [evenPart,evenPart,evenPart,euler_add,euler_mul,euler_mul,euler_twice,euler_twice]
  ring

omit [CharP K 2] in
theorem even_linear_term (c : K) : evenPart (C c*X) = 0 := by
  rw [evenPart,euler,Derivation.leibniz,derivative_X,derivative_C,smul_zero,add_zero,
    smul_eq_mul,mul_one,mul_comm X,sub_self]

end CP20.Tate
