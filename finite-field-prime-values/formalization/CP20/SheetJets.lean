import CP20.SheetMoments
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Actual Taylor series of the sheet labels

The sign condition is a series identity, not just equality at a point.
-/
noncomputable section
open Finset PowerSeries
namespace CP20.Wild
variable {K ι : Type} [Field K] {Y : ι → PowerSeries K} {H : Finset ι}

def J (Y : ι → PowerSeries K) (j : ℕ) (a : ι) := coeff j (Y a)
def Vseries (Y : ι → PowerSeries K) (H : Finset ι) :=
  ∑ a ∈ H, Y a * ((derivative (Y a))⁻¹)^2
def Dseries (Y : ι → PowerSeries K) (H : Finset ι) :=
  ∑ a ∈ H, (derivative (Y a))⁻¹

theorem c_zero (f : PowerSeries K) : constantCoeff (derivative f) = coeff 1 f := by
  rw [← coeff_zero_eq_constantCoeff_apply,coeff_derivative]
  simp

theorem first_prod (f g : PowerSeries K) :
    coeff 1 (f*g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]
  simp [sum_range_succ]

theorem second_prod (f g : PowerSeries K) :
    coeff 2 (f*g) = coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g +
      coeff 2 f * coeff 0 g := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i f * coeff j g)]
  simp [sum_range_succ]

theorem V_constant : constantCoeff (Vseries Y H) = V (J Y 0) (J Y 1) H := by
  simp [Vseries,V,J,map_sum,constantCoeff_inv,c_zero,coeff_zero_eq_constantCoeff_apply,
    div_eq_mul_inv]

theorem D_constant : constantCoeff (Dseries Y H) = D (J Y 1) H := by
  simp [Dseries,D,J,map_sum,constantCoeff_inv,c_zero]

variable [CharP K 2]

theorem first_inv_zero (f : PowerSeries K) (hc : coeff 1 f ≠ 0) :
    coeff 1 (derivative f)⁻¹ = 0 := by
  have he := congrArg (coeff 1) (PowerSeries.inv_mul_cancel (derivative f)
    (by rw [c_zero]; exact hc))
  rw [first_prod,coeff_derivative,Nat.cast_one,CharTwo.add_self_eq_zero (1:K),mul_zero,mul_zero,zero_add,
    coeff_zero_eq_constantCoeff_apply,c_zero,coeff_one,ite_eq_right (by decide)] at he
  exact (mul_eq_zero.mp he).resolve_right hc

theorem V_derivative (hc : ∀ a ∈ H, J Y 1 a ≠ 0) :
    derivative (Vseries Y H) = Dseries Y H := by
  unfold Vseries Dseries
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro a ha
  have h : constantCoeff (derivative (Y a)) ≠ 0 := by rw [c_zero];exact hc a ha
  have hs (g : PowerSeries K) : derivative (g^2) = 0 := by
    rw [sq,Derivation.leibniz]
    ext i
    rw [map_add,CharTwo.add_self_eq_zero,map_zero]
  rw [Derivation.leibniz,hs,smul_zero,zero_add,smul_eq_mul,pow_two,mul_assoc,
    PowerSeries.inv_mul_cancel _ h,mul_one]

theorem V_second (hc : ∀ a ∈ H, J Y 1 a ≠ 0) :
    coeff 2 (Vseries Y H) = V (J Y 2) (J Y 1) H := by
  unfold Vseries V
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro a ha
  have h := first_inv_zero (Y a) (hc a ha)
  rw [second_prod,pow_two,second_prod,first_prod,h]
  simp only [zero_mul,mul_zero,add_zero]
  rw [mul_comm (coeff 0 (derivative (Y a))⁻¹) (coeff 2 _),CharTwo.add_self_eq_zero,mul_zero,zero_add,
    coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_inv,c_zero]
  rw [J,J,div_eq_mul_inv,← inv_pow,pow_two]

theorem sheet_admissible (hc : ∀ a ∈ H, J Y 1 a ≠ 0) (hv : Vseries Y H = 0) :
    Admissible (J Y 0) (J Y 1) H ∧ Dseries Y H = 0 ∧ D (J Y 1) H = 0 ∧
      V (J Y 2) (J Y 1) H = 0 := by
  have hd : Dseries Y H = 0 := by rw [← V_derivative hc,hv,map_zero]
  rw [Admissible,← V_constant,← D_constant,← V_second hc,hv,hd]
  simp

theorem sheet_first (hy : Set.InjOn (J Y 0) H) (hc : ∀ a ∈ H, J Y 1 a ≠ 0)
    (hh : H.Nonempty) (hv : Vseries Y H = 0) :
    ∃! i, First (J Y 0) (J Y 1) H i :=
  first_moment hy hc hh (sheet_admissible hc hv).2.2.1

end CP20.Wild
