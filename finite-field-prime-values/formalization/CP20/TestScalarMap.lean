import CP20.MergeSmall
import CP20.WildLine

/-!
# Change of field and scalar in the sparse test coefficients
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Wild
variable {E K : Type} [Field E] [Field K] {A : PowerSeries E} {a : E}

theorem test_map_inv (f : E →+* K) (ha : constantCoeff A ≠ 0) :
    (PowerSeries.map f A)⁻¹ = PowerSeries.map f A⁻¹ := by
  have hn : constantCoeff (PowerSeries.map f A) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff_apply]
    exact (map_ne_zero_iff f f.injective).mpr ha
  have hu : PowerSeries.map f A * PowerSeries.map f A⁻¹ = 1 := by
    rw [← map_mul,PowerSeries.mul_inv_cancel _ ha,map_one]
  conv_lhs => rw [← mul_one (PowerSeries.map f A)⁻¹,← hu]
  rw [← mul_assoc,PowerSeries.inv_mul_cancel _ hn,one_mul]

theorem test_map (f : E →+* K) (ha : constantCoeff A ≠ 0) (W l : ℕ) :
    testValue (PowerSeries.map f A) W l = f (testValue A W l) := by
  have he : euler (PowerSeries.map f A) = PowerSeries.map f (euler A) := by
    ext n;rw [euler_coeff,coeff_map,coeff_map,euler_coeff,map_mul,map_natCast]
  rw [testValue,testValue,he,test_map_inv f ha,← map_pow,← map_pow,← map_mul,coeff_map]

theorem test_map_rev (f : E →+* K) (F : E[X]) (m : ℕ) :
    rev m (F.map f) = PowerSeries.map f (rev m F) := by
  ext n
  rw [rev,Polynomial.reflect_map,Polynomial.coeff_coe,Polynomial.coeff_map,coeff_map,rev,
    Polynomial.coeff_coe]

theorem test_scale_inv (h : a ≠ 0) (ha : constantCoeff A ≠ 0) :
    (C a*A)⁻¹ = C a⁻¹*A⁻¹ := by
  have hh : constantCoeff (C a*A) ≠ 0 := by rw [map_mul,constantCoeff_C];exact mul_ne_zero h ha
  have hu : C a*A*(C a⁻¹*A⁻¹) = 1 := by
    rw [mul_mul_mul_comm,← map_mul,mul_inv_cancel₀ h,PowerSeries.mul_inv_cancel _ ha,map_one,mul_one]
  conv_lhs => rw [← mul_one (C a*A)⁻¹,← hu]
  rw [← mul_assoc,PowerSeries.inv_mul_cancel _ hh,one_mul]

theorem test_scale (h : a ≠ 0) (ha : constantCoeff A ≠ 0) (W l : ℕ) :
    testValue (C a*A) W l = (a^3*(a⁻¹)^l)*testValue A W l := by
  have he : euler (C a*A) = C a*euler A := by
    ext n;rw [euler_coeff,coeff_C_mul,coeff_C_mul,euler_coeff,mul_assoc]
  rw [testValue,testValue,he,test_scale_inv h ha,mul_pow,mul_pow,
    mul_mul_mul_comm,← map_pow,← map_pow,← map_mul,coeff_C_mul]

end CP20.Wild
