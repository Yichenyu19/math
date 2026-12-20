import CP20.ReciprocalNorm

/-!
# Exact linearization of the reciprocal logarithmic derivative
-/
noncomputable section
open PowerSeries
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] {A B : PowerSeries K} {b : ℝ}

theorem log_identity (ha : constantCoeff A = 1) (hb : constantCoeff B = 1) :
    euler B * B⁻¹ - euler A * A⁻¹ - euler ((B-A)*A⁻¹) =
      -(euler ((B-A)*A⁻¹) * (B-A) * B⁻¹) := by
  let Z := (B-A)*A⁻¹
  have ia := PowerSeries.inv_mul_cancel A (ha.trans_ne one_ne_zero)
  have ib := PowerSeries.inv_mul_cancel B (hb.trans_ne one_ne_zero)
  have hz : A*Z = B-A := by rw [show Z = _ from rfl,mul_comm A,mul_assoc,ia,mul_one]
  have hz' : A + A*Z = B := by rw [hz,add_sub_cancel]
  have h1 : euler B = euler A + (euler A * Z + A * euler Z) := by
    conv_lhs => rw [← hz',euler_add,euler_mul]
  have h2 : euler A * A⁻¹ * B = euler A + euler A * Z := by
    rw [← hz',mul_add,← mul_assoc _ A Z,mul_assoc _ A⁻¹ A,ia,mul_one]
  apply mul_right_cancel₀ (show B ≠ 0 from fun h => by rw [h,mul_zero] at ib;exact zero_ne_one ib)
  change (euler B * B⁻¹ - euler A * A⁻¹ - euler Z)*B = -(euler Z*(B-A)*B⁻¹)*B
  rw [sub_mul,sub_mul,mul_assoc _ B⁻¹ B,ib,mul_one,h2,neg_mul,mul_assoc _ B⁻¹ B,ib,mul_one,h1]
  ring

variable [IsUltrametricDist K]

theorem log_response (ha : Cap A 1) (hb : Cap B 1) (ha' : constantCoeff A = 1)
    (hb' : constantCoeff B = 1) (he : Cap (B-A) b) :
    Cap (euler B * B⁻¹ - euler A * A⁻¹ - euler ((B-A)*A⁻¹)) (b^2) := by
  rw [log_identity ha' hb',sq]
  exact (((he.mul_unit (ha.inv ha')).euler.mul he).mul_unit (hb.inv hb')).neg

end CP20.Tate
