import CP20.LevelTrace

/-!
# Exact finite expansion in the target value

Every coefficient uses only finitely many terms. No hypothesis
about the size of the target y is imposed.
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Wild
variable {K : Type} [Field K] [CharP K 2] {A : PowerSeries K} {m n r : ℕ}

attribute [local instance] ps_char

def term (G A : PowerSeries K) (n m i : ℕ) :=
  if m*i ≤ n then coeff (n-m*i) (G*(A⁻¹)^(i+1)) else 0

omit [CharP K 2] in
theorem series_expansion (U V R G : PowerSeries K) (h : V = U + U*V*R) (r : ℕ) :
    G*V = (∑ i ∈ range r, G*U^(i+1)*R^i) + G*U^r*V*R^r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he : G*U^r*V*R^r = G*U^(r+1)*R^r + G*U^(r+1)*V*R^(r+1) := by
      conv_lhs => rw [h]
      rw [pow_succ,pow_succ]
      ring
    rw [ih,he,sum_range_succ,add_assoc]

omit [CharP K 2] in
theorem level_ne (ha : constantCoeff A ≠ 0) (hp : 0 < m) (y : K) :
    constantCoeff (level A m y) ≠ 0 := by rw [level_const _ hp];exact ha

theorem resolvent (ha : constantCoeff A ≠ 0) (hp : 0 < m) (y : K) :
    (level A m y)⁻¹ = A⁻¹ + A⁻¹*(level A m y)⁻¹*(C y*X^m) := by
  have hu := PowerSeries.inv_mul_cancel A ha
  have hv := PowerSeries.inv_mul_cancel _ (level_ne ha hp y)
  have hx : A⁻¹*(level A m y)⁻¹*(C y*X^m) = A⁻¹ + (level A m y)⁻¹ := by
    calc
      _ = A⁻¹*((level A m y)⁻¹*level A m y) + (level A m y)⁻¹*(A⁻¹*A) := by
        rw [← mul_assoc A⁻¹ _ (level A m y),← mul_assoc (level A m y)⁻¹ A⁻¹ A,
          mul_comm (level A m y)⁻¹ A⁻¹,level,mul_add,add_right_comm,
          CharTwo.add_self_eq_zero,zero_add]
      _ = _ := by rw [hv,hu,mul_one,mul_one]
  rw [hx,← add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem level_expansion (ha : constantCoeff A ≠ 0) (hp : 0 < m) (y : K)
    (G : PowerSeries K) (hn : n < m*r) :
    coeff n (G*(level A m y)⁻¹) = ∑ i ∈ range r, y^i * term G A n m i := by
  rw [series_expansion _ _ _ _ (resolvent ha hp y) r,map_add,map_sum,
    mul_pow (C y),← pow_mul X,mul_comm m r,← mul_assoc,
    coeff_mul_X_pow',ite_eq_right (by rw [mul_comm];exact not_le.mpr hn),add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [mul_pow (C y),← pow_mul X,← map_pow,← mul_assoc,coeff_mul_X_pow',term]
  split
  · rw [coeff_mul_C,mul_comm]
  rw [mul_zero]

theorem odd_reciprocal (ha : constantCoeff A ≠ 0) (hp : 0 < m) (he : 2 ∣ m)
    (y : K) (hn : ¬2 ∣ n) :
    coeff n ((euler A)^2*(level A m y)⁻¹) =
      coeff n ((euler A)^3*(level (A^2) (2*m) (y^2))⁻¹) := by
  let B := level A m y
  have h1 : B*B⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (level_ne ha hp y)
  have h2 : level (A^2) (2*m) (y^2) = B^2 := by
    rw [show B = level A m y from rfl,level,level,CharTwo.add_sq,mul_pow,
      map_pow,← pow_mul,mul_comm 2 m]
  have h3 : (euler A)^2*B⁻¹ = B*(euler A*B⁻¹)^2 := by
    calc
      _ = (B*B⁻¹)*((euler A)^2*B⁻¹) := by rw [h1,one_mul]
      _ = _ := by ring
  have h4 : euler B = euler A := euler_level A he y
  rw [h2,← PowerSeries.inv_pow]
  change coeff n ((euler A)^2*B⁻¹) = _
  rw [h3,odd_square hn,h4,mul_pow,← mul_assoc,← pow_succ']

end CP20.Wild
