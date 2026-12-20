import CP20.WildTraces
import CP20.BreakRadii

/-!
# Weighted homogeneity and the first possible nonzero sheet trace
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Wild
variable {K ι : Type} [Field K] {A : PowerSeries K}
variable {H : Finset ι} {y c : ι → K} {m n j i : ℕ}

theorem rescale_euler (x : K) (A : PowerSeries K) :
    euler (rescale x A) = rescale x (euler A) := by
  ext n
  rw [euler_coeff,coeff_rescale,coeff_rescale,euler_coeff,mul_assoc]

theorem rescale_inverse (x : K) (ha : constantCoeff A ≠ 0) :
    (rescale x A)⁻¹ = rescale x (A⁻¹) := by
  have hn : constantCoeff (rescale x A) ≠ 0 := by
    rwa [← coeff_zero_eq_constantCoeff_apply,coeff_rescale,pow_zero,one_mul,
      coeff_zero_eq_constantCoeff_apply]
  have hh : rescale x A * rescale x (A⁻¹) = 1 := by rw [← map_mul,PowerSeries.mul_inv_cancel _ ha,map_one]
  calc
    _ = (rescale x A)⁻¹ * (rescale x A * rescale x (A⁻¹)) := by rw [hh,mul_one]
    _ = _ := by rw [← mul_assoc,PowerSeries.inv_mul_cancel _ hn,one_mul]

theorem weight_P (x : K) (ha : constantCoeff A ≠ 0) (m : ℕ) :
    P (rescale x A) m = x^(2*m-1)*P A m := by
  rw [P,P,rescale_euler,rescale_inverse x ha,← map_pow,← map_mul,coeff_rescale]

theorem weight_S (x : K) (ha : constantCoeff A ≠ 0) (m : ℕ) :
    S (rescale x A) m = x^(m-1)*S A m := by
  rw [S,S,rescale_euler,rescale_inverse x ha,← map_pow,← map_pow,← map_mul,coeff_rescale]

def weight (m j i : ℕ) := 2^j+(m-1)-2*m*i

theorem weight_T (x : K) (ha : constantCoeff A ≠ 0) (m j i : ℕ) :
    Tcoeff (rescale x A) m j i = x^(weight m j i)*Tcoeff A m j i := by
  rw [Tcoeff_eq,Tcoeff_eq]
  split
  · rw [rescale_euler,rescale_inverse x ha,← map_pow,← map_pow,← map_mul,coeff_rescale]
    rfl
  rw [mul_zero]

theorem weight_odd (he : 2 ∣ m) (hp : 0 < m) (hj : 0 < j) (hw : 2*m*i ≤ 2^j+(m-1)) :
    ¬2 ∣ weight m j i := by
  have hh := dvd_pow_self 2 hj.ne'
  have hd : 2 ∣ 2*m*i := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  unfold weight
  omega

theorem weight_jump (hp : 0 < m) (hi : 0 < i) :
    2*m*i ≤ 2^(jump m i)+(m-1) := by
  have h := jump_gt m i
  rw [Nat.sub_mul,one_mul,mul_comm (2*i),← mul_assoc,mul_comm m 2] at h
  have hm := Nat.mul_le_mul_left m (show 1 ≤ 2*i by omega)
  rw [mul_one,← mul_assoc,mul_comm m 2] at hm
  omega

theorem weighted_sheets (y c : ι → K) (H : Finset ι) (A : PowerSeries K) (m j n : ℕ) :
    (∑ a ∈ H, (∑ r ∈ range n, y a^(2*r)*Tcoeff A m j r)/c a) =
      ∑ r ∈ range n, M y c H r*Tcoeff A m j r := by
  simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [M,Finset.sum_mul]
  exact Finset.sum_congr rfl (fun a _ => by rw [div_eq_mul_inv];ring)

theorem earlier_vanish (hi : First y c H i) (hp : 0 < m) (hj : j < jump m i)
    (A : PowerSeries K) (n : ℕ) :
    (∑ a ∈ H, (∑ r ∈ range n, y a^(2*r)*Tcoeff A m j r)/c a) = 0 := by
  rw [weighted_sheets]
  apply Finset.sum_eq_zero
  intro r _
  rcases lt_or_ge r i with h|h
  · rw [hi.lower r h,zero_mul]
  rw [Tcoeff_early A hp (hi.pos.trans_le h) (jump_min (hj.trans_le (jump_mono m h))),mul_zero]

end CP20.Wild
