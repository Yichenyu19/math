import CP20.SignBounds

/-!
# Coefficientwise bounds for reciprocal polynomials, formal inverses and Euler derivatives
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] {A B : PowerSeries K} {P : K[X]} {b : ℝ} {m : ℕ}

theorem Cap.rev (h : Cap (P : PowerSeries K) b) (hm : P.natDegree ≤ m) :
    Cap (Wild.rev m P) b := by
  intro n
  rcases le_or_gt n m with hn|hn
  · rw [rev_coeff _ hn,← Polynomial.coeff_coe]
    exact h _
  have hh : (P.reflect m).natDegree < n :=
    Polynomial.natDegree_reflect_le.trans_lt (max_lt hn (hm.trans_lt hn))
  rw [Wild.rev,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt hh,norm_zero]
  exact h.nonneg

theorem rev_sub (P Q : K[X]) (m : ℕ) :
    rev m (P-Q) = rev m P - rev m Q := by
  rw [rev,rev,rev,Polynomial.reflect_sub,Polynomial.coe_sub]

variable [IsUltrametricDist K]

theorem Cap.inv (h : Cap A 1) (h0 : constantCoeff A = 1) : Cap A⁻¹ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff_inv,h0,inv_one]
    split
    · exact norm_one.le
    rw [norm_mul,norm_neg,norm_one,one_mul]
    apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro p _
    split
    next hp =>
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h _)).trans (ih _ hp)
    rw [norm_zero];exact zero_le_one

theorem Cap.euler (h : Cap A b) : Cap (Wild.euler A) b := by
  intro n
  rw [euler_coeff,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one K _)).trans (h _)

theorem Cap.unit_mul (h : Cap A 1) (hg : Cap B b) : Cap (A*B) b := by
  simpa only [one_mul] using h.mul hg

theorem Cap.mul_unit (h : Cap A b) (hg : Cap B 1) : Cap (A*B) b := by
  simpa only [mul_one] using h.mul hg

end CP20.Tate
