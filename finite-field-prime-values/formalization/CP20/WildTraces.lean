import CP20.TraceExpansion

/-!
# Section 7: P, S and all T traces, with multiplicities
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Wild
variable {K : Type} [Field K] {F : K[X]} {A : PowerSeries K}
variable {l : List K} {m n j r i : ℕ} {y : K}

def P (A : PowerSeries K) (m : ℕ) := coeff (2*m-1) ((euler A)^3*A⁻¹)
def S (A : PowerSeries K) (m : ℕ) := coeff (m-1) ((euler A)^3*(A⁻¹)^2)
def Tzero (A : PowerSeries K) (m : ℕ) := coeff m ((euler A)^2*A⁻¹)
def Tcoeff (A : PowerSeries K) (m j i : ℕ) :=
  term ((euler A)^3) (A^2) (2^j+(m-1)) (2*m) i

theorem Tcoeff_eq (A : PowerSeries K) (m j i : ℕ) :
    Tcoeff A m j i =
      if 2*m*i ≤ 2^j+(m-1) then
        coeff (2^j+(m-1)-2*m*i) ((euler A)^3*(A⁻¹)^(2*i+2))
      else 0 := by
  rw [Tcoeff,term,← PowerSeries.inv_pow,← pow_mul,mul_add,mul_one]

theorem Tcoeff_early (A : PowerSeries K) (hp : 0 < m) (hi : 0 < i)
    (hj : 2^j ≤ (2*i-1)*m) : Tcoeff A m j i = 0 := by
  rw [Nat.sub_mul,one_mul,mul_comm (2*i),← mul_assoc,mul_comm m 2] at hj
  have hx := Nat.mul_le_mul_left m (show 1 ≤ 2*i by omega)
  rw [mul_one,← mul_assoc,mul_comm m 2] at hx
  rw [Tcoeff_eq,ite_eq_right (by omega)]

variable [CharP K 2]
attribute [local instance] ps_char

theorem affine_weighted (ha : constantCoeff A ≠ 0) (hp : 0 < m) (y : K) :
    coeff (2*m-1) ((euler A)^3*(level A m y)⁻¹) = P A m + y*S A m := by
  rw [level_expansion ha hp y _ (show 2*m-1 < m*2 by omega),sum_range_succ,
    sum_range_one,pow_zero,one_mul,pow_one,term,term,mul_zero,mul_one,
    ite_eq_left (by omega),ite_eq_left (by omega),Nat.sub_zero,pow_one,
    show 2*m-1-m = m-1 by omega]
  rfl

theorem invariant_S (ha : constantCoeff A ≠ 0) (hp : 0 < m) (he : 2 ∣ m) (y : K) :
    coeff (m-1) ((euler A)^2*(level A m y)⁻¹) = S A m := by
  rw [odd_reciprocal ha hp he y (by omega : ¬2 ∣ m-1)]
  have hh : constantCoeff (A^2) ≠ 0 := by rw [map_pow];exact pow_ne_zero _ ha
  rw [level_expansion hh (by omega : 0 < 2*m) (y^2) _ (show m-1 < 2*m*1 by omega),
    sum_range_one,pow_zero,one_mul,term,mul_zero,ite_eq_left (Nat.zero_le _),Nat.sub_zero,
    pow_one,← PowerSeries.inv_pow]
  rfl

theorem invariant_Tzero (ha : constantCoeff A ≠ 0) (hp : 0 < m) (y : K) :
    coeff m ((euler A)^2*(level A m y)⁻¹) = Tzero A m := by
  have h0 : constantCoeff ((euler A)^2*(A⁻¹)^(1+1)) = 0 := by simp [euler]
  rw [level_expansion ha hp y _ (show m < m*2 by omega),sum_range_succ,sum_range_one,
    pow_zero,one_mul,pow_one,term,term,mul_zero,mul_one,ite_eq_left le_rfl,
    ite_eq_left (Nat.zero_le _),Nat.sub_zero,Nat.sub_self,pow_one,coeff_zero_eq_constantCoeff_apply,
    h0,mul_zero,add_zero]
  rfl

variable [IsAlgClosed K]

theorem P_trace (hl : (↑l : Multiset K) = (F-Polynomial.C y).roots)
    (hm : F.natDegree = m) (hp : 0 < m) (he : 2 ∣ m) :
    (l.map fun x => x*(Polynomial.derivative F |>.eval x)^2).sum =
      P (rev m F) m + y*S (rev m F) m := by
  rw [← affine_weighted (rev_ne hm hp) hp y,← trace_weighted hl hm hp he]
  simp [evalSum]

theorem S_trace (hl : (↑l : Multiset K) = (F-Polynomial.C y).roots)
    (hm : F.natDegree = m) (hp : 0 < m) (he : 2 ∣ m) :
    (l.map fun x => (Polynomial.derivative F).eval x).sum = S (rev m F) m := by
  have hh := trace_shift hl hm hp he 0
  rw [pow_zero,one_mul,zero_add,invariant_S (rev_ne hm hp) hp he] at hh
  exact hh

theorem Tzero_trace (hl : (↑l : Multiset K) = (F-Polynomial.C y).roots)
    (hm : F.natDegree = m) (hp : 0 < m) (he : 2 ∣ m) :
    (l.map fun x => x*(Polynomial.derivative F).eval x).sum = Tzero (rev m F) m := by
  have hh := trace_shift hl hm hp he 1
  rw [pow_one,show 1+(m-1) = m by omega,invariant_Tzero (rev_ne hm hp) hp] at hh
  simpa [evalSum] using hh

theorem T_trace (hl : (↑l : Multiset K) = (F-Polynomial.C y).roots)
    (hm : F.natDegree = m) (hp : 0 < m) (he : 2 ∣ m)
    (hj : 0 < j) (hr : 2^j+(m-1) < 2*m*r) :
    (l.map fun x => x^(2^j)*(Polynomial.derivative F).eval x).sum =
      ∑ i ∈ range r, y^(2*i)*Tcoeff (rev m F) m j i := by
  have hh := trace_shift hl hm hp he (2^j)
  have hn : ¬2 ∣ 2^j+(m-1) := by
    have hd : 2 ∣ 2^j := dvd_pow_self 2 hj.ne'
    omega
  have ha := rev_ne hm hp
  have hs : constantCoeff ((rev m F)^2) ≠ 0 := by rw [map_pow];exact pow_ne_zero _ ha
  rw [odd_reciprocal ha hp he y hn,level_expansion hs (by omega) (y^2) _ hr] at hh
  simpa only [evalSum,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,pow_mul,
    Tcoeff] using hh

end CP20.Wild
