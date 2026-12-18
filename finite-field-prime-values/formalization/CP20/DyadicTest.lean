import CP20.TraceParameter

/-!
# The dyadic denominator test without a binomial congruence

The target coefficient is forced by multiplying by the Frobenius
power (a + X^d)^k = a^k + X^(kd). There is no division by 2.
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Wild
variable {K : Type} [Field K] {a : K} {d k l r W b : ℕ}

def base (a : K) (d : ℕ) : PowerSeries K := C a + X^d

theorem base_const (a : K) (hd : 0 < d) : constantCoeff (base a d) = a := by
  rw [base,map_add,constantCoeff_C,map_pow,constantCoeff_X,zero_pow hd.ne',add_zero]

theorem base_trunc (a : K) (hd : 0 < d) (hl : 0 < l) (hk : l ≤ k) :
    coeff (k*d) ((base a d)^(k-l)) = 0 := by
  let F : K[X] := Polynomial.C a + Polynomial.X^d
  have h : base a d = (F : PowerSeries K) := by
    rw [show F = _ from rfl,Polynomial.coe_add,Polynomial.coe_C,Polynomial.coe_pow,
      Polynomial.coe_X];rfl
  have hn : (F^(k-l)).natDegree < k*d := by
    rw [Polynomial.natDegree_pow,show F = _ from rfl,Polynomial.natDegree_C_add,
      Polynomial.natDegree_X_pow]
    exact Nat.mul_lt_mul_of_pos_right (by omega) hd
  rw [h,← Polynomial.coe_pow,Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt hn]

variable [CharP K 2]
attribute [local instance] ps_char

theorem base_dyadic (ha : a ≠ 0) (hd : 0 < d) (hl : 0 < l) (hk : l ≤ k)
    (hp : k = 2^r) : coeff (k*d) ((base a d)⁻¹^l) ≠ 0 := by
  have h0 : constantCoeff (base a d) ≠ 0 := by rw [base_const a hd];exact ha
  have hf : (base a d)^k = C (a^k) + X^(k*d) := by
    rw [hp,base,add_pow_char_pow _ _ 2 r,← pow_mul,mul_comm d,map_pow]
  have he : (base a d)^(k-l) = (base a d)⁻¹^l * (base a d)^k := by
    conv_rhs => rw [← Nat.add_sub_of_le hk]
    rw [pow_add,← mul_assoc,← mul_pow,PowerSeries.inv_mul_cancel _ h0,one_pow,one_mul]
  have hz := base_trunc a hd hl hk
  rw [he,hf,mul_add,map_add,coeff_mul_C,coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply] at hz
  intro h
  rw [h,zero_mul,zero_add,map_pow,constantCoeff_inv] at hz
  exact (pow_ne_zero _ (inv_ne_zero h0)) hz

def odds (x : K) (b : ℕ) : PowerSeries K := X^9+C x*X^b

theorem odds_cube (x : K) (b : ℕ) :
    odds x b ^ 3 = X^27 + C x*X^(18+b) + C (x^2)*X^(9+2*b) + C (x^3)*X^(3*b) := by
  rw [odds,pow_succ,CharTwo.add_sq,map_pow,map_pow,pow_add,pow_add,pow_mul,pow_mul]
  ring

theorem choose_odds [Infinite K] {G : PowerSeries K}
    (hw : coeff W (X^(18+b)*G) ≠ 0) :
    ∃ x : K, coeff W ((odds x b)^3*G) ≠ 0 := by
  let v := fun j => coeff W (X^j*G)
  let p : K[X] := Polynomial.C (v 27) +
    Polynomial.C (v (18+b))*Polynomial.X^1 +
    Polynomial.C (v (9+2*b))*Polynomial.X^2 +
    Polynomial.C (v (3*b))*Polynomial.X^3
  have hp : p ≠ 0 := by
    intro h
    have he := congrArg (fun f : K[X] => f.coeff 1) h
    simp only [p,Polynomial.coeff_add,Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C,Polynomial.coeff_zero] at he
    exact hw (by simpa [v] using he)
  obtain ⟨x,_,hx⟩ := choose_scalar hp
  refine ⟨x,?_⟩
  suffices h : coeff W ((odds x b)^3*G) = p.eval x from h.symm ▸ hx
  rw [odds_cube,add_mul,add_mul,add_mul,map_add,map_add,map_add,
    mul_assoc (C _),mul_assoc (C _),mul_assoc (C _),coeff_C_mul,coeff_C_mul,coeff_C_mul]
  simp only [p,v,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
    Polynomial.eval_X,pow_one]
  ring

end CP20.Wild
