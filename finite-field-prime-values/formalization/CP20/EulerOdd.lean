import CP20.SheetJets
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Euler derivative and odd extraction in the reciprocal variable
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Wild
variable {K : Type} [Field K] {A B : PowerSeries K} {n m : ℕ}

def euler (A : PowerSeries K) := X * derivative A
def rev (n : ℕ) (F : K[X]) : PowerSeries K := (F.reflect n : K[X])

theorem euler_coeff (A : PowerSeries K) (n : ℕ) : coeff n (euler A) = coeff n A * n := by
  cases n with
  | zero => simp [euler]
  | succ n => rw [euler,coeff_succ_X_mul,coeff_derivative,Nat.cast_succ]

theorem euler_mul (A B : PowerSeries K) :
    euler (A*B) = euler A*B + A*euler B := by
  rw [euler,euler,euler,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem euler_add (A B : PowerSeries K) :
    euler (A+B) = euler A + euler B := by rw [euler,euler,euler,map_add,mul_add]

theorem euler_C (x : K) : euler (C x) = 0 := by rw [euler,derivative_C,mul_zero]

theorem euler_Xpow (m : ℕ) : euler ((X : PowerSeries K)^m) = C (m:K)*X^m := by
  ext n
  rw [euler_coeff,coeff_C_mul,coeff_X_pow]
  split
  · subst n;rw [one_mul,mul_one]
  rw [zero_mul,mul_zero]

theorem rev_mul {F G : K[X]} (hf : F.natDegree ≤ m) (hg : G.natDegree ≤ n) :
    rev (m+n) (F*G) = rev m F*rev n G := by
  rw [rev,rev,rev,Polynomial.reflect_mul _ _ hf hg,Polynomial.coe_mul]

theorem rev_X (n : ℕ) : rev n ((Polynomial.X : K[X])^n) = 1 := by
  rw [rev,Polynomial.reflect_monomial,Polynomial.revAt_le le_rfl,Nat.sub_self,pow_zero,
    Polynomial.coe_one]

theorem rev_coeff (F : K[X]) (hn : n ≤ m) : coeff n (rev m F) = F.coeff (m-n) := by
  rw [rev,Polynomial.coeff_coe,Polynomial.coeff_reflect,Polynomial.revAt_le hn]

theorem rev_const {F : K[X]} (h : F.natDegree = m) :
    constantCoeff (rev m F) = F.leadingCoeff := by
  rw [← coeff_zero_eq_constantCoeff_apply,rev_coeff _ (Nat.zero_le _),Nat.sub_zero,← h]
  rfl

variable [CharP K 2]

theorem ps_char (K : Type) [Field K] [CharP K 2] : CharP (PowerSeries K) 2 :=
  charP_of_injective_ringHom PowerSeries.C_injective _

attribute [local instance] ps_char

theorem odd_part (hn : ¬2 ∣ n) (A : PowerSeries K) : coeff n (euler A) = coeff n A := by
  have he : (n:K) = 1 := by
    obtain ⟨j,hj⟩ : ∃ j, n = 2*j+1 := ⟨n/2,by omega⟩
    rw [hj,Nat.cast_add,(CharP.cast_eq_zero_iff K 2 _).mpr (dvd_mul_right 2 j),
      Nat.cast_one,zero_add]
  rw [euler_coeff,he,mul_one]

theorem odd_square (hn : ¬2 ∣ n) (A B : PowerSeries K) :
    coeff n (A*B^2) = coeff n (euler A*B^2) := by
  rw [← odd_part hn (A*B^2),euler_mul,sq,euler_mul,mul_comm (euler B),
    CharTwo.add_self_eq_zero,mul_zero,add_zero]

theorem euler_rev (F : K[X]) (hm : 2 ∣ m) (hp : 0 < m) (hf : F.natDegree ≤ m) :
    rev (m-1) (Polynomial.derivative F) = euler (rev m F) := by
  ext n
  rw [euler_coeff]
  by_cases hn : n < m
  · rw [rev_coeff _ (show n ≤ m-1 by omega),rev_coeff _ hn.le,Polynomial.coeff_derivative,
      show m-1-n+1 = m-n by omega,← Nat.cast_succ,show (m-1-n).succ = m-n by omega,
      Nat.cast_sub hn.le,(CharP.cast_eq_zero_iff K 2 _).mpr hm,zero_sub,CharTwo.neg_eq]
  have h1 : (Polynomial.derivative F).natDegree ≤ m-1 :=
    (Polynomial.natDegree_derivative_le F).trans (Nat.sub_le_sub_right hf _)
  have h2 : (Polynomial.reflect (m-1) (Polynomial.derivative F)).natDegree < n :=
    Polynomial.natDegree_reflect_le.trans_lt (max_lt (by omega) (by omega))
  rw [rev,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt h2]
  rcases eq_or_lt_of_le (not_lt.mp hn) with he|he
  · rw [← he,(CharP.cast_eq_zero_iff K 2 _).mpr hm,mul_zero]
  have h3 : (Polynomial.reflect m F).natDegree < n :=
    Polynomial.natDegree_reflect_le.trans_lt (max_lt he (hf.trans_lt he))
  rw [rev,Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt h3,zero_mul]

end CP20.Wild
