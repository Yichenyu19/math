import CP20.RootTrace

/-!
# Specialized reciprocal traces for the wild polynomial
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Wild
variable {K : Type} [Field K] {F G : K[X]} {m d : ℕ} {l : List K} {y : K}

def level (A : PowerSeries K) (m : ℕ) (y : K) := A + C y*X^m

theorem level_const (A : PowerSeries K) (hp : 0 < m) (y : K) :
    constantCoeff (level A m y) = constantCoeff A := by
  rw [level,map_add,map_mul,map_pow,constantCoeff_X,zero_pow hp.ne',mul_zero,add_zero]

theorem rev_ne {F : K[X]} (hm : F.natDegree = m) (hp : 0 < m) :
    constantCoeff (rev m F) ≠ 0 := by
  rw [rev_const hm]
  exact Polynomial.leadingCoeff_ne_zero.mpr (fun h => by
    rw [h,Polynomial.natDegree_zero] at hm;omega)

variable [CharP K 2]
attribute [local instance] ps_char

theorem level_rev (F : K[X]) (m : ℕ) (y : K) :
    rev m (F-Polynomial.C y) = level (rev m F) m y := by
  rw [rev,Polynomial.reflect_sub,Polynomial.reflect_C,Polynomial.coe_sub,
    Polynomial.coe_mul,Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X,CharTwo.sub_eq_add]
  rfl

theorem euler_level (A : PowerSeries K) (he : 2 ∣ m) (y : K) :
    euler (level A m y) = euler A := by
  rw [level,euler_add,euler_mul,euler_C,euler_Xpow,(CharP.cast_eq_zero_iff K 2 _).mpr he,
    map_zero,zero_mul,mul_zero,zero_add,add_zero]

theorem level_trace [IsAlgClosed K]
    (hl : (↑l : Multiset K) = (F-Polynomial.C y).roots)
    (hm : F.natDegree = m) (hp : 0 < m) (he : 2 ∣ m) (hg : G.natDegree ≤ d) :
    evalSum l G = coeff d (rev d G * (euler (rev m F)*(level (rev m F) m y)⁻¹)) := by
  rw [trace_at_infinity hl (Polynomial.natDegree_sub_C.trans hm) hp he hg,
    level_rev,euler_level _ he]

theorem trace_shift [IsAlgClosed K]
    (hl : (↑l : Multiset K) = (F-Polynomial.C y).roots)
    (hm : F.natDegree = m) (hp : 0 < m) (he : 2 ∣ m) (n : ℕ) :
    evalSum l (Polynomial.X^n*Polynomial.derivative F) =
      coeff (n+(m-1)) ((euler (rev m F))^2*(level (rev m F) m y)⁻¹) := by
  have h1 : ((Polynomial.X:K[X])^n).natDegree ≤ n := (Polynomial.natDegree_X_pow _).le
  have h2 := (Polynomial.natDegree_derivative_le F).trans (Nat.sub_le_sub_right hm.le 1)
  rw [level_trace hl hm hp he (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 h2)),
    rev_mul h1 h2,rev_X,one_mul,euler_rev _ he hp hm.le,← mul_assoc,← sq]

theorem trace_weighted [IsAlgClosed K]
    (hl : (↑l : Multiset K) = (F-Polynomial.C y).roots)
    (hm : F.natDegree = m) (hp : 0 < m) (he : 2 ∣ m) :
    evalSum l (Polynomial.X*(Polynomial.derivative F)^2) =
      coeff (2*m-1) ((euler (rev m F))^3*(level (rev m F) m y)⁻¹) := by
  have h1 : ((Polynomial.X:K[X])^1).natDegree ≤ 1 := (Polynomial.natDegree_X_pow _).le
  have h2 := (Polynomial.natDegree_derivative_le F).trans (Nat.sub_le_sub_right hm.le 1)
  have h3 := Polynomial.natDegree_mul_le.trans (Nat.add_le_add h2 h2)
  rw [← pow_one Polynomial.X,sq,level_trace hl hm hp he
      (Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 h3)),
    rev_mul h1 h3,rev_mul h2 h2,rev_X,one_mul,euler_rev _ he hp hm.le,
    show 1+(m-1+(m-1)) = 2*m-1 by omega,← mul_assoc,← sq,← pow_succ]

end CP20.Wild
