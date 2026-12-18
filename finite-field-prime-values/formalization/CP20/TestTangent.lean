import CP20.WeightLine

/-!
# An explicit tangent direction: X F' differentiates both odd-weight invariants
-/
noncomputable section
open Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] {F : K[X]} {m : ℕ}

def tangent (F : K[X]) := X*derivative F

theorem tangent_coeff (F : K[X]) (i : ℕ) : (tangent F).coeff i = F.coeff i*i := by
  cases i with
  | zero => rw [tangent,coeff_X_mul_zero,Nat.cast_zero,mul_zero]
  | succ i => rw [tangent,coeff_X_mul,coeff_derivative,Nat.cast_succ]

theorem tangent_degree (hf : F.natDegree = m) : (tangent F).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [tangent_coeff,coeff_eq_zero_of_natDegree_lt (hf.trans_lt hi),zero_mul]

theorem direction_add (F L G : K[X]) (x y : K) :
    directionAt F (L+C x*G) y = directionAt F L y + x*directionAt F G y := by
  simp only [directionAt,eval_add,eval_mul,eval_C,add_mul,mul_assoc,
    Multiset.sum_map_add,Multiset.sum_map_mul_left]

theorem dotS_add (F L G : K[X]) (x : K) :
    dotS F (L+C x*G) = dotS F L + x*dotS F G := by
  rw [dotS,dotS,dotS,direction_add,direction_add];ring

variable [CharP K 2] [IsAlgClosed K]

theorem direction_tangent (hf : F.natDegree = m) (hm : 0 < m) (he : 2 ∣ m) (y : K) :
    directionAt F (tangent F) y = P (rev m F) m + y*S (rev m F) m := by
  have hp := P_trace (Multiset.coe_toList (F-C y).roots) hf hm he
  rw [directionAt,← Multiset.coe_toList (F-C y).roots,Multiset.map_coe,Multiset.sum_coe]
  simpa only [tangent,eval_mul,eval_X,mul_assoc,sq] using hp

theorem dotS_tangent (hf : F.natDegree = m) (hm : 0 < m) (he : 2 ∣ m) :
    dotS F (tangent F) = S (rev m F) m := by
  rw [dotS,direction_tangent hf hm he,direction_tangent hf hm he,one_mul,zero_mul,
    add_zero,add_sub_cancel_left]

end CP20.Tate
