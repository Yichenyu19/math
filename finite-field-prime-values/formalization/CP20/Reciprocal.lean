import CP20.PowerSums
import Mathlib.Algebra.Polynomial.Reverse

/-!
# A product filter for the unordered diagonal terms
For d>0 take all d-th roots of unity with multiplicity. The product of the
reciprocal root polynomials at the arguments ζX is exactly the reciprocal
product with the root powers raised to d and the argument X^d.
-/

noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Roots
variable {L : Type} [Field L]

def generating (l : List L) : L[X] := (l.map fun x => 1 + C x * X).prod
def lifted (l : List L) (d : ℕ) : L[X] := (l.map fun x => 1 + C (x^d) * X^d).prod

@[simp] theorem lifted_zero (l : List L) {d : ℕ} (hd : 0 < d) :
    (lifted l d).coeff 0 = 1 := by
  induction l with
  | nil => simp [lifted]
  | cons x l ih =>
    change ((1 + C (x^d) * X^d) * (lifted l d)).coeff 0 = 1
    rw [coeff_zero_eq_eval_zero] at *
    simp [ih, zero_pow hd.ne']

theorem lifted_first (l : List L) {d : ℕ} (hd : 0 < d) :
    (lifted l d).coeff d = ps l d := by
  induction l with
  | nil => simp [lifted,ps,coeff_one,hd.ne']
  | cons x l ih =>
    change ((1 + C (x^d) * X^d) * (lifted l d)).coeff d = _
    rw [add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,coeff_X_pow_mul',ite_eq_left le_rfl,
      Nat.sub_self,lifted_zero l hd,ih,mul_one,add_comm]
    simp [ps]

theorem lifted_second (l : List L) {d : ℕ} (hd : 0 < d) :
    (lifted l d).coeff (2*d) = pairs (fun x y => x^d * y^d) l := by
  induction l with
  | nil => simp [lifted,pairs,coeff_one,hd.ne']
  | cons x l ih =>
    change ((1 + C (x^d) * X^d) * (lifted l d)).coeff (2*d) = _
    rw [add_mul,one_mul,mul_assoc,coeff_add,coeff_C_mul,ih,two_mul,coeff_X_pow_mul,
      lifted_first l hd,add_comm,pairs,List.sum_map_mul_left]
    rfl

def unity (L : Type) [Field L] (d : ℕ) : List L := ((X : L[X])^d - C 1).roots.toList

theorem unity_length [IsAlgClosed L] (d : ℕ) :
    (unity L d).length = d := by
  rw [unity,Multiset.length_toList,IsAlgClosed.card_roots_eq_natDegree,natDegree_X_pow_sub_C]

theorem mem_unity {d : ℕ} (hd : 0 < d) {x : L} (hx : x ∈ unity L d) :
    x ^ d = 1 := by
  have h : ((X : L[X])^d - C 1) ≠ 0 := (monic_X_pow_sub_C 1 hd.ne').ne_zero
  rw [unity,Multiset.mem_toList,mem_roots h,IsRoot.def] at hx
  simpa [sub_eq_zero] using hx

variable [CharP L 2]

theorem reverse_factor (x : L) : (X - C x).reverse = 1 + C x * X := by
  change reflect ((X - C x).natDegree) (X - C x) = _
  rw [natDegree_X_sub_C,reflect_sub,reflect_C]
  have h : reflect 1 (X : L[X]) = 1 := by
    have he := reflect_monomial (R := L) 1 1
    rw [pow_one,revAt_le le_rfl,Nat.sub_self,pow_zero] at he
    exact he
  rw [h,pow_one,CharTwo.sub_eq_add]

theorem reverse_prod (l : List L) :
    ((l.map fun x => X - C x).prod).reverse = generating l := by
  induction l with
  | nil =>
    change (1 : L[X]).reverse = 1
    rw [← map_one (C : L →+* L[X]),reverse_C]
  | cons x l ih =>
    rw [List.map_cons,List.prod_cons,reverse_mul_of_domain,ih,reverse_factor]
    rfl

theorem reverse_roots [IsAlgClosed L] {p : L[X]} {l : List L}
    (hl : (↑l : Multiset L) = p.roots) :
    p.reverse = C p.leadingCoeff * generating l := by
  have h := congrArg reverse (list_factor hl)
  rw [reverse_mul_of_domain, reverse_C, reverse_prod] at h
  exact h

theorem unity_generating [IsAlgClosed L] {d : ℕ} (hd : 0 < d) :
    generating (unity L d) = 1 + X ^ d := by
  have h := reverse_roots (p := (X : L[X])^d - C 1)
    (l := unity L d) (Multiset.coe_toList _)
  rw [(monic_X_pow_sub_C 1 hd.ne').leadingCoeff,map_one,one_mul] at h
  rw [← h]
  change reflect (((X : L[X])^d - C 1).natDegree) ((X:L[X])^d - C 1) = _
  rw [natDegree_X_pow_sub_C,reflect_sub,reflect_monomial,revAt_le le_rfl,
    Nat.sub_self,pow_zero,reflect_C,map_one,one_mul,CharTwo.sub_eq_add]

omit [CharP L 2] in
theorem generating_at (l : List L) (z : L) :
    (generating l).comp (C z * X) = (l.map fun x => 1 + C (x*z) * X).prod := by
  induction l with
  | nil => simp [generating]
  | cons x l ih =>
    change ((1 + C x * X) * generating l).comp _ = _
    rw [mul_comp,ih,add_comp,one_comp,mul_comp,C_comp,X_comp,← mul_assoc,← map_mul]
    rfl

theorem unity_filter [IsAlgClosed L] (l : List L) {d : ℕ} (hd : 0 < d) :
    ((unity L d).map fun z => (generating l).comp (C z * X)).prod = lifted l d := by
  induction l with
  | nil => simp [generating,lifted]
  | cons x l ih =>
    have he (z : L) : (generating (x::l)).comp (C z * X) =
        (1 + C (z*x) * X) * (generating l).comp (C z * X) := by
      rw [generating_at,generating_at,List.map_cons,List.prod_cons,mul_comm x z]
    simp only [he,List.prod_map_mul,ih,← generating_at,unity_generating hd,
      add_comp,one_comp,pow_comp,X_comp,mul_pow,← map_pow]
    rfl

omit [CharP L 2] in
theorem reverse_value {F : L[X]} (hn : 0 < F.natDegree) {c : L} (hc : c ≠ 0) :
    (value F c).reverse = F.reverse ^ 2 + C (c ^ 2) * X ^ (2*F.natDegree-1) := by
  change reflect (value F c).natDegree (value F c) = _
  rw [value_degree F hn hc,value,reflect_add]
  have hr : reflect (2*F.natDegree) (F^2) = F.reverse^2 := by
    rw [two_mul, pow_two, reflect_mul F F le_rfl le_rfl, pow_two]
    rfl
  rw [hr, show C (c ^ 2) * (X : L[X]) = C (c ^ 2) * X^1 by rw [pow_one],
    reflect_C_mul_X_pow,revAt_le (by omega : 1 ≤ 2*F.natDegree)]

/-- The even part is independent of c and has constant coefficient one. -/
def evenPart (F : L[X]) (z : L) : L[X] :=
  (C F.leadingCoeff⁻¹ * F.reverse.comp (C z * X)) ^ 2

omit [CharP L 2] in
theorem evenPart_zero (F : L[X]) (hF : F ≠ 0) (z : L) : (evenPart F z).eval 0 = 1 := by
  rw [evenPart,eval_pow,eval_mul,eval_C,eval_comp,eval_mul,eval_X,mul_zero,
    ← coeff_zero_eq_eval_zero,coeff_zero_reverse,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hF),
    one_pow]

theorem evenPart_derivative (F : L[X]) (z : L) : derivative (evenPart F z) = 0 := by
  rw [evenPart, derivative_sq, CharTwo.two_eq_zero]
  simp

theorem reciprocal_value [IsAlgClosed L] {F : L[X]} (hn : 0 < F.natDegree)
    {c : L} (hc : c ≠ 0) {l : List L} (hl : (↑l : Multiset L) = (value F c).roots)
    (z : L) :
    (generating l).comp (C z * X) = evenPart F z +
      X^(2*F.natDegree-1) * C ((c / F.leadingCoeff)^2 * z^(2*F.natDegree-1)) := by
  have ha : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (fun h => by rw [h,natDegree_zero] at hn; omega)
  have h := reverse_roots hl
  rw [leading_value F hn hc, reverse_value hn hc] at h
  have h' : generating l = C ((F.leadingCoeff^2)⁻¹) *
      (F.reverse ^ 2 + C (c ^ 2) * X ^ (2*F.natDegree-1)) := by
    rw [h,← mul_assoc,← map_mul,inv_mul_cancel₀ (pow_ne_zero 2 ha),map_one,one_mul]
  rw [h',mul_comp,add_comp,pow_comp,mul_comp,pow_comp,C_comp,C_comp,X_comp,
    evenPart, div_eq_mul_inv, ← inv_pow]
  simp only [mul_pow,map_mul,map_pow]
  ring

end CP20.Roots
