import CP20.ResultantControl

/-!
# The coefficient derivative and inseparable specialization

X is T on the inside. The chain rule evaluates the coefficient
derivative exactly when the outer derivative vanishes. A nonzero
coefficient derivative cannot be divisible by its original polynomial.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Fixed
variable {K : Type} [Field K]

def inner (Q : K[X][X]) := Q.sum fun i a => C (derivative a) * X^i

theorem coeff_inner (Q : K[X][X]) (i : ℕ) : (inner Q).coeff i = derivative (Q.coeff i) := by
  rw [inner,coeff_sum,sum_def]
  simp only [coeff_C_mul_X_pow,Finset.sum_ite_eq]
  split
  · rfl
  · rename_i hi
    rw [notMem_support_iff.mp hi,map_zero]

theorem inner_degree (Q : K[X][X]) : (inner Q).natDegree ≤ Q.natDegree := by
  exact natDegree_le_iff_coeff_eq_zero.mpr fun i h =>
    by rw [coeff_inner,coeff_eq_zero_of_natDegree_lt h,map_zero]

theorem chain_rule (Q : K[X][X]) (Y : K[X]) :
    derivative (Q.eval Y) = (inner Q).eval Y + (derivative Q).eval Y * derivative Y := by
  rw [inner,eval_sum,derivative_eval,eval_eq_sum,sum_def,sum_def,sum_def,
    derivative_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [derivative_mul,derivative_pow,eval_mul,eval_C,eval_pow,eval_X,map_natCast]
  ring

theorem derivative_inseparable {Q : K[X][X]} (hq : derivative Q = 0) (Y : K[X]) :
    derivative (Q.eval Y) = (inner Q).eval Y := by
  rw [chain_rule,hq,eval_zero,zero_mul,add_zero]

theorem not_dvd_derivative {A : K[X]} (ha : derivative A ≠ 0) : ¬A ∣ derivative A := by
  have h : A.natDegree ≠ 0 := by
    intro h
    apply ha
    rw [eq_C_of_natDegree_eq_zero h,derivative_C]
  exact fun hd => (natDegree_derivative_lt h).not_ge (natDegree_le_of_dvd hd ha)

theorem not_dvd_inner {Q : K[X][X]} (hq : inner Q ≠ 0) : ¬Q ∣ inner Q := by
  have hn : Q ≠ 0 := fun h => hq (by ext;rw [coeff_inner,h,coeff_zero,map_zero])
  obtain ⟨i,hi⟩ := support_nonempty.mpr hq
  have he := mem_support_iff.mp hi
  rw [coeff_inner] at he
  rintro ⟨A,ha⟩
  have hn' : A ≠ 0 := fun h => hq (by rw [ha,h,mul_zero])
  have hd := inner_degree Q
  rw [ha,natDegree_mul hn hn'] at hd
  have h0 : A.natDegree = 0 := by omega
  apply not_dvd_derivative he
  rw [← coeff_inner,ha,eq_C_of_natDegree_eq_zero h0,coeff_mul_C]
  exact dvd_mul_right _ _

theorem inner_resultant {Q : K[X][X]} (hq : Q.IsPrimitive) (hi : Irreducible Q)
    (ht : inner Q ≠ 0) : Q.resultant (inner Q) ≠ 0 :=
  resultant_ne hq hi (not_dvd_inner ht)

theorem inseparable_value {Q : K[X][X]} (hd : 0 < Q.natDegree)
    (he : derivative Q = 0) {Y S : K[X]} (h : Covers S (Q.resultant (inner Q)))
    (ha : IsCoprime S (Q.eval Y)) : (Q.eval Y).Separable := by
  rw [separable_def,derivative_inseparable he]
  exact coprime_eval hd h ha

end CP20.Fixed
