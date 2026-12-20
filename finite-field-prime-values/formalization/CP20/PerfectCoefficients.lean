import CP20.InnerDerivative

/-!
# Nonvanishing of the finite bad-place factors

An irreducible bivariate polynomial over a finite field cannot have
both partial derivatives zero: every nonzero exponent is then divisible
by p and all coefficients have p-th roots in the base field.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Fixed
variable {K R : Type} [Field K] [CommRing R] [IsDomain R]
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem support_divisible [CharP R p] {Q : R[X]} (hd : derivative Q = 0)
    {i : ℕ} (hi : i ∈ Q.support) : p ∣ i := by
  cases i with
  | zero => exact dvd_zero _
  | succ i =>
    have h := coeff_derivative Q i
    rw [hd,coeff_zero,← Nat.cast_succ] at h
    exact (CharP.cast_eq_zero_iff R p _).mp
      ((mul_eq_zero.mp h.symm).resolve_left (mem_support_iff.mp hi))

theorem derivative_pow_root [CharP R p] {Q : R[X]} (hd : derivative Q = 0)
    (h : ∀ i, ∃ a : R, a^p = Q.coeff i) : ∃ A : R[X], A^p = Q := by
  choose a ha using h
  refine ⟨∑ i ∈ Q.support, C (a i) * X^(i/p),?_⟩
  rw [← frobenius_def,map_sum]
  refine Eq.trans ?_ (sum_C_mul_X_pow_eq Q)
  rw [sum_def]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [frobenius_def,mul_pow,← map_pow,ha,← pow_mul,Nat.div_mul_cancel (support_divisible hd hi)]

theorem finite_power_root [Finite K] [CharP K p] {A : K[X]} (hd : derivative A = 0) :
    ∃ B : K[X], B^p = A := by
  refine derivative_pow_root hd fun i => ?_
  exact Finite.injective_iff_surjective.mp (frobenius_inj K p) (A.coeff i)

theorem inner_ne [Finite K] [CharP K p] {Q : K[X][X]} (hi : Irreducible Q)
    (hd : derivative Q = 0) : inner Q ≠ 0 := by
  intro ht
  have hh (i : ℕ) : derivative (Q.coeff i) = 0 := by rw [← coeff_inner,ht,coeff_zero]
  obtain ⟨A,ha⟩ := derivative_pow_root hd (fun i => finite_power_root (p:=p) (hh i))
  have hp : p.Prime := Fact.out
  have hu : ¬IsUnit A := fun h => hi.not_isUnit (ha ▸ h.pow p)
  have he : Q = A^(p-1)*A := by rw [← pow_succ,Nat.sub_add_cancel hp.pos,ha]
  exact hu ((isUnit_pow_iff (by have := hp.one_lt;omega : p-1 ≠ 0)).mp
    ((hi.isUnit_or_isUnit he).resolve_right hu))

theorem inseparable_resultant [Finite K] [CharP K p] {Q : K[X][X]} (hq : Q.IsPrimitive)
    (hi : Irreducible Q) (hd : derivative Q = 0) : Q.resultant (inner Q) ≠ 0 :=
  inner_resultant hq hi (inner_ne (p:=p) hi hd)

end CP20.Fixed
