import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! The finite integer reconstruction identity used in R37, rounding.tex.
The purely finite alternative to incidence-algebra machinery is an upper
Dirichlet transform on a divisor-closed family. -/

noncomputable section
namespace GreavesRounding

open Finset ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-- All positive divisors of family members are in the family. -/
def DivisorClosed (S : Finset ℕ) : Prop :=
  ∀ n ∈ S, ∀ e, e ∣ n → e ∈ S

private def upper {R : Type*} [Semiring R] (S : Finset ℕ) (F : ArithmeticFunction R)
    (f : ℕ → R) (d : ℕ) : R :=
  ∑ n ∈ S, if d ∣ n then F (n / d) * f n else 0

private theorem interval_sum {R : Type*} [CommSemiring R] (S : Finset ℕ)
    (hS : DivisorClosed S) {d n : ℕ} (hd : 0 < d) (hn : n ∈ S) (hn0 : n ≠ 0)
    (F G : ArithmeticFunction R) :
    (∑ e ∈ S, if d ∣ e ∧ e ∣ n then F (e / d) * G (n / e) else 0) =
      if d ∣ n then (F * G) (n / d) else 0 := by
  classical
  by_cases h : d ∣ n
  · rw [ite_eq_left h, ← Finset.sum_filter, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => F a * G b)]
    obtain ⟨k, hdk⟩ := h
    subst n
    rw [Nat.mul_div_cancel_left _ hd]
    have hk : k ≠ 0 := right_ne_zero_of_mul hn0
    refine Finset.sum_nbij' (fun e => e / d) (fun j => d * j) ?_ ?_ ?_ ?_ ?_
    · intro e he
      have hf := Finset.mem_filter.mp he
      apply Nat.mem_divisors.mpr
      refine ⟨?_, hk⟩
      have hh : d * (e / d) ∣ d * k := (Nat.mul_div_cancel' hf.2.1).symm ▸ hf.2.2
      exact (Nat.mul_dvd_mul_iff_left hd).mp hh
    · intro j hj
      have hjk := Nat.dvd_of_mem_divisors hj
      have hjdk := Nat.mul_dvd_mul_left d hjk
      exact Finset.mem_filter.mpr ⟨hS _ hn _ hjdk, dvd_mul_right _ _, hjdk⟩
    · intro e he
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp he).2.1
    · intro j _
      exact Nat.mul_div_cancel_left _ hd
    · intro e he
      have hde := (Finset.mem_filter.mp he).2.1
      have hh : d * (e / d) = e := Nat.mul_div_cancel' hde
      have hquot : (d * k) / e = k / (e / d) := calc
        _ = (d * k) / (d * (e / d)) := congrArg (fun a => (d * k) / a) hh.symm
        _ = _ := Nat.mul_div_mul_left _ _ hd
      rw [hquot]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro e _
    have hn' : ¬(d ∣ e ∧ e ∣ n) := fun hh => h (hh.1.trans hh.2)
    simp [hn']

private theorem upper_comp {R : Type*} [CommSemiring R] (S : Finset ℕ)
    (hS : DivisorClosed S) (hpos : ∀ n ∈ S, 0 < n)
    (F G : ArithmeticFunction R) (f : ℕ → R) {d : ℕ} (hd : 0 < d) :
    upper S F (upper S G f) d = upper S (F * G) f d := by
  classical
  unfold upper
  calc
    _ = ∑ e ∈ S, ∑ n ∈ S,
        (if d ∣ e ∧ e ∣ n then F (e / d) * G (n / e) else 0) * f n := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : d ∣ e
      · rw [ite_eq_left he, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        by_cases hen : e ∣ n <;> simp [he, hen, mul_assoc]
      · simp [he]
    _ = ∑ n ∈ S, ∑ e ∈ S,
        (if d ∣ e ∧ e ∣ n then F (e / d) * G (n / e) else 0) * f n :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [← Finset.sum_mul, interval_sum S hS hd hn (hpos n hn).ne']
      split <;> simp

private lemma upper_one {R : Type*} [CommSemiring R] (S : Finset ℕ)
    (f : ℕ → R) {d : ℕ} (hd : d ∈ S) (hd0 : 0 < d) :
    upper S 1 f d = f d := by
  classical
  unfold upper
  rw [Finset.sum_eq_single d]
  · simp [Nat.div_self hd0]
  · intro n _ hne
    by_cases h : d ∣ n
    · have hq : n / d ≠ 1 := by
        intro hh
        have he := Nat.mul_div_cancel' h
        rw [hh, mul_one] at he
        exact hne he.symm
      simp [h, hq]
    · simp [h]
  · intro h
    exact False.elim (h hd)

/-- The upper incidence sum over every member divisible by d. -/
def multiples {R : Type*} [AddCommMonoid R] (S : Finset ℕ) (f : ℕ → R) (d : ℕ) : R :=
  ∑ n ∈ S.filter (fun n => d ∣ n), f n

/-- The explicit R37 Möbius formula, valid over ℤ and after real cast. -/
def coefficients {R : Type*} [Ring R] (S : Finset ℕ) (f : ℕ → R) (d : ℕ) : R :=
  ∑ n ∈ S.filter (fun n => d ∣ n), (↑(μ (n / d)) : R) * f n

private lemma upper_zeta {R : Type*} [Ring R] (S : Finset ℕ)
    (hpos : ∀ n ∈ S, 0 < n) (f : ℕ → R) (d : ℕ) :
    upper S (↑ζ : ArithmeticFunction R) f d = multiples S f d := by
  classical
  unfold upper multiples
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases h : d ∣ n
  · have qpos : 0 < n / d := by
      have hh := Nat.mul_div_cancel' h
      by_contra! h0
      rw [Nat.eq_zero_of_le_zero h0, mul_zero] at hh
      exact (hpos n hn).ne' hh.symm
    simp [h, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne qpos.ne']
  · simp [h]

private lemma upper_mu {R : Type*} [Ring R] (S : Finset ℕ) (f : ℕ → R) (d : ℕ) :
    upper S (↑μ : ArithmeticFunction R) f d = coefficients S f d := by
  classical simp [upper, coefficients, Finset.sum_filter, ArithmeticFunction.intCoe_apply]

/-- Substituting the integer coefficients into the incidence equations gives
exactly the prescribed counts on the finite divisor-closed family. -/
theorem multiples_coefficients {R : Type*} [CommRing R] (S : Finset ℕ)
    (hS : DivisorClosed S) (hpos : ∀ n ∈ S, 0 < n)
    (f : ℕ → R) {d : ℕ} (hd : d ∈ S) :
    multiples S (coefficients S f) d = f d := by
  rw [← upper_zeta S hpos]
  rw [show coefficients S f = upper S (↑μ : ArithmeticFunction R) f from
    funext fun d => (upper_mu S f d).symm]
  rw [upper_comp S hS hpos _ _ _ (hpos d hd), coe_zeta_mul_coe_moebius, upper_one S f hd (hpos d hd)]

/-- Conversely, the explicit coefficients recover any unknown base values
from their upper incidence sums on the same family. -/
theorem coefficients_multiples {R : Type*} [CommRing R] (S : Finset ℕ)
    (hS : DivisorClosed S) (hpos : ∀ n ∈ S, 0 < n)
    (f : ℕ → R) {d : ℕ} (hd : d ∈ S) :
    coefficients S (multiples S f) d = f d := by
  rw [← upper_mu]
  rw [show multiples S f = upper S (↑ζ : ArithmeticFunction R) f from
    funext fun d => (upper_zeta S hpos f d).symm]
  rw [upper_comp S hS hpos _ _ _ (hpos d hd), coe_moebius_mul_coe_zeta, upper_one S f hd (hpos d hd)]

#print axioms multiples_coefficients
#print axioms coefficients_multiples

/-- Error amplification in upper Möbius inversion is bounded by the sum
of the absolute errors of the relevant rows. This estimate is what
turns a positive reserve into nonnegative integral multiplicities. -/
theorem coefficient_error_bound (S : Finset ℕ)
    (hS : DivisorClosed S) (hpos : ∀ n ∈ S, 0 < n)
    (counts ref err : ℕ → ℝ)
    (herr : ∀ n ∈ S, |counts n - multiples S ref n| ≤ err n)
    {d : ℕ} (hd : d ∈ S) :
    |coefficients S counts d - ref d| ≤ ∑ n ∈ S.filter (fun n => d ∣ n), err n := by
  classical
  rw [← coefficients_multiples S hS hpos ref hd]
  unfold coefficients
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro n hn
  rw [abs_mul]
  have hμ₀ := ArithmeticFunction.abs_moebius_le_one (n := n / d)
  have hμ : |(↑(μ (n / d)) : ℝ)| ≤ 1 := by exact_mod_cast hμ₀
  calc
    _ ≤ 1 * |counts n - multiples S ref n| :=
      mul_le_mul_of_nonneg_right hμ (abs_nonneg _)
    _ ≤ err n := by simpa using herr n (Finset.mem_filter.mp hn).1

private lemma coefficients_intCast (S : Finset ℕ) (f : ℕ → ℤ) (d : ℕ) :
    ((coefficients S f d : ℤ) : ℝ) = coefficients S (fun n => (f n : ℝ)) d := by
  classical
  unfold coefficients
  push_cast
  rfl

/-- An explicit sufficient reserve condition giving natural (not signed)
reconstruction coefficients. No lower-bound hypothesis on the unknown
coefficients is needed. The application uses ref d = ρT/d and the
analytic estimates to prove the displayed reserve inequality. -/
theorem nonnegative_integer_reconstruction (S : Finset ℕ)
    (hS : DivisorClosed S) (hpos : ∀ n ∈ S, 0 < n)
    (counts : ℕ → ℤ) (ref err : ℕ → ℝ)
    (herr : ∀ n ∈ S, |(counts n : ℝ) - multiples S ref n| ≤ err n)
    (hreserve : ∀ d ∈ S, (∑ n ∈ S.filter (fun n => d ∣ n), err n) ≤ ref d) :
    ∃ ξ : ℕ → ℕ, (∀ d ∈ S, (ξ d : ℤ) = coefficients S counts d) ∧
      ∀ d ∈ S, ((multiples S ξ d : ℕ) : ℤ) = counts d := by
  classical
  have hp : ∀ d ∈ S, 0 ≤ coefficients S counts d := by
    intro d hd
    have he := coefficient_error_bound S hS hpos (fun n => (counts n : ℝ)) ref err herr hd
    rw [← coefficients_intCast S counts d] at he
    have hh := (abs_le.mp he).1
    exact_mod_cast (show (0 : ℝ) ≤ ((coefficients S counts d : ℤ) : ℝ) by
      linarith [hreserve d hd])
  refine ⟨fun d => (coefficients S counts d).toNat, fun d hd => Int.toNat_of_nonneg (hp d hd), ?_⟩
  intro d hd
  have he := multiples_coefficients S hS hpos counts hd
  unfold multiples at *
  push_cast
  rw [← he]
  apply Finset.sum_congr rfl
  intro n hn
  exact Int.toNat_of_nonneg (hp n (Finset.mem_filter.mp hn).1)

#print axioms coefficient_error_bound
#print axioms nonnegative_integer_reconstruction

end GreavesRounding

#print axioms GreavesRounding.interval_sum

#print axioms GreavesRounding.upper_comp

#print axioms GreavesRounding.upper_one

#print axioms GreavesRounding.upper_zeta

#print axioms GreavesRounding.upper_mu

#print axioms GreavesRounding.coefficients_intCast
