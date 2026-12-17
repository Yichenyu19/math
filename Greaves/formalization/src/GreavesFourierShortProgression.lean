import GreavesFourierCoefficient

namespace GreavesFinite

open Finset
open scoped BigOperators

theorem rationalFourierPhase_pow (x : ℚ) (j : ℕ) :
    rationalFourierPhase x ^ j = rationalFourierPhase ((j : ℚ)*x) := by
  rw [rationalFourierPhase, rationalFourierPhase, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

theorem rationalFourierPhase_add (x y : ℚ) :
    rationalFourierPhase (x+y) = rationalFourierPhase x * rationalFourierPhase y := by
  rw [rationalFourierPhase, rationalFourierPhase, rationalFourierPhase, ← Complex.exp_add]
  push_cast
  ring_nf

/-- For a single positive modulus, the short divisor count is its zero
    Fourier mode plus the genuine progression-geometric coefficients. -/
theorem short_modulus_Fourier (r m h : ℕ) (hr : 0 < r) :
    (∑ j ∈ Finset.range h, if r ∣ m+j then (1 : ℂ) else 0) =
      (h : ℂ)/(r : ℂ) +
      ∑ a ∈ Finset.Ico 1 r, (1 / (r : ℂ)) *
        (∑ j ∈ Finset.range h, rationalFourierPhase ((a : ℚ)/(r : ℚ))^j) *
        rationalFourierPhase ((a : ℚ)/(r : ℚ))^m := by
  let f (a : ℕ) : ℂ := rationalFourierPhase ((a : ℚ)/(r : ℚ))
  have hR : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hInd : ∀ j : ℕ, (if r ∣ m+j then (1 : ℂ) else 0) =
      (1/(r : ℂ)) * ∑ a ∈ Finset.range r, f a ^ (m+j) := by
    intro j
    have hPhase : ∀ a : ℕ, f a^(m+j) = rationalFourierPhase (((m+j : ℕ) : ℚ)/(r : ℚ))^a := by
      intro a
      dsimp [f]
      rw [rationalFourierPhase_pow, rationalFourierPhase_pow]
      congr 1
      ring
    simp_rw [hPhase]
    rw [Fourier_divisibility_indicator r (m+j) hr]
    by_cases hd : r ∣ m+j <;> simp [hd, hR]
  have hSwap : (∑ j ∈ Finset.range h, if r ∣ m+j then (1 : ℂ) else 0) =
      ∑ a ∈ Finset.range r, (1/(r : ℂ)) * (∑ j ∈ Finset.range h, f a ^ j) * f a ^ m := by
    simp_rw [hInd]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    ring
  have hErase : (Finset.range r).erase 0 = Finset.Ico 1 r := by
    ext a
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]
    omega
  have fzero : f 0 = 1 := by
    apply (rationalFourierPhase_eq_one_iff _).2
    exact ⟨0, by simp⟩
  let v (a : ℕ) : ℂ := (1/(r : ℂ)) * (∑ j ∈ Finset.range h, f a ^ j) * f a ^ m
  rw [hSwap]
  change (∑ a ∈ Finset.range r, v a) = (h : ℂ)/(r : ℂ) + ∑ a ∈ Finset.Ico 1 r, v a
  rw [← Finset.sum_erase_add _ v (Finset.mem_range.mpr hr), hErase, add_comm]
  congr 1
  dsimp [v]
  simp [fzero, nsmul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The prescribed divisor-sum test, with a finite list of moduli. -/
def shortFourierTestValue (weight : ℕ → ℂ) (M n : ℕ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 M, if r ∣ n then weight r else 0

noncomputable def shortFourierZeroMode (weight : ℕ → ℂ) (M : ℕ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 M, weight r / (r : ℂ)

/-- Actual Fourier expansion of the centered short progression test.
    The sum still uses raw positive adic numerators rather than their
    reduced centered representatives. -/
theorem short_fourier_test_actual_expansion (weight : ℕ → ℂ) (M m h : ℕ) :
    (∑ j ∈ Finset.range h, shortFourierTestValue weight M (m+j)) -
      (h : ℂ) * shortFourierZeroMode weight M =
      ∑ r ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Ico 1 r,
        (weight r / (r : ℂ)) *
        (∑ j ∈ Finset.range h, rationalFourierPhase ((a : ℚ)/(r : ℚ))^j) *
        rationalFourierPhase ((a : ℚ)/(r : ℚ))^m := by
  simp only [shortFourierTestValue, shortFourierZeroMode, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r hr
  have hrP := (Finset.mem_Icc.mp hr).1
  have hIndicator : ∀ j, (if r ∣ m+j then weight r else 0) =
      weight r * (if r ∣ m+j then (1 : ℂ) else 0) := by
    intro j
    split <;> simp
  simp_rw [hIndicator]
  rw [← Finset.mul_sum, short_modulus_Fourier r m h hrP, mul_add]
  have hInside : ∀ a : ℕ, (∑ j ∈ Finset.range h, weight r / (r : ℂ) *
        rationalFourierPhase ((a : ℚ)/(r : ℚ))^j) =
      weight r / (r : ℂ) * (∑ j ∈ Finset.range h, rationalFourierPhase ((a : ℚ)/(r : ℚ))^j) := by
    intro a
    rw [Finset.mul_sum]
  simp_rw [hInside]
  have hCancel : weight r * ((h : ℂ)/(r : ℂ)) = (h : ℂ) * (weight r / (r : ℂ)) := by ring
  rw [hCancel, add_sub_cancel_left]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  ring

#print axioms short_modulus_Fourier
#print axioms short_fourier_test_actual_expansion

end GreavesFinite
