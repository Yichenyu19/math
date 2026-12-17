import GreavesDyadicTwoOrder
import Mathlib.Analysis.Complex.Basic

namespace GreavesFinite

open Finset
open scoped BigOperators

/-- First half original, second half complex-conjugated. -/
def signedFourierValue {k : ℕ} (i : Fin k ⊕ Fin k) (z : ℂ) : ℂ :=
  match i with
  | .inl _ => z
  | .inr _ => (starRingEnd ℂ) z

private theorem signedFourierValue_mul {k : ℕ} (i : Fin k ⊕ Fin k) (z w : ℂ) :
    signedFourierValue i (z*w) = signedFourierValue i z * signedFourierValue i w := by
  cases i <;> simp [signedFourierValue]

private theorem signedFourierValue_pow {k : ℕ} (i : Fin k ⊕ Fin k) (z : ℂ) (y : ℕ) :
    signedFourierValue i (z^y) = (signedFourierValue i z)^y := by
  cases i <;> simp [signedFourierValue]

private theorem signedFourierValue_sum {k : ℕ} {σ : Type*} [Fintype σ]
    (i : Fin k ⊕ Fin k) (f : σ → ℂ) :
    signedFourierValue i (∑ j, f j) = ∑ j, signedFourierValue i (f j) := by
  cases i <;> simp [signedFourierValue, map_sum]

/-- The coefficient and product phase of an ordered signed tuple. -/
def tupleFourierCoeff {k : ℕ} (c : σ → ℂ) (f : Fin k ⊕ Fin k → σ) : ℂ :=
  ∏ i, signedFourierValue i (c (f i))

def tupleFourierPhase {k : ℕ} (phase : σ → ℂ) (f : Fin k ⊕ Fin k → σ) : ℂ :=
  ∏ i, signedFourierValue i (phase (f i))

/-- Exact finite expansion of the 2k-th power of the absolute value of
    a Fourier sum. This is the point where signed phases arise. -/
theorem complex_even_moment_expansion [Fintype σ] (c phase : σ → ℂ) (y k : ℕ) :
    (↑(‖∑ x : σ, c x * (phase x)^y‖^(2*k)) : ℂ) =
      ∑ f : (Fin k ⊕ Fin k → σ), tupleFourierCoeff c f * (tupleFourierPhase phase f)^y := by
  classical
  let z := ∑ x : σ, c x * (phase x)^y
  have hz : (↑(‖z‖^(2*k)) : ℂ) = (z * (starRingEnd ℂ) z)^k := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, pow_mul]
  have hProd : (∏ i : Fin k ⊕ Fin k, signedFourierValue i z) =
      (z * (starRingEnd ℂ) z)^k := by
    rw [Fintype.prod_sum_type, mul_pow]
    simp [signedFourierValue]
  change (↑(‖z‖^(2*k)) : ℂ) = _
  rw [hz, ← hProd]
  simp_rw [z, signedFourierValue_sum, signedFourierValue_mul, signedFourierValue_pow]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro f hf
  rw [Finset.prod_mul_distrib]
  simp [tupleFourierCoeff, tupleFourierPhase, Finset.prod_pow]

/-- After summing an exact signed expansion over any test window, the
    triangle inequality leaves only the absolute mean of each product
    phase. There is no assumed independence of the frequencies. -/
theorem complex_even_moment_triangle [Fintype σ] (c phase : σ → ℂ)
    (window : Finset ℕ) (sample : ℕ → ℕ) (k : ℕ) :
    (∑ y ∈ window, ‖∑ x : σ, c x * (phase x)^(sample y)‖^(2*k)) ≤
      ∑ f : (Fin k ⊕ Fin k → σ), ‖tupleFourierCoeff c f‖ *
        ‖∑ y ∈ window, (tupleFourierPhase phase f)^(sample y)‖ := by
  classical
  let m : ℝ := ∑ y ∈ window, ‖∑ x : σ, c x * (phase x)^(sample y)‖^(2*k)
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun _ _ => by positivity
  have hm : (m : ℂ) = ∑ f : (Fin k ⊕ Fin k → σ), tupleFourierCoeff c f *
      ∑ y ∈ window, (tupleFourierPhase phase f)^(sample y) := by
    change Complex.ofRealHom (∑ y ∈ window, ‖∑ x : σ, c x * (phase x)^(sample y)‖^(2*k)) = _
    rw [map_sum]
    change (∑ y ∈ window, (↑(‖∑ x : σ, c x * (phase x)^(sample y)‖^(2*k)) : ℂ)) = _
    simp_rw [complex_even_moment_expansion]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  calc
    m = ‖(m : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm0]
    _ = ‖∑ f : (Fin k ⊕ Fin k → σ), tupleFourierCoeff c f *
        ∑ y ∈ window, (tupleFourierPhase phase f)^(sample y)‖ := by rw [hm]
    _ ≤ _ := by
      simpa only [norm_mul] using (norm_sum_le Finset.univ
        (fun f : Fin k ⊕ Fin k → σ => tupleFourierCoeff c f *
          ∑ y ∈ window, (tupleFourierPhase phase f)^(sample y)))

#print axioms complex_even_moment_expansion
#print axioms complex_even_moment_triangle

end GreavesFinite

#print axioms GreavesFinite.signedFourierValue_mul

#print axioms GreavesFinite.signedFourierValue_pow

#print axioms GreavesFinite.signedFourierValue_sum
