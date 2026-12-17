import GreavesDenominatorGrouping
import GreavesDivisorSubpower

namespace GreavesFinite

open Finset
open scoped BigOperators

/-- True diagonal contribution in one signed dyadic block has the scale
    `H^k` for moment order `2k`, with an arbitrarily small power loss in
    the denominator cutoff and the displayed coefficient scale. -/
theorem dyadic_even_moment_diagonal_subpower (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T C : ℝ, 0 < C ∧ ∀ M : ℕ, 0 < M → T ≤ (↑(M^(2*k) : ℕ) : ℝ) →
      ∀ (S : Finset (Fin (2*k) → ℕ)) (U : Fin (2*k) → ℕ) (H D : ℝ),
      0 ≤ H → 0 ≤ D → (∀ i, 0 < U i) →
      (∀ v ∈ S, ∀ i, U i ≤ v i ∧ v i ≤ M) →
      ∀ (coef : (Fin (2*k) → ℕ) → Fin (2*k) → ℤ → ℝ),
      (∀ v ∈ S, ∀ a ∈ dyadicDiagonal v U, ∀ i,
        |coef v i (a i)| ≤ D * dyadicFourierMajorant H (v i) (U i)) →
      (∑ v ∈ S, ∑ a ∈ dyadicDiagonal v U, ∏ i : Fin (2*k), |coef v i (a i)|) ≤
        C * (M : ℝ)^ε * D^(2*k) * H^k := by
  let n := 2*k
  let η := ε / ((n : ℝ)+1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨T, C, hC, hSum⟩ := divisor_power_harmonic_subpower n hη
  refine ⟨T, C * 8^n, by positivity, ?_⟩
  intro M hM hMT S U H D hH hD hU hv coef hc
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (Nat.succ_le_of_lt hM)
  have hMP : 0 < (M : ℝ) := by exact_mod_cast hM
  have hExp : (n : ℝ)*η ≤ ε := calc
    _ ≤ ((n : ℝ)+1)*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
    _ = _ := by dsimp [η]; field_simp
  have hCutoff : (↑(M^n : ℕ) : ℝ)^η ≤ (M : ℝ)^ε := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (M : ℝ) n, ← Real.rpow_mul hMP.le]
    exact Real.rpow_le_rpow_of_exponent_le hM1 hExp
  have hGrouped := total_dyadic_diagonal_coefficient_sum_bound S U H D hH hD hU hv coef hc
  have hHarm : (∑ Q ∈ Finset.Icc 1 (M^n), (Q.divisors.card : ℝ)^n / (Q : ℝ)) ≤ C * (M : ℝ)^ε :=
    (hSum (M^n) hMT).trans (mul_le_mul_of_nonneg_left hCutoff hC.le)
  have hSqrt : (Real.sqrt H)^n = H^k := by rw [show n = 2*k by rfl, pow_mul, Real.sq_sqrt hH]
  refine hGrouped.trans ?_
  calc
    _ ≤ (D * (8 * Real.sqrt H))^n * (C * (M : ℝ)^ε) :=
      mul_le_mul_of_nonneg_left hHarm (by positivity)
    _ = _ := by
      change (D * (8 * Real.sqrt H))^n * (C * (M : ℝ)^ε) =
        C * 8^n * (M : ℝ)^ε * D^n * H^k
      rw [mul_pow, mul_pow, hSqrt]
      ring

#print axioms dyadic_even_moment_diagonal_subpower

end GreavesFinite
