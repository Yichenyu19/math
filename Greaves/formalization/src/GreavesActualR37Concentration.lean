import GreavesFourierMomentAsymptotic

namespace GreavesFinite

open Finset Filter
open scoped BigOperators

theorem short_divisor_test_value_le_divisor_card (weight : ℕ → ℂ) (M n : ℕ)
    (hn : 0 < n) (L : ℝ) (hL : 0 ≤ L)
    (hNorm : ∀ r : ℕ, 0 < r → r ≤ M → ‖weight r‖ ≤ L) :
    ‖shortFourierTestValue weight M n‖ ≤ L * (n.divisors.card : ℝ) := by
  let S := (Finset.Icc 1 M).filter (fun r => r ∣ n)
  have hSum : shortFourierTestValue weight M n = ∑ r ∈ S, weight r := by
    rw [shortFourierTestValue, Finset.sum_filter]
  rw [hSum]
  have hSub : S ⊆ n.divisors := fun _ h => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp h).2, hn.ne'⟩
  have hCard : (S.card : ℝ) ≤ n.divisors.card := by exact_mod_cast Finset.card_le_card hSub
  calc
    _ ≤ ∑ r ∈ S, ‖weight r‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ S, L := Finset.sum_le_sum (fun r hr =>
      hNorm r ((Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1)
        ((Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2))
    _ = L * (S.card : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hCard hL

theorem short_divisor_test_mean_le_harmonic (weight : ℕ → ℂ) (M : ℕ)
    (hM : 0 < M) (L : ℝ) (hL : 0 ≤ L)
    (hNorm : ∀ r : ℕ, 0 < r → r ≤ M → ‖weight r‖ ≤ L) :
    ‖shortFourierZeroMode weight M‖ ≤ L * (1 + Real.log (M : ℝ)) := by
  rw [shortFourierZeroMode]
  calc
    _ ≤ ∑ r ∈ Finset.Icc 1 M, ‖weight r / (r : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 M, L * ((1 : ℝ)/(r : ℝ)) := by
      apply Finset.sum_le_sum
      intro r hr
      obtain ⟨hrP,hrM⟩ := Finset.mem_Icc.mp hr
      rw [norm_div, Complex.norm_natCast, mul_one_div]
      exact div_le_div_of_nonneg_right (hNorm r hrP hrM) (by positivity)
    _ = L * ∑ r ∈ Finset.Icc 1 M, (1 : ℝ)/(r : ℝ) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (recip_nat_harmonic_le_log M hM) hL

/-- The R37 one-point/mean boundary cost is subpower on any fixed
    polynomial search window. This follows from the proved divisor bound,
    not a per-row test assumption. -/
theorem R37_one_point_and_mean_subpower (L J : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ T : ℝ, ∀ X n : ℕ, T ≤ (X : ℝ) → 0 < n → n ≤ X^J →
      ∀ weight : ℕ → ℂ,
      (∀ r : ℕ, 0 < r → r ≤ X^L → ‖weight r‖ ≤ (X : ℝ)^(η/4)) →
      ‖shortFourierTestValue weight (X^L) n‖ + ‖shortFourierZeroMode weight (X^L)‖ ≤ (X : ℝ)^η := by
  let σ := η/4
  have hσ : 0 < σ := by dsimp [σ]; positivity
  let δ := σ/((J : ℝ)+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,hDiv⟩ := divisor_card_subpower hδ
  obtain ⟨T₁,hT₁⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop hσ).bound (show 0 < (1 : ℝ)/(2 * ((L : ℝ)+1)) by positivity))
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hσ).eventually (eventually_ge_atTop (max 2 C)))
  refine ⟨max T₁ (max T₂ 1), ?_⟩
  intro X n hX hn hN weight hNorm
  let x : ℝ := X
  let z := x^σ
  have hx₁ := (le_max_left T₁ _).trans hX
  have htail := (le_max_right T₁ _).trans hX
  have hx₂ := (le_max_left T₂ _).trans htail
  have hx1 : 1 ≤ x := (le_max_right T₂ _).trans htail
  have hxP : 0 < x := by linarith
  have hxNat : 0 < X := by exact_mod_cast (show (0 : ℝ) < X from hxP)
  have hzC : C ≤ z := (le_max_right 2 C).trans (hT₂ x hx₂)
  have hz2 : 2 ≤ z := (le_max_left 2 C).trans (hT₂ x hx₂)
  have hz0 : 0 ≤ z := by linarith
  have hExp : (J : ℝ)*δ ≤ σ := by
    have hh := mul_le_mul_of_nonneg_right (show (J : ℝ) ≤ (J : ℝ)+1 by linarith) hδ.le
    have he : ((J : ℝ)+1)*δ = σ := by dsimp [δ]; field_simp
    exact hh.trans_eq he
  have hDivN : (n.divisors.card : ℝ) ≤ z^2 := calc
    _ ≤ C * (n : ℝ)^δ := hDiv n hn
    _ ≤ z * ((x^J)^δ) := by
      apply mul_le_mul hzC _ (by positivity) hz0
      apply Real.rpow_le_rpow (by positivity) _ hδ.le
      dsimp [x]
      exact_mod_cast hN
    _ ≤ z^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxP.le, pow_two]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hExp) hz0
  have hLog1 := hT₁ x hx₁
  have hlog0 := Real.log_nonneg hx1
  rw [Real.norm_of_nonneg hlog0, Real.norm_of_nonneg hz0] at hLog1
  have hLpos : (0 : ℝ) < 2*((L : ℝ)+1) := by positivity
  have hLogSmall : (Real.log x) * (2*((L : ℝ)+1)) ≤ z := by
    apply (le_div_iff₀ hLpos).1
    simpa [one_div, div_eq_mul_inv, mul_comm] using hLog1
  have hMeanFactor : 1+Real.log (↑(X^L : ℕ) : ℝ) ≤ z := by
    rw [Nat.cast_pow, Real.log_pow]
    change 1+(L : ℝ)*Real.log x ≤ z
    nlinarith only [hLogSmall, hz2, hlog0]
  have hValue := short_divisor_test_value_le_divisor_card weight (X^L) n hn z hz0 hNorm
  have hMean := short_divisor_test_mean_le_harmonic weight (X^L) (Nat.pow_pos hxNat) z hz0 hNorm
  calc
    _ ≤ z * z^2 + z*z := add_le_add
      (hValue.trans (mul_le_mul_of_nonneg_left hDivN hz0))
      (hMean.trans (mul_le_mul_of_nonneg_left hMeanFactor hz0))
    _ ≤ z^4 := by
      have hZ1 : 1 ≤ z := by linarith
      have hZ3 : z^2 ≤ z^3 := by
        have h := mul_le_mul_of_nonneg_left hZ1 (show 0 ≤ z^2 by positivity)
        simpa only [mul_one, pow_succ z 2] using h
      calc
        _ = z^3+z^2 := by ring
        _ ≤ z^3+z^3 := add_le_add (le_refl _) hZ3
        _ = 2*z^3 := by ring
        _ ≤ z*z^3 := mul_le_mul_of_nonneg_right hz2 (by positivity)
        _ = _ := by ring
    _ = _ := by
      dsimp [z]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxP.le]
      congr 1
      dsimp [σ]
      ring

/-- R37's moment inequality on its full initial search window, for the
    actual complex divisor test with polynomial support and subpower
    coefficients. This is the direct Fourier analogue of concentration.tex. -/
theorem R37_actual_divisor_moment_initial_window (k L A : ℕ) (ν : ℝ)
    (hk : 0 < k) (hL : 0 < L) (hν : 0 < ν)
    (hA : 1 + (3*L+2)*(2*k) ≤ A) :
    ∃ η T : ℝ, 0 < η ∧ ∀ X b : ℕ, T ≤ (X : ℝ) → 0 < b → b ≤ X →
      ∀ weight : ℕ → ℂ,
      (∀ r : ℕ, 0 < r → r ≤ X^L → ‖weight r‖ ≤ (X : ℝ)^η) →
      (∑ Y ∈ Finset.range (X^A+1),
        ‖actualQuotientTest (shortFourierTestValue weight (X^L))
          (shortFourierZeroMode weight (X^L)) X b (X^A+Y)‖^(2*k)) ≤
        (↑(X^A+1 : ℕ) : ℝ) * (X : ℝ)^ν * ((X : ℝ)/(b : ℝ))^k := by
  obtain ⟨δ,T₁,hδ,hMom⟩ := R37_quotient_moment_subpower k L A ν hk hL hν hA
  obtain ⟨T₂,hPoint⟩ := R37_one_point_and_mean_subpower L (A+2) δ hδ
  let η := δ/4
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, max T₁ (max T₂ 2), hη, ?_⟩
  intro X b hX hb hbX weight hWeight
  have hX₁ := (le_max_left T₁ _).trans hX
  have hTail := (le_max_right T₁ _).trans hX
  have hX₂ := (le_max_left T₂ _).trans hTail
  have hX2R : (2 : ℝ) ≤ X := (le_max_right T₂ _).trans hTail
  have hX2 : 2 ≤ X := by exact_mod_cast hX2R
  have hA1 : 1 ≤ A := by omega
  have hXA : X ≤ X^A := by simpa using Nat.pow_le_pow_right (by omega : 0 < X) hA1
  have hXA1 : 1 ≤ X^A := Nat.pow_pos (by omega)
  have hLB : (X : ℝ)^η ≤ (X : ℝ)^δ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [η]; linarith)
  apply hMom X b (X^A) (X^A+1) hX₁ hb hbX (by omega) weight ((X : ℝ)^η) ((X : ℝ)^δ)
    (by positivity) hLB (by positivity) le_rfl hWeight
  intro Y hY
  let n := (X^A+Y)/b + X/b + 1
  have hn : 0 < n := Nat.succ_pos _
  have hYX : Y ≤ X^A := Nat.le_of_lt_succ (Finset.mem_range.mp hY)
  have hnA : n ≤ X^(A+2) := calc
    _ ≤ X^A + Y + X + 1 := by
      dsimp [n]
      have h₁ := Nat.div_le_self (X^A+Y) b
      have h₂ := Nat.div_le_self X b
      omega
    _ ≤ 4 * X^A := by omega
    _ ≤ _ := by
      rw [pow_add, mul_comm 4]
      apply Nat.mul_le_mul_left
      nlinarith
  exact hPoint X n hX₂ hn hnA weight hWeight

#print axioms R37_one_point_and_mean_subpower
#print axioms R37_actual_divisor_moment_initial_window

end GreavesFinite
