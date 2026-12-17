import GreavesRationalFourierMoment

namespace GreavesFinite

open Finset
open scoped BigOperators

theorem activeFourierFreq_size_facts {M : ℕ} {x : ℚ} (hx : x ∈ activeFourierFrequencies M) :
    0 < x.num.natAbs ∧ x.num.natAbs ≤ x.den ∧ x.den ≤ M := by
  obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
  obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hj
  obtain ⟨hr, hrM⟩ := Finset.mem_Icc.mp h1
  obtain ⟨ha, har⟩ := Finset.mem_Ico.mp h2
  have hDenDvd : x.den ∣ j.1 := hjx ▸ centeredRawFrequency_den_dvd hr
  have hDen := (Nat.le_of_dvd hr hDenDvd).trans hrM
  have ⟨hCen, hx0⟩ := centeredRawFrequency_range ha har
  rw [hjx] at hCen hx0
  refine ⟨?_, ?_, hDen⟩
  · by_contra! h
    have hn0 : x.num = 0 := Int.natAbs_eq_zero.mp (by omega)
    exact hx0 (Rat.zero_of_num_zero hn0)
  · have hRep := Rat.num_div_den x
    have hAbs : |(x.num : ℚ)| = (x.num.natAbs : ℚ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hD : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
    rw [← hRep, abs_div, hAbs, abs_of_pos hD] at hCen
    have hh := (div_le_iff₀ hD).1 hCen
    have hCast : (x.num.natAbs : ℚ) ≤ x.den := by linarith
    exact_mod_cast hCast

theorem activeFourierFrequencies_card_le (M : ℕ) :
    (activeFourierFrequencies M).card ≤ M^2 := by
  refine Finset.card_image_le.trans ?_
  rw [rawFourierIndices, Finset.card_sigma]
  have hh : (∑ r ∈ Finset.Icc 1 M, (Finset.Ico 1 r).card) ≤
      ∑ _r ∈ Finset.Icc 1 M, M := by
    apply Finset.sum_le_sum
    intro r hr
    have hh := (Finset.mem_Icc.mp hr).2
    rw [Nat.card_Ico]
    omega
  exact hh.trans_eq (by simp [Nat.card_Icc, pow_two])

/-- Actual high-moment inequality for finitely supported short divisor tests.
    The first term is the diagonal contribution (with explicit dyadic-band
    loss); the second is the off-diagonal contribution from at most one
    incomplete period. The result does not require a uniform estimate to
    be assumed on the original divisor test. -/
theorem actual_short_divisor_test_even_moment (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T C : ℝ, 0 < C ∧ ∀ M : ℕ, 0 < M → T ≤ (↑(M^(2*k) : ℕ) : ℝ) →
      ∀ (weight : ℕ → ℂ) (L : ℝ) (h b s W : ℕ), 0 ≤ L → 0 < b →
      (∀ r : ℕ, 0 < r → r ≤ M → ‖weight r‖ ≤ L) →
      (∑ Y ∈ Finset.range W,
        ‖(∑ j ∈ Finset.range h, shortFourierTestValue weight M ((s+Y)/b+j)) -
          (h : ℂ) * shortFourierZeroMode weight M‖^(2*k)) ≤
        (W : ℝ) * (((Nat.log 2 M : ℝ)+1)^(2*k) *
          (C * (M : ℝ)^ε * (L * (1 + Real.log (M : ℝ)))^(2*k) * (h : ℝ)^k))
        + (↑(b*M^(2*k) : ℕ) : ℝ) *
          (((M : ℝ)^2) * (L * (1+Real.log (M : ℝ))) * (h : ℝ))^(2*k) := by
  obtain ⟨T,C,hC,hBound⟩ := rational_fourier_even_moment_bound k hε
  refine ⟨T,C,hC,?_⟩
  intro M hM hMT weight L h b s W hL hb hWeight
  let D := L*(1+Real.log (M : ℝ))
  let S := activeFourierFrequencies M
  let c := groupedFourierCoefficient weight M h
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (Nat.succ_le_of_lt hM)
  have hD : 0 ≤ D := mul_nonneg hL (by linarith [Real.log_nonneg hM1])
  have hCf : ∀ x ∈ S, ∀ u : ℕ, 0 < u → u ≤ x.num.natAbs →
      ‖c x‖ ≤ D * dyadicFourierMajorant h x.den u := by
    intro x hx u hu hm
    exact groupedFourierCoefficient_majorant weight M h u x L hL hWeight hx hu hm
  have hCsum : (∑ x ∈ S, ‖c x‖) ≤ (M : ℝ)^2 * D * (h : ℝ) := by
    have hCard : (S.card : ℝ) ≤ (M : ℝ)^2 := by exact_mod_cast activeFourierFrequencies_card_le M
    calc
      _ ≤ ∑ _x ∈ S, D * (h : ℝ) := by
        apply Finset.sum_le_sum
        intro x hx
        have hU : 0 < x.num.natAbs := (activeFourierFreq_size_facts hx).1
        refine (hCf x hx 1 (by decide) hU).trans (mul_le_mul_of_nonneg_left ?_ hD)
        dsimp [dyadicFourierMajorant]
        have hDen1 : (1 : ℝ) ≤ x.den := by exact_mod_cast x.den_pos
        have hDenP : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
        apply (div_le_iff₀ hDenP).2
        exact (min_le_left ..).trans (by
          simpa using mul_le_mul_of_nonneg_left hDen1 (show (0 : ℝ) ≤ h by positivity))
      _ = (S.card : ℝ) * D * (h : ℝ) := by simp [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCard hD) (by positivity)
  have hh := hBound M hM hMT S c h D b s W (by positivity) hD hb
    (fun x hx => activeFourierFreq_size_facts hx) hCf
  simp_rw [short_fourier_test_grouped_expansion]
  refine hh.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hCsum _

#print axioms activeFourierFreq_size_facts
#print axioms actual_short_divisor_test_even_moment

end GreavesFinite
