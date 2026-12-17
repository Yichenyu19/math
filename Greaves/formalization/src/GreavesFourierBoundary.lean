import GreavesActualShortTestMoment

namespace GreavesFinite

open Finset
open scoped BigOperators

/-- Removing the floor in the central length changes it by less than one. -/
theorem real_quotient_floor_error_lt_one {X b : ℕ} (hb : 0 < b) :
    0 ≤ (X : ℝ)/(b : ℝ) - (↑(X/b : ℕ) : ℝ) ∧
      (X : ℝ)/(b : ℝ) - (↑(X/b : ℕ) : ℝ) < 1 := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hm : X < (X/b+1)*b := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (X/b) b]
    have h := Nat.div_add_mod X b
    have hR := Nat.mod_lt X hb
    omega
  have hl : (X : ℝ)/(b : ℝ) < (↑(X/b : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hbR).2
    exact_mod_cast hm
  have hle : (↑(X/b : ℕ) : ℝ) ≤ (X : ℝ)/(b : ℝ) := Nat.cast_div_le
  constructor <;> linarith

/-- The two interval quotients differ by floor(X/b) or by one more
    than that integer. -/
theorem floor_quotient_interval_top (Y X b : ℕ) (hb : 0 < b) :
    (Y+X)/b = Y/b + X/b ∨ (Y+X)/b = Y/b + X/b + 1 := by
  rw [Nat.add_div hb]
  split <;> omega

/-- Quotient interval with its possible final point removed, in exactly
    the shifted zero-based form used by the Fourier expansion. -/
private theorem quotient_short_base_sum (f : ℕ → ℂ) (m h : ℕ) :
    (∑ n ∈ Finset.Ioc m (m+h), f n) =
      ∑ j ∈ Finset.range h, f (m+1+j) := by
  have hh : Finset.Ioc m (m+h) = Finset.Ico (m+1) (m+h+1) := by
    ext j
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  rw [hh, Finset.sum_Ico_eq_sum_range]
  rw [show m+h+1-(m+1)=h by omega]

/-- Actual centered quotient-interval sum. -/
noncomputable def actualQuotientTest (f : ℕ → ℂ) (μ : ℂ) (X b Y : ℕ) : ℂ :=
  (∑ n ∈ Finset.Ioc (Y/b) ((Y+X)/b), f n) - (↑((X : ℝ)/(b : ℝ)) : ℂ) * μ

/-- The centered test of the fixed integer length used in Fourier. -/
def roundedQuotientTest (f : ℕ → ℂ) (μ : ℂ) (X b Y : ℕ) : ℂ :=
  (∑ j ∈ Finset.range (X/b), f (Y/b+1+j)) - (↑(X/b : ℕ) : ℂ) * μ

/-- Changing from the fixed short progression to the paper's actual
    quotient interval costs at most one sample and one mean value. -/
theorem actual_quotient_test_boundary_le (f : ℕ → ℂ) (μ : ℂ) (X b Y : ℕ) (hb : 0 < b) :
    ‖actualQuotientTest f μ X b Y - roundedQuotientTest f μ X b Y‖ ≤
      ‖f (Y/b + X/b + 1)‖ + ‖μ‖ := by
  obtain ⟨h₁,h₂⟩ := real_quotient_floor_error_lt_one (X := X) hb
  let e : ℝ := (X : ℝ)/(b : ℝ) - (↑(X/b : ℕ) : ℝ)
  have he0 : 0 ≤ e := h₁
  have he1 : e ≤ 1 := h₂.le
  have hbias : ‖-(e : ℂ)*μ‖ ≤ ‖μ‖ := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg he0]
    simpa using mul_le_mul_of_nonneg_right he1 (norm_nonneg μ)
  unfold actualQuotientTest roundedQuotientTest
  rcases floor_quotient_interval_top Y X b hb with hh | hh
  · rw [hh, quotient_short_base_sum]
    have hEq : ((∑ j ∈ Finset.range (X/b), f (Y/b+1+j)) -
        (↑((X : ℝ)/(b : ℝ)) : ℂ) * μ) -
        ((∑ j ∈ Finset.range (X/b), f (Y/b+1+j)) - (↑(X/b : ℕ) : ℂ) * μ) =
        -(e : ℂ)*μ := by
      dsimp [e]
      push_cast
      ring
    rw [hEq]
    linarith [norm_nonneg (f (Y/b + X/b + 1))]
  · rw [hh, Finset.sum_Ioc_succ_top (a := Y/b) (b := Y/b+X/b) (Nat.le_add_right ..), quotient_short_base_sum]
    have hEq : ((∑ j ∈ Finset.range (X/b), f (Y/b+1+j)) + f (Y/b+X/b+1) -
        (↑((X : ℝ)/(b : ℝ)) : ℂ) * μ) -
        ((∑ j ∈ Finset.range (X/b), f (Y/b+1+j)) - (↑(X/b : ℕ) : ℂ) * μ) =
        f (Y/b+X/b+1) + (-(e : ℂ)*μ) := by
      dsimp [e]
      push_cast
      ring
    rw [hEq]
    exact (norm_add_le _ _).trans (add_le_add (le_refl _) hbias)

/-- One bounded boundary error changes the even moment by a bounded
    additional per-translate contribution. -/
theorem actual_quotient_test_moment_boundary (f : ℕ → ℂ) (μ : ℂ) (X b s W k : ℕ)
    (hb : 0 < b) (B : ℝ) (hB : 0 ≤ B)
    (hMax : ∀ Y ∈ Finset.range W, ‖f ((s+Y)/b + X/b + 1)‖ + ‖μ‖ ≤ B) :
    (∑ Y ∈ Finset.range W, ‖actualQuotientTest f μ X b (s+Y)‖^(2*k)) ≤
      (2 : ℝ)^(2*k) * ((∑ Y ∈ Finset.range W, ‖roundedQuotientTest f μ X b (s+Y)‖^(2*k)) +
        (W : ℝ)*B^(2*k)) := by
  let n := 2*k
  have hOne : ∀ Y ∈ Finset.range W, ‖actualQuotientTest f μ X b (s+Y)‖^n ≤
      (2 : ℝ)^n * (‖roundedQuotientTest f μ X b (s+Y)‖^n + B^n) := by
    intro Y hY
    let a := actualQuotientTest f μ X b (s+Y)
    let r := roundedQuotientTest f μ X b (s+Y)
    have ha : ‖a‖ ≤ ‖r‖ + B := by
      calc
        _ = ‖r + (a-r)‖ := by congr 1; ring
        _ ≤ ‖r‖ + ‖a-r‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) ((actual_quotient_test_boundary_le f μ X b (s+Y) hb).trans
          (hMax Y hY))
    let z := max ‖r‖ B
    have hz : 0 ≤ z := (norm_nonneg r).trans (le_max_left ..)
    have hm : ‖r‖+B ≤ 2*z := by
      have hr : ‖r‖ ≤ z := le_max_left .. 
      have hb' : B ≤ z := le_max_right ..
      linarith
    have hPow : z^n ≤ ‖r‖^n + B^n := by
      dsimp [z]
      rcases le_total ‖r‖ B with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (pow_nonneg hB _)
    calc
      _ ≤ (2*z)^n := pow_le_pow_left₀ (norm_nonneg _) (ha.trans hm) _
      _ = (2 : ℝ)^n*z^n := mul_pow ..
      _ ≤ _ := mul_le_mul_of_nonneg_left hPow (by positivity)
  have h := Finset.sum_le_sum hOne
  exact h.trans_eq (by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp [n])

#print axioms actual_quotient_test_boundary_le
#print axioms actual_quotient_test_moment_boundary

/-- The explicit moment inequality now applies to the *actual*
    quotient interval, with the paper's real central length X/b. The
    hypothesis B bounds the single extra point and the mean value, not
    a moment or concentration estimate. -/
theorem actual_quotient_short_test_even_moment (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T C : ℝ, 0 < C ∧ ∀ M : ℕ, 0 < M → T ≤ (↑(M^(2*k) : ℕ) : ℝ) →
      ∀ (weight : ℕ → ℂ) (L B : ℝ) (X b s W : ℕ), 0 ≤ L → 0 ≤ B → 0 < b →
      (∀ r : ℕ, 0 < r → r ≤ M → ‖weight r‖ ≤ L) →
      (∀ Y ∈ Finset.range W, ‖shortFourierTestValue weight M ((s+Y)/b + X/b + 1)‖ +
        ‖shortFourierZeroMode weight M‖ ≤ B) →
      (∑ Y ∈ Finset.range W,
        ‖actualQuotientTest (shortFourierTestValue weight M)
          (shortFourierZeroMode weight M) X b (s+Y)‖^(2*k)) ≤
        (2 : ℝ)^(2*k) * ((W : ℝ) * (((Nat.log 2 M : ℝ)+1)^(2*k) *
            (C * (M : ℝ)^ε * (L * (1 + Real.log (M : ℝ)))^(2*k) * (↑(X/b : ℕ) : ℝ)^k))
          + (↑(b*M^(2*k) : ℕ) : ℝ) *
            (((M : ℝ)^2) * (L * (1+Real.log (M : ℝ))) * (↑(X/b : ℕ) : ℝ))^(2*k)
          + (W : ℝ)*B^(2*k)) := by
  obtain ⟨T,C,hC,hRound⟩ := actual_short_divisor_test_even_moment k hε
  refine ⟨T,C,hC,?_⟩
  intro M hM hMT weight L B X b s W hL hB hb hWeight hMax
  have hBound := actual_quotient_test_moment_boundary
    (shortFourierTestValue weight M) (shortFourierZeroMode weight M) X b s W k hb B hB hMax
  have hAlign : ∀ Y, (s+b+Y)/b = (s+Y)/b + 1 := by
    intro Y
    have he : s+b+Y = (s+Y)+b*1 := by omega
    rw [he, Nat.add_mul_div_left _ _ hb]
  have hRounded := hRound M hM hMT weight L (X/b) (b) (s+b) W hL hb hWeight
  simp_rw [hAlign, Nat.add_assoc] at hRounded
  refine hBound.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ (le_refl _)) (by positivity))
  simpa only [roundedQuotientTest, Nat.add_assoc] using hRounded

#print axioms actual_quotient_short_test_even_moment

end GreavesFinite

#print axioms GreavesFinite.quotient_short_base_sum
