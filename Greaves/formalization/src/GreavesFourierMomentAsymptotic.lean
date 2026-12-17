import GreavesFourierBoundary

namespace GreavesFinite

open Finset Filter
open scoped BigOperators

private theorem eventually_affine_log_le_rpow {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) :
    ∃ T : ℝ, ∀ x ≥ T, 1 + c * Real.log x ≤ x^η := by
  have hc1 : 0 < c+1 := by linarith
  obtain ⟨T₁,hT₁⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_atTop hη).bound
      (show 0 < (1 : ℝ)/(2*(c+1)) by positivity))
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hη).eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨max T₁ (max T₂ 1), ?_⟩
  intro x hx
  have hx₁ := (le_max_left T₁ _).trans hx
  have htail := (le_max_right T₁ _).trans hx
  have hx₂ := (le_max_left T₂ _).trans htail
  have hxP : 1 ≤ x := (le_max_right T₂ _).trans htail
  have hp : 0 ≤ x := by linarith
  have hLog0 := Real.log_nonneg hxP
  have hS := hT₁ x hx₁
  rw [Real.norm_of_nonneg hLog0, Real.norm_of_nonneg (Real.rpow_nonneg hp _)] at hS
  have hDiv : Real.log x ≤ x^η/(2*(c+1)) := by simpa [one_div, div_eq_mul_inv, mul_comm] using hS
  have hMul := (le_div_iff₀ (show 0 < 2*(c+1) by positivity)).1 hDiv
  have hPow : 2 ≤ x^η := hT₂ x hx₂
  linarith

private theorem log_two_nat_le (M : ℕ) (hM : 0 < M) :
    (Nat.log 2 M : ℝ) ≤ Real.log (M : ℝ) / Real.log 2 := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply (le_div_iff₀ hL).2
  have hhp := Nat.pow_log_le_self 2 hM.ne'
  have hp : ((2 : ℝ)^(Nat.log 2 M)) ≤ (M : ℝ) := by exact_mod_cast hhp
  have h := Real.log_le_log (by positivity) hp
  rwa [Real.log_pow] at h

/-- R37-sized moment for the actual quotient interval. At every prescribed
    positive loss ν the coefficients and one-point boundary need only be
    bounded by a smaller fixed power. The translation window can be a
    sufficiently large fixed power, explicitly quantified in hA. -/
theorem R37_quotient_moment_subpower (k L A : ℕ) (ν : ℝ)
    (hk : 0 < k) (hL : 0 < L) (hν : 0 < ν)
    (hA : 1 + (3*L+2)*(2*k) ≤ A) :
    ∃ η T : ℝ, 0 < η ∧ ∀ X b s W : ℕ, T ≤ (X : ℝ) → 0 < b → b ≤ X → X^A ≤ W →
      ∀ (weight : ℕ → ℂ) (Lambda B : ℝ),
      0 ≤ Lambda → Lambda ≤ (X : ℝ)^η → 0 ≤ B → B ≤ (X : ℝ)^η →
      (∀ r : ℕ, 0 < r → r ≤ X^L → ‖weight r‖ ≤ Lambda) →
      (∀ Y ∈ Finset.range W, ‖shortFourierTestValue weight (X^L) ((s+Y)/b + X/b + 1)‖ +
        ‖shortFourierZeroMode weight (X^L)‖ ≤ B) →
      (∑ Y ∈ Finset.range W, ‖actualQuotientTest (shortFourierTestValue weight (X^L))
          (shortFourierZeroMode weight (X^L)) X b (s+Y)‖^(2*k)) ≤
        (W : ℝ) * (X : ℝ)^ν * ((X : ℝ)/(b : ℝ))^k := by
  let n := 2*k
  let η := min (1/2 : ℝ) (ν/(16*((k : ℝ)+1)))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1/2 := min_le_left ..
  have hην : η ≤ ν/(16*((k : ℝ)+1)) := min_le_right ..
  let ε := η / ((L : ℝ)+1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨T₀,C,hC,hMom⟩ := actual_quotient_short_test_even_moment k hε
  obtain ⟨T₁,hT₁⟩ := eventually_affine_log_le_rpow (c := (L : ℝ)) (by positivity) hη
  obtain ⟨T₂,hT₂⟩ := eventually_affine_log_le_rpow
    (c := (L : ℝ)/(Real.log 2)) (by positivity) hη
  let G : ℝ := max C (3*(2 : ℝ)^n)
  obtain ⟨T₃,hT₃⟩ := eventually_atTop.mp ((tendsto_rpow_atTop hη).eventually (eventually_ge_atTop G))
  refine ⟨η, max T₀ (max T₁ (max T₂ (max T₃ 1))), hη, ?_⟩
  intro X b s W hX hb hbX hW weight Lambda B hLambda0 hLambda hB0 hB hWeight hBoundary
  let x : ℝ := X
  let z := x^η
  let M := X^L
  let D := Lambda*(1+Real.log (M : ℝ))
  let F := (X/b : ℕ)
  let H : ℝ := x/(b : ℝ)
  have hX₀ := (le_max_left T₀ _).trans hX
  have ht₀ := (le_max_right T₀ _).trans hX
  have hX₁ := (le_max_left T₁ _).trans ht₀
  have ht₁ := (le_max_right T₁ _).trans ht₀
  have hX₂ := (le_max_left T₂ _).trans ht₁
  have ht₂ := (le_max_right T₂ _).trans ht₁
  have hX₃ := (le_max_left T₃ _).trans ht₂
  have hx1 : 1 ≤ x := (le_max_right T₃ _).trans ht₂
  have hxP : 0 < x := by linarith
  have hXp : 0 < X := by exact_mod_cast (show (0 : ℝ) < (X : ℝ) from hxP)
  have hMpos : 0 < M := Nat.pow_pos hXp
  have hM : (M : ℝ) = x^L := by simp [M, x]
  have hxM : x ≤ (M : ℝ) := by
    rw [hM]
    simpa using pow_right_mono₀ hx1 (Nat.succ_le_of_lt hL)
  have hMT : T₀ ≤ (↑(M^n : ℕ) : ℝ) := by
    have hMn : M ≤ M^n := by
      simpa only [pow_one] using Nat.pow_le_pow_right hMpos (show 1 ≤ n by dsimp [n]; omega)
    have hMnR : (M : ℝ) ≤ (↑(M^n : ℕ) : ℝ) := Nat.cast_le.mpr hMn
    exact hX₀.trans (hxM.trans hMnR)
  have hz1 : 1 ≤ z := Real.one_le_rpow hx1 hη.le
  have hzP : 0 < z := by linarith
  have hCz : C ≤ z := (le_max_left C _).trans (hT₃ x hX₃)
  have hThree : 3*(2 : ℝ)^n ≤ z := (le_max_right C _).trans (hT₃ x hX₃)
  have hLogM : Real.log (M : ℝ) = (L : ℝ)*Real.log x := by rw [hM, Real.log_pow]
  have hLog1 : 1+Real.log (M : ℝ) ≤ z := by rw [hLogM]; exact hT₁ x hX₁
  have hLog2 : (Nat.log 2 M : ℝ)+1 ≤ z := by
    have hh := log_two_nat_le M hMpos
    rw [hLogM] at hh
    have hl2 := hT₂ x hX₂
    have he : (L : ℝ)/Real.log 2 * Real.log x = (L : ℝ)*Real.log x/Real.log 2 := by ring
    rw [he] at hl2
    linarith
  have hMε : (M : ℝ)^ε ≤ z := by
    rw [hM, ← Real.rpow_natCast, ← Real.rpow_mul hxP.le]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    have hh : (L : ℝ)*ε ≤ ((L : ℝ)+1)*ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
    have he : ((L : ℝ)+1)*ε = η := by dsimp [ε]; field_simp
    exact hh.trans_eq he
  have hD0 : 0 ≤ D := mul_nonneg hLambda0
    (by linarith [Real.log_nonneg (hx1.trans hxM)])
  have hDz2 : D ≤ z^2 := by rw [pow_two]; exact mul_le_mul hLambda hLog1 (by positivity) hzP.le
  have hz2x : z^2 ≤ x := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxP.le]
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 (show η * (2 : ℝ) ≤ 1 by linarith)
  have hDx : D ≤ x := hDz2.trans hz2x
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hbX' : (b : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hbX
  have hH1 : 1 ≤ H := by
    dsimp [H]
    exact (le_div_iff₀ hbR).2 (by simpa using hbX')
  have hFx : (F : ℝ) ≤ x := by dsimp [x, F]; exact_mod_cast Nat.div_le_self X b
  have hFH : (F : ℝ) ≤ H := Nat.cast_div_le
  have hHW : (x^A) ≤ (W : ℝ) := by dsimp [x]; exact_mod_cast hW
  have hW0 : (0 : ℝ) ≤ W := by positivity
  have hK1 : 1 ≤ H^k := one_le_pow₀ hH1
  have hfZ1 : 1 ≤ z^(3*n+2) := one_le_pow₀ hz1
  have hRounded := hMom M hMpos hMT weight Lambda B X b s W hLambda0 hB0 hb hWeight hBoundary
  change _ ≤ (W : ℝ) * x^ν * H^k
  have hDiagScale : ((Nat.log 2 M : ℝ)+1)^n *
      (C * (M : ℝ)^ε * D^n * (F : ℝ)^k) ≤ z^(3*n+2) * H^k := by
    calc
      _ ≤ z^n * (z*z*(z^2)^n*H^k) := by gcongr
      _ = _ := by
        rw [← pow_mul]
        calc
          _ = (z^n * z^2 * z^(2*n)) * H^k := by ring
          _ = _ := by rw [← pow_add, ← pow_add]; congr 2; ring
  have hOffScale : (↑(b*M^n : ℕ) : ℝ) * ((M : ℝ)^2 * D * (F : ℝ))^n ≤ (W : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow, hM]
    have hInner : ((x^L)^2*x*x) = x^(2*L+2) := by
      rw [← pow_mul, mul_comm L 2, pow_add, pow_two]
      ring
    calc
      _ ≤ (x * (x^L)^n) * (((x^L)^2*x*x)^n) := by gcongr
      _ = x^(1 + (3*L+2)*n) := by
        rw [hInner, ← pow_mul, ← pow_mul]
        calc
          _ = (x^1 * x^(L*n)) * x^((2*L+2)*n) := by rw [pow_one]
          _ = _ := by rw [← pow_add, ← pow_add]; congr 1; ring
      _ ≤ x^A := pow_right_mono₀ hx1 hA
      _ ≤ _ := hHW
  have hBoundaryScale : B^n ≤ z^(3*n+2) * H^k := by
    calc
      _ ≤ z^n := pow_le_pow_left₀ hB0 hB _
      _ ≤ z^(3*n+2) := pow_right_mono₀ hz1 (by omega)
      _ ≤ _ := by
        have hp : 0 ≤ z^(3*n+2) := by positivity
        simpa only [mul_one] using (mul_le_mul_of_nonneg_left hK1 hp)
  have hOffFinal : (W : ℝ) ≤ (W : ℝ)*z^(3*n+2)*H^k := by
    have h := mul_le_mul hfZ1 hK1 (show (0 : ℝ) ≤ 1 by norm_num) (by positivity)
    rw [one_mul] at h
    have hh := mul_le_mul_of_nonneg_left h hW0
    simpa [mul_assoc] using hh
  have hN : η*((3*n+3 : ℕ) : ℝ) ≤ ν := by
    have h1 := mul_le_mul_of_nonneg_right hην
      (show 0 ≤ (↑(3*n+3 : ℕ) : ℝ) by positivity)
    refine h1.trans ?_
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show (0 : ℝ) < 16*((k : ℝ)+1) by positivity)).2
    push_cast
    simp only [n, Nat.cast_ofNat, Nat.cast_mul]
    nlinarith only [mul_nonneg hν.le (show (0 : ℝ) ≤ k by positivity), hν]
  have hFinalPower : z^(3*n+3) ≤ x^ν := by
    dsimp [z]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hxP.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hN
  refine hRounded.trans ?_
  change (2 : ℝ)^n * ((W : ℝ) * (((Nat.log 2 M : ℝ)+1)^n *
          (C * (M : ℝ)^ε * D^n * (F : ℝ)^k)) +
        (↑(b*M^n : ℕ) : ℝ) * (((M : ℝ)^2) * D * (F : ℝ))^n +
        (W : ℝ)*B^n) ≤ _
  let R := (W : ℝ)*z^(3*n+2)*H^k
  calc
    _ ≤ (2 : ℝ)^n * (R+R+R) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add (add_le_add
        (by simpa [R, mul_assoc] using mul_le_mul_of_nonneg_left hDiagScale hW0)
        (hOffScale.trans hOffFinal))
        (by simpa [R, mul_assoc] using mul_le_mul_of_nonneg_left hBoundaryScale hW0)
    _ = (3*(2 : ℝ)^n)*R := by ring
    _ ≤ z*R := mul_le_mul_of_nonneg_right hThree (by dsimp [R]; positivity)
    _ = (W : ℝ)*z^(3*n+3)*H^k := by
      dsimp [R]
      rw [show 3*n+3=3*n+2+1 by omega, pow_succ]
      ring
    _ ≤ _ := by gcongr

#print axioms R37_quotient_moment_subpower

end GreavesFinite

#print axioms GreavesFinite.eventually_affine_log_le_rpow

#print axioms GreavesFinite.log_two_nat_le
