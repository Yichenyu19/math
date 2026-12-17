import GreavesV2Finalize
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! R36 exact logarithmic guard scales, without an unchecked asymptotic
comparison in the correction stage. -/

noncomputable section
open Filter GreavesSampling
open scoped Topology
namespace GreavesV2

private theorem repair_window_real_arithmetic {L Y D X J N c : ℝ}
    (hL : 300 ≤ L) (hY : Y = L^8) (hD : 0 < D) (hX : D*L^50 ≤ X)
    (hJ₀ : 0 ≤ J) (hJ : J ≤ 7*L) (hN : 0 < N) (hNL : L^7/800 ≤ N)
    (hc : 0 < c) (hcL : 6272 ≤ c*L^4) :
    J*Real.sqrt (2*Y)/N + J^2*(2*Y)/N^2 ≤ 1/4 ∧
    J+J^2 ≤ (2*L*Real.sqrt (X/D))/4 ∧
    8*J^2*(2*L)*Real.sqrt (X*D) ≤ c*X/(8*Y^2*L^2) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hX0 : 0 < X := (mul_pos hD (pow_pos hL0 _)).trans_le hX
  have hy : 0 < Y := hY.symm ▸ pow_pos hL0 _
  have hy₂ : 0 ≤ 2*Y := by positivity
  have hYsqrt : Real.sqrt (2*Y) ≤ 2*L^4 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hy₂,hY]
    have hp : 0 ≤ L^8 := by positivity
    nlinarith only [hp]
  have hSqBig : 89600 ≤ L^2 := by
    have hh : (300 : ℝ)^2 ≤ L^2 := pow_le_pow_left₀ (by norm_num) hL _
    linarith
  have hT : J*Real.sqrt (2*Y)/N ≤ 1/8 := by
    apply (div_le_iff₀ hN).mpr
    have h₁ := mul_le_mul hJ hYsqrt (Real.sqrt_nonneg _) (by positivity : 0 ≤ 7*L)
    have h₂ : 112*L^5 ≤ L^7/800 := by
      have hh := mul_le_mul_of_nonneg_right hSqBig (show 0 ≤ L^5 by positivity)
      nlinarith only [hh]
    have h₃ : 8*(J*Real.sqrt (2*Y)) ≤ N := calc
      _ ≤ 8*((7*L)*(2*L^4)) := mul_le_mul_of_nonneg_left h₁ (by norm_num)
      _ = 112*L^5 := by ring
      _ ≤ _ := h₂.trans hNL
    linarith
  have hEquiv : (J*Real.sqrt (2*Y)/N)^2 = J^2*(2*Y)/N^2 := by
    rw [div_pow,mul_pow,Real.sq_sqrt hy₂]
  have hT0 : 0 ≤ J*Real.sqrt (2*Y)/N := by positivity
  have hTS := pow_le_pow_left₀ hT0 hT 2
  have hScale : J*Real.sqrt (2*Y)/N + J^2*(2*Y)/N^2 ≤ 1/4 := by
    rw [← hEquiv]
    linarith only [hT,hTS]
  have hXratio : L^50 ≤ X/D := (le_div_iff₀ hD).mpr (by simpa only [mul_comm] using hX)
  have hXsqrt : L^25 ≤ Real.sqrt (X/D) := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    simpa only [← pow_mul] using hXratio
  have hJJ := pow_le_pow_left₀ hJ₀ hJ 2
  have hPoly : 7*L+49*L^2 ≤ (L/2)*L^25 := by
    have hb : 0 ≤ L^2*(L-100) := mul_nonneg (sq_nonneg _) (by linarith)
    have h7 : 7*L ≤ L^2 := by
      have h := mul_le_mul_of_nonneg_right (show 7 ≤ L by linarith) hL0.le
      simpa [pow_two] using h
    have h25 := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL1 (show 2 ≤ 25 by norm_num)) (show 0 ≤ L/2 by positivity)
    nlinarith only [h7,h25,hb]
  have hAdd : J+J^2 ≤ (2*L*Real.sqrt (X/D))/4 := by
    calc
      _ ≤ 7*L+49*L^2 := by nlinarith only [hJ,hJJ]
      _ ≤ (L/2)*L^25 := hPoly
      _ ≤ (L/2)*Real.sqrt (X/D) := mul_le_mul_of_nonneg_left hXsqrt (by positivity)
      _ = _ := by ring
  have hLong : Real.sqrt (X*D)*L^25 ≤ X := by
    apply (sq_le_sq₀ (by positivity) hX0.le).mp
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    rw [← pow_mul]
    norm_num
    calc
      X*D*L^50 = X*(D*L^50) := by ring
      _ ≤ X*X := mul_le_mul_of_nonneg_left hX hX0.le
      _ = X^2 := by ring
  have hRes : 8*J^2*(2*L)*Real.sqrt (X*D) ≤ c*X/(8*Y^2*L^2) := by
    apply (le_div_iff₀ (by positivity : 0 < 8*Y^2*L^2)).mpr
    calc
      _ ≤ (8*(7*L)^2*(2*L)*Real.sqrt (X*D))*(8*Y^2*L^2) := by
        gcongr
      _ = 6272*L^21*Real.sqrt (X*D) := by rw [hY]; ring
      _ ≤ (c*L^4)*L^21*Real.sqrt (X*D) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcL (by positivity)) (by positivity)
      _ = c*(Real.sqrt (X*D)*L^25) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLong hc.le
  exact ⟨hScale,hAdd,hRes⟩

/-- All three scales actually used by the deterministic R36 correction.
The bank size may be any integer above the original ceiling's lower bound. -/
theorem eventually_true_repairWindows (c : ℝ) (hc : 0 < c) :
    ∀ᶠ D : ℕ in atTop, ∀ N : ℕ, 0 < N →
      guardScale D/(100*Real.log (guardScale D)) ≤ (N : ℝ) →
      RepairWindows D N c := by
  have hLog : Tendsto (fun D : ℕ => Real.log (D : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventual_R36_union_budget c hc,hLog.eventually_ge_atTop (300:ℝ),
    hLog.eventually_ge_atTop (6272/c)] with D hU hL hcL
  intro N hN hNlow
  let L := Real.log (D : ℝ)
  let Y := guardScale D
  let X := roundingX D
  let J : ℕ := ⌈6*L⌉₊
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hDpos : 0 < D := hU.1
  have hD0 : 0 < (D : ℝ) := by exact_mod_cast hDpos
  have hJ : (J : ℝ) ≤ 7*L := by
    have hh := Nat.ceil_lt_add_one (show 0 ≤ 6*L by positivity)
    dsimp only [J]
    linarith
  have hJbound (m : ℕ) (hm : 0 < m) (hmB : m ≤ D*⌈2*Y⌉₊^2) :
      m.primeFactors.card ≤ J := by
    have hF : (⌊2*Y⌋₊+1) ≤ D := hU.2.2.2.1
    have hYceil : ⌈2*Y⌉₊ ≤ D := by
      apply Nat.ceil_le.mpr
      exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hF)
    have hpow : D*⌈2*Y⌉₊^2 ≤ D^3 := by
      calc
        _ ≤ D*D^2 := Nat.mul_le_mul_left D (Nat.pow_le_pow_left hYceil _)
        _ = _ := by ring
    have hh := primeFactors_card_le_log hm (hmB.trans hpow)
    have hZ : (m.primeFactors.card : ℝ) ≤ 6*L := by
      push_cast at hh
      rw [Real.log_pow] at hh
      norm_num at hh
      dsimp [L]
      linarith
    exact_mod_cast hZ.trans (Nat.le_ceil (6*L))
  have hY : Y = L^8 := rfl
  have hlogY : 0 < Real.log Y := by
    rw [hY]
    apply Real.log_pos
    exact one_lt_pow₀ (by linarith : 1 < L) (by norm_num)
  have hlogYB : Real.log Y ≤ 8*L := by
    rw [hY,Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos hL0]
  have hNL : L^7/800 ≤ (N : ℝ) := by
    have hh : Y/(800*L) ≤ (N : ℝ) :=
      (div_le_div_of_nonneg_left (by rw [hY]; positivity) (by positivity : 0 < 100*Real.log Y)
        (show 100*Real.log Y ≤ 800*L by linarith)).trans hNlow
    have he : Y/(800*L) = L^7/800 := by
      rw [hY]
      field_simp [hL0.ne']
    rwa [he] at hh
  have hcL' : 6272 ≤ c*L^4 := by
    have hh := (div_le_iff₀ hc).mp hcL
    rw [mul_comm] at hh
    have hp : L ≤ L^4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hL1 (show 1 ≤ 4 by norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_left hp hc.le)
  have hX : (D : ℝ)*L^50 ≤ (X : ℝ) := Nat.le_ceil _
  obtain ⟨hScale,hAdd,hRes⟩ := repair_window_real_arithmetic hL hY hD0 hX
    (Nat.cast_nonneg J) hJ (by exact_mod_cast hN) hNL hc hcL'
  exact ⟨J,hJbound,hScale,hAdd,hRes⟩

/-- In particular the original N=ceil(Y/(100 log Y)) meets the budgets. -/
theorem eventually_true_repairWindows_ceiling (c : ℝ) (hc : 0 < c) :
    ∀ᶠ D : ℕ in atTop, RepairWindows D (guardBankSize (guardScale D)) c := by
  have hLog : Tendsto (fun D : ℕ => Real.log (D : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_true_repairWindows c hc,hLog.eventually_ge_atTop (2:ℝ)]
    with D hW hh
  have hy : 1 < guardScale D := by
    unfold guardScale
    exact one_lt_pow₀ (by linarith) (by norm_num)
  have hp : 0 < guardScale D/(100*Real.log (guardScale D)) :=
    div_pos (zero_lt_one.trans hy) (by have := Real.log_pos hy; positivity)
  exact hW _ (by exact_mod_cast hp.trans_le (Nat.le_ceil _)) (Nat.le_ceil _)

#print axioms repair_window_real_arithmetic
#print axioms eventually_true_repairWindows
#print axioms eventually_true_repairWindows_ceiling
end GreavesV2

#print axioms GreavesV2.repair_window_real_arithmetic
