import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

open Filter
open scoped Topology

namespace GreavesV2

noncomputable def roundingX (D : ℕ) : ℕ := ⌈(D : ℝ) * Real.log (D : ℝ) ^ (50 : ℕ)⌉₊

noncomputable def baseHeight (D m : ℕ) : ℝ := Real.log (m : ℝ) / Real.log (D : ℝ)

theorem eventually_roundingX_between (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ D : ℕ in atTop, 2 ≤ D ∧ D ≤ roundingX D ∧
      (roundingX D : ℝ) ≤ (D : ℝ) ^ (1 + ε) := by
  have ht : Tendsto (fun D : ℕ => (D : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog : ∀ᶠ D : ℕ in atTop, 1 ≤ Real.log (D : ℝ) :=
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)
  have ho := (isLittleO_log_rpow_rpow_atTop 50 hε).bound (show (0:ℝ) < 1 / 2 by norm_num)
  have hOn := ht.eventually ho
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog, hOn] with D hD hL hO
  have hDreal : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hDp : (0 : ℝ) < D := by linarith
  have hL0 : 0 ≤ Real.log (D : ℝ) := by linarith
  have hLpow : 1 ≤ Real.log (D : ℝ) ^ (50 : ℕ) := one_le_pow₀ hL
  have hp : 0 ≤ (D : ℝ) ^ ε := Real.rpow_nonneg hDp.le _
  have hpow : Real.log (D : ℝ) ^ (50 : ℕ) ≤ (1/2) * (D : ℝ) ^ ε := by
    change ‖Real.log (D : ℝ) ^ (50 : ℝ)‖ ≤ 1 / 2 * ‖(D : ℝ) ^ ε‖ at hO
    rw [show (50 : ℝ) = ((50:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg hL0 _), Real.norm_of_nonneg hp] at hO
    exact hO
  have hX1 : (D : ℝ) ≤ (roundingX D : ℝ) := by
    dsimp [roundingX]
    exact (by simpa using mul_le_mul_of_nonneg_left hLpow hDp.le :
      (D : ℝ) ≤ (D : ℝ) * Real.log (D : ℝ) ^ (50 : ℕ)).trans (Nat.le_ceil _)
  refine ⟨hD, by exact_mod_cast hX1, ?_⟩
  have h1p : 1 ≤ (D : ℝ) ^ ε := Real.one_le_rpow (by linarith) hε.le
  have h2p : 2 ≤ (D : ℝ) * (D : ℝ) ^ ε := by
    simpa using mul_le_mul hDreal h1p (by norm_num : (0 : ℝ) ≤ 1) hDp.le
  have hce := Nat.ceil_lt_add_one (mul_nonneg hDp.le (pow_nonneg hL0 (50 : ℕ)))
  change (roundingX D : ℝ) < (D : ℝ) * Real.log (D : ℝ) ^ (50 : ℕ) + 1 at hce
  rw [Real.rpow_add hDp, Real.rpow_one]
  have hmult := mul_le_mul_of_nonneg_left hpow hDp.le
  linarith

theorem eventually_roundingX_strict (R : ℕ) (hR : 2 ≤ R)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ D : ℕ in atTop, 2 ≤ D ∧ D ≤ roundingX D ∧
      (roundingX D : ℝ) ^ ((R : ℝ) - δ / 4) <
        (D : ℝ) ^ ((R : ℝ) - δ / 8) := by
  have hRr : (2 : ℝ) ≤ R := by exact_mod_cast hR
  let ε : ℝ := δ / (16 * ((R : ℝ) + 1))
  have hden : 0 < 16 * ((R : ℝ) + 1) := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hh : ε * (16 * ((R : ℝ) + 1)) = δ := div_mul_cancel₀ δ hden.ne'
  have hprod : ε * ((R : ℝ) - δ / 4) ≤ δ / 16 := by
    have := mul_le_mul_of_nonneg_left
      (show (R : ℝ) - δ / 4 ≤ (R : ℝ) + 1 by linarith) hε.le
    linarith
  filter_upwards [eventually_roundingX_between ε hε] with D hD
  have hDr : 1 < (D : ℝ) := by exact_mod_cast (show 1 < D by omega)
  have hX0 : (0 : ℝ) ≤ roundingX D := Nat.cast_nonneg _
  have hExp : 0 ≤ (R : ℝ) - δ/4 := by linarith
  refine ⟨hD.1, hD.2.1, (Real.rpow_le_rpow hX0 hD.2.2 hExp).trans_lt ?_⟩
  rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ D)]
  apply Real.rpow_lt_rpow_of_exponent_lt hDr
  linarith

theorem rpow_baseHeight {D m : ℕ} (hD : 1 < D) (hm : 0 < m) :
    (D : ℝ) ^ baseHeight D m = (m : ℝ) := by
  have hD' : (1 : ℝ) < D := by exact_mod_cast hD
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < D), baseHeight]
  rw [mul_comm, div_mul_cancel₀ _ (Real.log_pos hD').ne', Real.exp_log hm']

theorem baseHeight_mono_base {D X m : ℕ} (hD : 1 < D) (hDX : D ≤ X) :
    baseHeight X m ≤ baseHeight D m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [baseHeight]
  have hD' : (1 : ℝ) < D := by exact_mod_cast hD
  have hDX' : (D : ℝ) ≤ X := by exact_mod_cast hDX
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact div_le_div_of_nonneg_left (Real.log_nonneg hm') (Real.log_pos hD')
    (Real.log_le_log (by linarith) hDX')

theorem baseHeight_le_of_le_rpow {D m : ℕ} {B : ℝ} (hD : 1 < D) (hm : 0 < m)
    (hSize : (m : ℝ) ≤ (D : ℝ) ^ B) : baseHeight D m ≤ B := by
  have hD' : (1 : ℝ) < D := by exact_mod_cast hD
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  apply (div_le_iff₀ (Real.log_pos hD')).2
  have h := Real.log_le_log hm' hSize
  rwa [Real.log_rpow (by linarith : (0 : ℝ) < D)] at h

#print axioms eventually_roundingX_between
#print axioms eventually_roundingX_strict
#print axioms rpow_baseHeight
#print axioms baseHeight_mono_base
#print axioms baseHeight_le_of_le_rpow

end GreavesV2
