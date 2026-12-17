import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! Analytic parameter-comparison bridge for the deterministic R37 label switch.
The invoked input bounds are stated explicitly; they are not supplied by this file. -/

namespace GreavesLabels

open Filter Asymptotics
open scoped Topology

/-- A strict power gap dominates the logarithmic loss in the available edge count. -/
theorem eventual_power_lt_div_log {a b P c : ℝ}
    (hab : a < b) (hP : 0 < P) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, P * x^a < c * x^b / Real.log x := by
  have hε : 0 < c / (2 * P) := div_pos hc (by positivity)
  have hs := (Asymptotics.isLittleO_iff.mp
    (isLittleO_log_rpow_atTop (sub_pos.mpr hab))) hε
  filter_upwards [eventually_gt_atTop (1 : ℝ), hs] with x hx hslow
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlog := Real.log_pos hx
  simp only [Real.norm_eq_abs, abs_of_nonneg hlog.le,
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hslow
  have hpow : x ^ a * x ^ (b - a) = x ^ b := by
    rw [← Real.rpow_add hx0]
    ring_nf
  have hpos : 0 < x ^ b := Real.rpow_pos_of_pos hx0 _
  apply (lt_div_iff₀ hlog).mpr
  calc
    _ ≤ (P * x ^ a) * (c / (2 * P) * x ^ (b - a)) :=
      mul_le_mul_of_nonneg_left hslow (by positivity)
    _ = (c / 2) * x ^ b := by
      rw [← hpow]
      field_simp
    _ < c * x ^ b := by gcongr; linarith

/-- With the R37 bounds on free degrees, all-label degrees and the minimal
per-class edge count, the deterministic switching inequality holds eventually
and uniformly over every family supplied by the last quantifier. -/
theorem eventual_label_switch_budget
    {γ : Type*} (suitable : ℝ → γ → Prop) (D M : ℝ → ℕ) (N : ℝ → γ → ℕ) (B : ℕ)
    {t a cD cM cN : ℝ}
    (hgap : a < t / 2) (hcD : 0 < cD) (hcM : 0 < cM) (hcN : 0 < cN)
    (hD : ∀ᶠ x : ℝ in atTop, (D x : ℝ) ≤ cD * x^(t/2))
    (hM : ∀ᶠ x : ℝ in atTop, (M x : ℝ) ≤ cM * x^(1-t))
    (hN : ∀ᶠ x : ℝ in atTop, ∀ u, suitable x u → cN * x^(1-a) / Real.log x ≤ (N x u : ℝ)) :
    ∀ᶠ x : ℝ in atTop, ∀ u, suitable x u → 2 * B^2 * D x * M x < N x u := by
  let P := (2 * (B : ℝ)^2 + 1) * cD * cM
  have hP : 0 < P := by dsimp [P]; positivity
  have hh := eventual_power_lt_div_log (a := 1-t/2) (b := 1-a) (by linarith) hP hcN
  filter_upwards [eventually_gt_atTop (1 : ℝ), hD, hM, hN, hh] with x hx hd hm hn h
  intro u hu
  have hx0 : 0 < x := zero_lt_one.trans hx
  have he : x ^ (t / 2) * x ^ (1 - t) = x ^ (1 - t / 2) := by
    rw [← Real.rpow_add hx0]
    ring_nf
  have hDM : (D x : ℝ) * (M x : ℝ) ≤ (cD * x^(t/2)) * (cM * x^(1-t)) :=
    mul_le_mul hd hm (by positivity) (by positivity)
  have hR : 2 * (B : ℝ)^2 * (D x : ℝ) * (M x : ℝ) < (N x u : ℝ) := by
    calc
      _ = (2 * (B : ℝ)^2) * ((D x : ℝ) * (M x : ℝ)) := by ring
      _ ≤ (2 * (B : ℝ)^2) * ((cD * x^(t/2)) * (cM * x^(1-t))) :=
        mul_le_mul_of_nonneg_left hDM (by positivity)
      _ ≤ P * x^(1-t/2) := by
        have hn : 2 * (B : ℝ)^2 ≤ 2 * (B : ℝ)^2 + 1 := by linarith
        calc
          _ = (2 * (B : ℝ)^2) * (cD * cM * (x^(t/2) * x^(1-t))) := by ring
          _ ≤ (2 * (B : ℝ)^2 + 1) * (cD * cM * (x^(t/2) * x^(1-t))) :=
            mul_le_mul_of_nonneg_right hn (by positivity)
          _ = _ := by rw [he]; dsimp [P]; ring
      _ < cN * x^(1-a) / Real.log x := h
      _ ≤ _ := hn u hu
  exact_mod_cast hR

#print axioms eventual_power_lt_div_log
#print axioms eventual_label_switch_budget
end GreavesLabels
