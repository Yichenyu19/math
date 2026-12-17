import GreavesRealEnvelope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.Bounded

open Filter Set
open scoped Topology ContDiff

namespace GreavesRealTail

noncomputable def fixedCutoff (t : ℝ) : ℝ := Real.smoothTransition (2-t)

theorem fixedCutoff_one {t : ℝ} (ht : t ≤ 1) : fixedCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem fixedCutoff_zero {t : ℝ} (ht : 2 ≤ t) : fixedCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem fixedCutoff_contDiff : ContDiff ℝ ∞ fixedCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem fixedCutoff_deriv_support : HasCompactSupport (deriv fixedCutoff) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2))
  intro t ht
  by_contra! hn
  have hn' := not_and_or.mp (show ¬ ((1 : ℝ) ≤ t ∧ t ≤ 2) from hn)
  rcases hn' with hl | hr
  · have hlocal : fixedCutoff =ᶠ[𝓝 t] (fun _ : ℝ => 1) :=
      Filter.mem_of_superset (Iio_mem_nhds (lt_of_not_ge hl)) fun z hz => fixedCutoff_one (le_of_lt hz)
    exact ht (by simpa using hlocal.deriv_eq)
  · have hlocal : fixedCutoff =ᶠ[𝓝 t] (fun _ : ℝ => 0) :=
      Filter.mem_of_superset (Ioi_mem_nhds (lt_of_not_ge hr)) fun z hz => fixedCutoff_zero (le_of_lt hz)
    exact ht (by simpa using hlocal.deriv_eq)

theorem fixedCutoff_bounds :
    ∃ M₀ M₁ M₂ M₃ : ℝ,
      (∀ t, HasDerivAt fixedCutoff (deriv fixedCutoff t) t) ∧
      (∀ t, HasDerivAt (deriv fixedCutoff) (deriv (deriv fixedCutoff) t) t) ∧
      (∀ t, HasDerivAt (deriv (deriv fixedCutoff)) (deriv (deriv (deriv fixedCutoff)) t) t) ∧
      (∀ t, |fixedCutoff t| ≤ M₀) ∧ (∀ t, |deriv fixedCutoff t| ≤ M₁) ∧
      (∀ t, |deriv (deriv fixedCutoff) t| ≤ M₂) ∧
      (∀ t, |deriv (deriv (deriv fixedCutoff)) t| ≤ M₃) := by
  have h1 : ContDiff ℝ ∞ (deriv fixedCutoff) :=
    (contDiff_infty_iff_deriv.mp fixedCutoff_contDiff).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv fixedCutoff)) :=
    (contDiff_infty_iff_deriv.mp h1).2
  have h3 : ContDiff ℝ ∞ (deriv (deriv (deriv fixedCutoff))) :=
    (contDiff_infty_iff_deriv.mp h2).2
  obtain ⟨M₁, hM₁⟩ := h1.continuous.bounded_above_of_compact_support fixedCutoff_deriv_support
  obtain ⟨M₂, hM₂⟩ := h2.continuous.bounded_above_of_compact_support fixedCutoff_deriv_support.deriv
  obtain ⟨M₃, hM₃⟩ := h3.continuous.bounded_above_of_compact_support fixedCutoff_deriv_support.deriv.deriv
  refine ⟨1, M₁, M₂, M₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact (fixedCutoff_contDiff.differentiable (by simp) t).hasDerivAt
  · intro t
    exact (h1.differentiable (by simp) t).hasDerivAt
  · intro t
    exact (h2.differentiable (by simp) t).hasDerivAt
  · intro t
    unfold fixedCutoff
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · simpa only [Real.norm_eq_abs] using hM₁
  · simpa only [Real.norm_eq_abs] using hM₂
  · simpa only [Real.norm_eq_abs] using hM₃

#print axioms fixedCutoff_deriv_support
#print axioms fixedCutoff_bounds

end GreavesRealTail
