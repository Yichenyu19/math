import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- FX014. The endgame uses lintegrals on the entire phase space, not a
probability space. H counts incoming hits, B counts defective consecutive
pairs, and kept is a real-valued lower count. The geometric hypotheses
remain explicit, rather than being introduced as axioms. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace FX014.Final

theorem phase_witness {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Set α) (hE : MeasurableSet E) (H B : α → ℝ≥0∞) (mB : Measurable B)
    (kept : α → ℝ) (T D : ℝ) (hT : 0 < T) (hD : 0 < D)
    (outside : ∀ z ∉ E, H z = 0)
    (delete : ∀ z ∈ E, H z ≤ B z + B z + ENNReal.ofReal (kept z))
    (hits : (∫⁻ z, H z ∂μ) = ENNReal.ofReal (2 * T))
    (bad : (∫⁻ z, B z ∂μ) ≤ ENNReal.ofReal (T / 4))
    (support : μ E ≤ ENNReal.ofReal (5 * D)) :
    ∃ z ∈ E, T / (5 * D) ≤ kept z := by
  classical
  let K := T / (5 * D)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKD : K * (5 * D) = T := by
    dsimp [K]
    field_simp
  by_contra hn
  have bound (z : α) (hz : z ∈ E) : kept z ≤ K := by
    exact le_of_lt (lt_of_not_ge fun hc => hn ⟨z, hz, hc⟩)
  have point (z : α) :
      H z ≤ (B z + B z) + E.indicator (fun _ : α => ENNReal.ofReal K) z := by
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz]
      exact (delete z hz).trans (add_le_add_left (ENNReal.ofReal_le_ofReal (bound z hz)) _)
    · rw [outside z hz]
      exact zero_le _
  have raw : ENNReal.ofReal (2*T) ≤ ENNReal.ofReal (T/4) + ENNReal.ofReal (T/4) +
      ENNReal.ofReal K * ENNReal.ofReal (5*D) := calc
    _ = ∫⁻ z, H z ∂μ := hits.symm
    _ ≤ ∫⁻ z, (B z + B z) + E.indicator (fun _ : α => ENNReal.ofReal K) z ∂μ :=
      lintegral_mono point
    _ = (∫⁻ z, B z ∂μ) + (∫⁻ z, B z ∂μ) + ENNReal.ofReal K * μ E := by
      rw [lintegral_add_left (mB.add mB), lintegral_add_left mB, lintegral_indicator_const hE]
    _ ≤ _ := add_le_add (add_le_add bad bad) (mul_le_mul_left' support _)
  have hq : 0 ≤ T / 4 := by positivity
  rw [← ENNReal.ofReal_mul hK, hKD, ← ENNReal.ofReal_add hq hq,
    ← ENNReal.ofReal_add (add_nonneg hq hq) hT.le] at raw
  have hraw := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (add_nonneg hq hq) hT.le)).mp raw
  linarith

/-- The parameter choice e h = 2⁻¹⁵ controls the complete short-pair budget,
including the older, larger annular comparison constant 864. -/
theorem budget (n e h : ℝ) (hn : 0 ≤ n) (he : 0 ≤ e)
    (heh : e*h = 1/32768) : 864*n*e^2*h ≤ n*e/4 := by
  have hh : 864*n*e^2*h = 864*(n*e)*(e*h) := by ring
  rw [hh, heh]
  nlinarith [mul_nonneg hn he]

/-- Parameterized by the positive cube root t of n/D; no approximation to
that cube root occurs. A derivative of the geometric lemma, NOT a theorem
that all finite planar inputs satisfy its displayed hypotheses. -/
theorem cube_witness {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (E : Set α) (hE : MeasurableSet E) (H B : α → ℝ≥0∞) (mB : Measurable B)
    (kept : α → ℝ) (n D t e h : ℝ) (hD : 0 < D) (ht : 0 < t)
    (hcube : n = D * t^3) (heq : e * t = 1/262144)
    (heh : e * h = 1/32768)
    (outside : ∀ z ∉ E, H z = 0)
    (delete : ∀ z ∈ E, H z ≤ B z + B z + ENNReal.ofReal (kept z))
    (hits : (∫⁻ z, H z ∂μ) = ENNReal.ofReal (2*(n*e)))
    (bad : (∫⁻ z, B z ∂μ) ≤ ENNReal.ofReal (864*n*e^2*h))
    (support : μ E ≤ ENNReal.ofReal (5*D)) :
    ∃ z ∈ E, t^2/(5*262144) ≤ kept z := by
  have hn : 0 < n := by rw [hcube]; positivity
  have he : 0 < e := by
    by_contra he'
    have := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt he') ht.le
    linarith
  have hb := bad.trans (ENNReal.ofReal_le_ofReal (budget n e h hn.le he.le heh))
  obtain ⟨z,hz,hk⟩ := phase_witness μ E hE H B mB kept (n*e) D
    (mul_pos hn he) hD outside delete hits hb support
  refine ⟨z,hz,?_⟩
  have scale : n*e/(5*D) = t^2/(5*262144) := by
    rw [hcube]
    field_simp
    nlinarith only [heq]
  rwa [scale] at hk

#print axioms phase_witness
#print axioms budget
#print axioms cube_witness
end FX014.Final
