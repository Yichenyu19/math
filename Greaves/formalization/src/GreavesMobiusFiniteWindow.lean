import GreavesMobiusSeries
import Mathlib.Analysis.SpecificLimits.Normed

open MeasureTheory Finset Filter
open scoped BigOperators
noncomputable section
namespace GreavesSupport

abbrev tupleMeasure (ν : Measure ℝ) (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ => ν)

def radialAbs (K : (n : ℕ) → (Fin n → ℝ) → ℝ) (R : ℝ) (k : ℕ) : (Fin k → ℝ) → ℝ :=
  {x | (∑ i, x i) ≤ R}.indicator (fun x => ‖K k x‖)

theorem locally_bounded_reverse_integral
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (K : (n : ℕ) → (Fin n → ℝ) → ℝ) (hK : ∀ k, Measurable (K k))
    (φ : ℝ → ℝ) (hφ : Measurable φ) (R H : ℝ) (hH : 0 ≤ H)
    (hmax : ∀ t, ‖φ t‖ ≤ H) (hwindow : ∀ t > R, φ t = 0)
    (k j : ℕ) (hlocal : Integrable (radialAbs K R k) (tupleMeasure ν k)) :
    let B : (Fin k → ℝ) × (Fin j → ℝ) → ℝ :=
      fun z => φ ((∑ i, z.1 i) + (∑ i, z.2 i)) * K k z.1
    Integrable B ((tupleMeasure ν k).prod (tupleMeasure ν j)) ∧
      ‖splitConvolution ν K φ k j‖ ≤
        (∫ x, H * radialAbs K R k x ∂tupleMeasure ν k) * (ν.real Set.univ)^j := by
  let μ := (tupleMeasure ν k).prod (tupleMeasure ν j)
  let B : (Fin k → ℝ) × (Fin j → ℝ) → ℝ :=
    fun z => φ ((∑ i, z.1 i) + (∑ i, z.2 i)) * K k z.1
  have hB : Measurable B := by
    unfold B
    fun_prop
  have hy : ∀ᵐ y : Fin j → ℝ ∂tupleMeasure ν j, 0 ≤ ∑ i, y i := by
    have hall : ∀ᵐ y : Fin j → ℝ ∂tupleMeasure ν j, ∀ i, 0 ≤ y i :=
      ae_all_iff.mpr (fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually hν)
    filter_upwards [hall] with y hy
    exact sum_nonneg fun i _ => hy i
  have hbound : ∀ᵐ z ∂μ, ‖B z‖ ≤ H * radialAbs K R k z.1 := by
    have hy' : ∀ᵐ z ∂μ, 0 ≤ ∑ i, z.2 i :=
      (Measure.quasiMeasurePreserving_snd (μ := tupleMeasure ν k) (ν := tupleMeasure ν j)).tendsto_ae.eventually hy
    filter_upwards [hy'] with z hz
    by_cases hsmall : (∑ i, z.1 i) ≤ R
    · have heq : radialAbs K R k z.1 = ‖K k z.1‖ :=
        Set.indicator_of_mem (show z.1 ∈ {x | (∑ i, x i) ≤ R} from hsmall) _
      rw [heq]
      change ‖φ ((∑ i, z.1 i) + (∑ i, z.2 i)) * K k z.1‖ ≤ H * ‖K k z.1‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hmax _) (norm_nonneg (K k z.1))
    · have hbig : R < (∑ i, z.1 i) + ∑ i, z.2 i :=
        lt_of_lt_of_le (lt_of_not_ge hsmall) (le_add_of_nonneg_right hz)
      simp [B, hwindow _ hbig, radialAbs, hsmall]
  have hmajor : Integrable (fun z : (Fin k → ℝ) × (Fin j → ℝ) =>
    H * radialAbs K R k z.1) μ :=
    ((hlocal.const_mul H).smul_prod (integrable_const (1 : ℝ))).congr
      (Filter.Eventually.of_forall fun z => by simp [smul_eq_mul])
  have hi : Integrable B μ := hmajor.mono' hB.aestronglyMeasurable hbound
  refine ⟨hi, ?_⟩
  have hnorm := norm_integral_le_of_norm_le hmajor hbound
  have hconv : (∫ z, B z ∂μ) = splitConvolution ν K φ k j := integral_prod B hi
  rw [hconv] at hnorm
  have hconst : (∫ _ : Fin j → ℝ, (1 : ℝ) ∂tupleMeasure ν j) = (ν.real Set.univ)^j := by
    simp [integral_const, measureReal_def, Measure.pi_univ, Finset.prod_const, ENNReal.toReal_pow]
  have hfactor :
      (∫ z, H * radialAbs K R k z.1 ∂μ) =
        (∫ x, H * radialAbs K R k x ∂tupleMeasure ν k) * (ν.real Set.univ)^j := by
    simpa only [hconst, mul_one] using
      (integral_prod_mul (μ := tupleMeasure ν k) (ν := tupleMeasure ν j)
        (fun x => H * radialAbs K R k x) (fun _ => (1 : ℝ)))
  rwa [hfactor] at hnorm

/-- A finite positive-axis truncation yields the necessary product majorant
from the actual sum of local absolute packet masses. -/
theorem finite_window_reverse_convolution_support
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (K : (n : ℕ) → (Fin n → ℝ) → ℝ) (hK : ∀ k, Measurable (K k))
    (φ : ℝ → ℝ) (hφ : Measurable φ) (b R H : ℝ) (hH : 0 ≤ H)
    (hmax : ∀ t, ‖φ t‖ ≤ H) (hwindow : ∀ t > R, φ t = 0)
    (hloc : ∀ k, Integrable (radialAbs K R k) (tupleMeasure ν k))
    (hmas : Summable (fun k => (∫ x, radialAbs K R k x ∂tupleMeasure ν k) /
      (k.factorial : ℝ)))
    (hlevel : ∀ n, ∀ᵐ ω : Fin n → ℝ ∂tupleMeasure ν n,
      b < (∑ i, ω i) →
        GreavesSecondOrder.packetMobius (GreavesSecondOrder.kernelOnPacket K ω) univ = 0)
    (htest : ∀ t ≤ b, φ t = 0) :
    (∑' k, ∑' j, reverseConvolutionTerm ν K φ k j) = 0 := by
  let U (k : ℕ) := H * ((∫ x, radialAbs K R k x ∂tupleMeasure ν k) / (k.factorial : ℝ))
  let V (j : ℕ) := (ν.real Set.univ)^j / (j.factorial : ℝ)
  have hU : Summable U := hmas.mul_left H
  have hV : Summable V := Real.summable_pow_div_factorial _
  have hUn : 0 ≤ U := by
    intro k
    have h : 0 ≤ ∫ x, radialAbs K R k x ∂tupleMeasure ν k :=
      integral_nonneg (fun x => Set.indicator_nonneg (fun x _ => norm_nonneg (K k x)) x)
    exact mul_nonneg hH (div_nonneg h (by positivity))
  have hVn : 0 ≤ V := fun j => div_nonneg (pow_nonneg ENNReal.toReal_nonneg _) (by positivity)
  have hest k j := locally_bounded_reverse_integral ν hν K hK φ hφ R H hH
    hmax hwindow k j (hloc k)
  apply reverse_convolution_series_support ν K φ b
    (fun n S => (hest S.card Sᶜ.card).1) hlevel htest U V hU hV hUn hVn
  intro k j
  have hden : 0 ≤ (k.factorial : ℝ) * (j.factorial : ℝ) := by positivity
  calc
    ‖reverseConvolutionTerm ν K φ k j‖ =
        ‖splitConvolution ν K φ k j‖ / ((k.factorial : ℝ) * (j.factorial : ℝ)) := by
      simp [reverseConvolutionTerm, norm_div, norm_mul, norm_pow]
    _ ≤ _ := div_le_div_of_nonneg_right (hest k j).2 hden
    _ = U k * V j := by
      unfold U V
      rw [integral_const_mul]
      ring

#print axioms locally_bounded_reverse_integral
#print axioms finite_window_reverse_convolution_support

end GreavesSupport
