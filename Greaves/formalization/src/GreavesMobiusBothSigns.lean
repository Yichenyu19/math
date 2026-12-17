import GreavesMobiusFiniteWindow

open MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace GreavesSupport

def reverseConvolutionMinusTerm (ν : Measure ℝ) (K : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (φ : ℝ → ℝ) (k j : ℕ) : ℝ :=
  ((-1 : ℝ) ^ k * splitConvolution ν K φ k j) /
    ((k.factorial : ℝ) * (j.factorial : ℝ))

theorem reverseConvolutionMinusTerm_eq
    (ν : Measure ℝ) (K : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (φ : ℝ → ℝ) (k j : ℕ) :
    reverseConvolutionMinusTerm ν K φ k j =
      (-1 : ℝ) ^ (k+j) * reverseConvolutionTerm ν K φ k j := by
  unfold reverseConvolutionMinusTerm reverseConvolutionTerm
  have h : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; simp
  rw [pow_add]
  rw [← mul_div_assoc]
  calc
    _ = (((-1 : ℝ) ^ k * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j)) * splitConvolution ν K φ k j) /
        ((k.factorial : ℝ) * (j.factorial : ℝ)) := by rw [h, mul_one]
    _ = _ := by ring

/-- The odd-signed damped measure convolved with the positive exponential
has the same tested support, because the additional sign is fixed at
every total degree. -/
theorem finite_window_reverse_convolution_minus_support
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
    (∑' k, ∑' j, reverseConvolutionMinusTerm ν K φ k j) = 0 := by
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
  have hmajor (k j : ℕ) : ‖reverseConvolutionMinusTerm ν K φ k j‖ ≤ U k * V j := by
    calc
      ‖reverseConvolutionMinusTerm ν K φ k j‖ =
          ‖splitConvolution ν K φ k j‖ / ((k.factorial : ℝ) * (j.factorial : ℝ)) := by
        simp [reverseConvolutionMinusTerm, norm_div, norm_mul, norm_pow]
      _ ≤ _ := div_le_div_of_nonneg_right (hest k j).2 (by positivity)
      _ = U k * V j := by unfold U V; rw [integral_const_mul]; ring
  have hs : Summable (fun p : ℕ × ℕ => reverseConvolutionMinusTerm ν K φ p.1 p.2) :=
    (hU.mul_of_nonneg hV hUn hVn).of_norm_bounded fun p => hmajor p.1 p.2
  rw [← hs.tsum_prod, tsum_prod_eq_tsum_group_degree _ hs]
  have hz (n : ℕ) : (∑ k ∈ range (n+1), reverseConvolutionMinusTerm ν K φ k (n-k)) = 0 := by
    have hplus : (∑ k ∈ range (n+1), reverseConvolutionTerm ν K φ k (n-k)) = 0 :=
      grouped_reverse_convolution_order_support ν K φ n b
        (fun S => (hest S.card Sᶜ.card).1) (hlevel n) htest
    calc
      _ = (-1 : ℝ)^n * (∑ k ∈ range (n+1), reverseConvolutionTerm ν K φ k (n-k)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro k hk
        have := mem_range.mp hk
        rw [reverseConvolutionMinusTerm_eq, show k+(n-k)=n by omega]
      _ = 0 := by rw [hplus, mul_zero]
  simp_rw [hz, tsum_zero]

#print axioms reverseConvolutionMinusTerm_eq
#print axioms finite_window_reverse_convolution_minus_support

end GreavesSupport
