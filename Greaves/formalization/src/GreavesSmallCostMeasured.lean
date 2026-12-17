import GreavesSmallSigned

open MeasureTheory Set Filter GreavesSecondOrder GreavesQuadratic
open scoped ENNReal BigOperators
namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 900000

local instance (c : ℝ) : SigmaFinite (cutoffAxis c) := by unfold cutoffAxis; infer_instance

theorem measurable_cutoffCost_joint {γ : Type*} [MeasurableSpace γ]
    (c : ℝ) {D : γ → Kernel}
    (hm : ∀ n, Measurable (fun p : γ × (Fin n → ℝ) => D p.1 n p.2)) :
    Measurable (fun u => cutoffCost c (D u)) := by
  unfold cutoffCost cutoffLaplace weightedSpectrum weightedOrder
  refine Measurable.tsum (fun n => ?_)
  have h : Measurable (fun p : γ × (Fin n → ℝ) =>
      ENNReal.ofReal (D p.1 n p.2) * tupleDensity n (laplaceWeight 0) p.2) :=
    (hm n).ennreal_ofReal.mul ((measurable_tupleDensity (measurable_laplaceWeight 0) n).comp measurable_snd)
  exact h.lintegral_prod_right'.const_mul _

theorem measurable_signedCutoff_extendSmallSym_joint {γ : Type*} [MeasurableSpace γ]
    (c : ℝ) {D : γ → Kernel}
    (hm : ∀ n, Measurable (fun p : γ × (Fin n → ℝ) => D p.1 n p.2)) :
    Measurable (fun u =>
      (cutoffCost c (extendSmallSym c (D u))).toReal -
        (cutoffCost c (negKernel (extendSmallSym c (D u)))).toReal) :=
  (measurable_cutoffCost_joint c (measurable_extendSmallSym_joint c hm)).ennreal_toReal.sub
    (measurable_cutoffCost_joint c (D := fun u => negKernel (extendSmallSym c (D u)))
      (fun n => (measurable_extendSmallSym_joint c hm n).neg)).ennreal_toReal

def smallAbsOrder (c : ℝ) (D : Kernel) (n : ℕ) : ℝ≥0∞ :=
  (n.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ z, ENNReal.ofReal |smallRealDensity D n z|
      ∂GreavesSupport.tupleMeasure (openWindowBase c) n

theorem smallRealDensity_integrable_of_finiteAbsCost {c : ℝ} {D : Kernel}
    (hm : ∀ n, Measurable (D n)) (hA : (∑' n, smallAbsOrder c D n) < ∞) (n : ℕ) :
    Integrable (smallRealDensity D n) (GreavesSupport.tupleMeasure (openWindowBase c) n) := by
  have ht : smallAbsOrder c D n < ∞ := ENNReal.lt_top_of_tsum_ne_top hA.ne n
  unfold smallAbsOrder at ht
  have hf : (n.factorial : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  have hnt := ht.ne
  have hn : (∫⁻ z, ENNReal.ofReal |smallRealDensity D n z|
      ∂GreavesSupport.tupleMeasure (openWindowBase c) n) < ∞ := by
    exact ENNReal.lt_top_of_mul_ne_top_right hnt hf
  constructor
  · have hD := hm n
    unfold smallRealDensity
    fun_prop
  · rw [hasFiniteIntegral_iff_norm]
    simpa only [Real.norm_eq_abs] using hn

theorem real_abs_series_summable_of_finiteAbsCost {c : ℝ} {D : Kernel}
    (hm : ∀ n, Measurable (D n)) (hA : (∑' n, smallAbsOrder c D n) < ∞) :
    Summable (fun n : ℕ => (n.factorial : ℝ)⁻¹ *
      ∫ z, |smallRealDensity D n z| ∂GreavesSupport.tupleMeasure (openWindowBase c) n) := by
  have h := ENNReal.summable_toReal hA.ne
  convert h using 1
  funext n
  have hI : Integrable (fun z => |smallRealDensity D n z|)
      (GreavesSupport.tupleMeasure (openWindowBase c) n) := by
    simpa only [Real.norm_eq_abs] using (smallRealDensity_integrable_of_finiteAbsCost hm hA n).norm
  rw [smallAbsOrder,ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ (fun z => abs_nonneg _)),
    ENNReal.toReal_ofReal (integral_nonneg (fun z => abs_nonneg _))]

theorem signedCost_extendSmallSym_series_of_finiteAbsCost {c : ℝ} {D : Kernel}
    (hm : ∀ n, Measurable (D n))
    (hs : ∀ n (e : Equiv.Perm (Fin n)), ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase c) n,
      D n (z ∘ e) = D n z)
    (hA : (∑' n, smallAbsOrder c D n) < ∞) :
    (cutoffCost c (extendSmallSym c D)).toReal -
      (cutoffCost c (negKernel (extendSmallSym c D))).toReal =
      ∑' n : ℕ, (n.factorial : ℝ)⁻¹ *
        ∫ z, smallRealDensity D n z ∂GreavesSupport.tupleMeasure (openWindowBase c) n :=
  signedCost_extendSmallSym_series hs (smallRealDensity_integrable_of_finiteAbsCost hm hA)
    (real_abs_series_summable_of_finiteAbsCost hm hA)

#print axioms measurable_cutoffCost_joint
#print axioms measurable_signedCutoff_extendSmallSym_joint
#print axioms smallRealDensity_integrable_of_finiteAbsCost
#print axioms real_abs_series_summable_of_finiteAbsCost
#print axioms signedCost_extendSmallSym_series_of_finiteAbsCost

end
end GreavesMarkedBudget
