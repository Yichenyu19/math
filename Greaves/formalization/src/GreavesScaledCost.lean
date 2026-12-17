import GreavesDilation

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget GreavesSupport
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

theorem scaled_weight {n : ℕ} {b : ℝ} (hb : 0 < b) (z : Fin n → ℝ) :
    ENNReal.ofReal b ^ n * (∏ i, ENNReal.ofReal (dilate b z i)⁻¹) =
      ∏ i, ENNReal.ofReal (z i)⁻¹ := by
  have he : ENNReal.ofReal b ^ n = ∏ _i : Fin n, ENNReal.ofReal b := by simp
  rw [he,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [← ENNReal.ofReal_mul hb.le]
  unfold dilate
  rw [mul_inv_rev,mul_left_comm,mul_inv_cancel₀ hb.ne',mul_one]

theorem scaled_integral {K : Kernel} {b g : ℝ} (hb : 0 < b) (hg : 0 < g)
    (hm : ∀ n, Measurable (K n)) (n : ℕ) :
    ENNReal.ofReal g * (∫⁻ z, (ennKernel (scaledKernel K b g) n z * ∏ i, ENNReal.ofReal (z i)⁻¹)
      ∂tupleMeasure (cutoffAxis 1) n) =
    ∫⁻ z, (ennKernel K n z * ∏ i, ENNReal.ofReal (z i)⁻¹) ∂tupleMeasure (cutoffAxis b) n := by
  have hpre : (fun x => b*x) ⁻¹' Ioc 0 b = Ioc 0 1 := by
    ext x
    change 0 < b*x ∧ b*x ≤ b ↔ 0 < x ∧ x ≤ 1
    rw [mul_pos_iff_of_pos_left hb,mul_le_iff_le_one_right hb]
  have hmeas : Measurable (fun z : Fin n → ℝ => ennKernel K n z * ∏ i, ENNReal.ofReal (z i)⁻¹) :=
    (hm n).ennreal_ofReal.mul (by fun_prop)
  unfold cutoffAxis
  rw [scale_pi hb measurableSet_Ioc hpre n,lintegral_smul_measure,smul_eq_mul,
    lintegral_map hmeas (dilate_measurable _ _),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top (by simp))]
  apply lintegral_congr
  intro z
  rw [mul_left_comm (ENNReal.ofReal b ^ n),scaled_weight hb z,← mul_assoc]
  congr 1
  unfold ennKernel scaledKernel
  rw [← ENNReal.ofReal_mul hg.le, mul_div_cancel₀ _ hg.ne']

theorem scaled_cost {K : Kernel} {b g : ℝ} (hb : 0 < b) (hg : 0 < g)
    (hm : ∀ n, Measurable (K n)) :
    ENNReal.ofReal g * cutoffCost 1 (scaledKernel K b g) = cutoffCost b K := by
  rw [cutoffCost_as_packet_integrals,cutoffCost_as_packet_integrals,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [mul_left_comm]
  exact congrArg (fun x => (n.factorial : ℝ≥0∞)⁻¹ * x) (scaled_integral hb hg hm n)

theorem cutoffCost_mono {b L : ℝ} (hb : b ≤ L) (K : Kernel) :
    cutoffCost b K ≤ cutoffCost L K := by
  rw [cutoffCost_as_packet_integrals,cutoffCost_as_packet_integrals]
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_right
  have hle := Measure.restrict_mono
    (μ := Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
    (ν := Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
    (show Set.univ.pi (fun _ : Fin n => Ioc 0 b) ⊆
      Set.univ.pi (fun _ : Fin n => Ioc 0 L) from Set.pi_mono (fun _ _ => Ioc_subset_Ioc_right hb)) le_rfl
  rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi] at hle
  exact lintegral_mono' hle le_rfl

theorem cost_ratio {K : Kernel} {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2)
    (hm : ∀ n, Measurable (K n)) (hl : positiveLevel K b)
    (hf : cutoffCost (1/2) K < ∞) (ht : commonTailRule) (hn : positiveNonneg K) :
    cutoffCost b K = ENNReal.ofReal (2*b) * cutoffCost (1/2) K := by
  have hf' := (cutoffCost_mono hb' K).trans_lt hf
  obtain ⟨c,hc,hd⟩ := ht K b hb (by linarith)
    ⟨hm,hn,hl,locally_finite_of_cutoffCost hb hm hl hf'⟩
  have h₁ := common_density_normalization hb le_rfl hm hl hf' hc hd
  have h₂ := common_density_normalization hb hb' hm hl hf hc hd
  have hp : 0 < poissonConstant/b := div_pos poissonConstant_pos hb
  apply (ENNReal.mul_right_inj (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).mp
  rw [← h₁,h₂,← mul_assoc,← ENNReal.ofReal_mul hp.le]
  rw [show poissonConstant/b*(2*b) = poissonConstant/(1/2) by field_simp]

theorem scaled_cost_upper {K : Kernel} {b g : ℝ} (hb : 0 < b) (hb' : b ≤ 1/2) (hg : 0 < g)
    (hm : ∀ n, Measurable (K n)) (hl : positiveLevel K b)
    (hc : cutoffCost (1/2) K ≤ ENNReal.ofReal (g/(poissonConstant*b)))
    (ht : commonTailRule) (hn : positiveNonneg K) :
    cutoffCost 1 (scaledKernel K b g) ≤ ENNReal.ofReal (2/poissonConstant) := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hg) ENNReal.ofReal_ne_top).mp
  rw [scaled_cost hb hg hm,cost_ratio hb hb' hm hl (hc.trans_lt ENNReal.ofReal_lt_top) ht hn]
  apply (mul_le_mul_right hc _).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*b),← ENNReal.ofReal_mul hg.le]
  have hk := poissonConstant_pos
  congr 1
  field_simp

#print axioms scaled_weight
#print axioms scaled_integral
#print axioms scaled_cost
#print axioms cutoffCost_mono
#print axioms cost_ratio
#print axioms scaled_cost_upper
end GreavesQuadratic
