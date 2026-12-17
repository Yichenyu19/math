import GreavesRadialKernel
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 700000
local instance (b : ℝ) : SigmaFinite (cutoffAxis b) := by unfold cutoffAxis; infer_instance
local instance : SigmaFinite positiveAxis := by unfold positiveAxis; infer_instance

/-- Common tail density on every bounded measurable band above level b. -/
def commonTailDensity (K : GreavesQuadratic.Kernel) (b c : ℝ) :=
  ∀ I L, MeasurableSet I → I ⊆ Ioi b → I ⊆ Iic L →
    evenBandMass I (GreavesQuadratic.ennKernel K) undampedWeight =
      ENNReal.ofReal c * (volume : Measure ℝ) I ∧
    oddBandMass I (GreavesQuadratic.ennKernel K) undampedWeight =
      ENNReal.ofReal c * (volume : Measure ℝ) I

lemma measure_above_eq_density_from_bounded {μ : Measure ℝ} {b : ℝ} {d : ℝ≥0∞}
    (h : ∀ I L, MeasurableSet I → I ⊆ Ioi b → I ⊆ Iic L → μ I = d * (volume : Measure ℝ) I) :
    μ.restrict (Ioi b) = d • (volume : Measure ℝ).restrict (Ioi b) := by
  ext I hI
  rw [Measure.restrict_apply hI, Measure.smul_apply, Measure.restrict_apply hI]
  let S (n : ℕ) := (I ∩ Ioi b) ∩ Iic (n:ℝ)
  have hUnion : (⋃ n, S n) = I ∩ Ioi b := by
    ext t
    simp only [mem_iUnion, S, mem_inter_iff, mem_Iic]
    exact ⟨fun ⟨n,hn,_⟩ => hn, fun ht => by
      obtain ⟨n,hn⟩ := exists_nat_ge t; exact ⟨n,ht,hn⟩⟩
  have hMono : Monotone S := fun m n hmn =>
    inter_subset_inter_right _ (Iic_subset_Iic.mpr (Nat.cast_le.mpr hmn))
  have hS n : μ (S n) = d * (volume : Measure ℝ) (S n) :=
    h _ _ ((hI.inter measurableSet_Ioi).inter measurableSet_Iic)
      (inter_subset_left.trans inter_subset_right) inter_subset_right
  rw [← hUnion,hMono.measure_iUnion,hMono.measure_iUnion,smul_eq_mul,ENNReal.mul_iSup]
  simp_rw [hS]

lemma originalRadial_restrict_tail {K : GreavesQuadratic.Kernel} {b c : ℝ}
    (hc : 0 ≤ c) (h : commonTailDensity K b c) :
    (originalRadial K).restrict (Ioi b) =
      ENNReal.ofReal (2*c) • (volume : Measure ℝ).restrict (Ioi b) := by
  apply measure_above_eq_density_from_bounded
  intro I L hi h1 h2
  obtain ⟨he,ho⟩ := h I L hi h1 h2
  rw [originalRadial_apply K hi,allBandMass_eq_even_add_odd,he,ho,← add_mul,
    ← ENNReal.ofReal_add hc hc]
  ring_nf

lemma cutoffRadial_nonneg (b : ℝ) (K : GreavesQuadratic.Kernel) :
    ∀ᵐ t ∂cutoffRadial b K, 0 ≤ t := by
  apply radialWeighted_nonneg
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := b))]
    with t ht
  exact ht.1.le

lemma originalRadial_nonneg (K : GreavesQuadratic.Kernel) :
    ∀ᵐ t ∂originalRadial K, 0 ≤ t := by
  apply radialWeighted_nonneg
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))]
    with t ht
  exact ht.le

lemma tendsto_radialLaplace_zero_of_finite {μ : Measure ℝ}
    (hN : ∀ᵐ t ∂μ, 0 ≤ t) (hFinite : μ univ < ∞) :
    Tendsto (radialLaplace μ) (𝓝[>] (0 : ℝ)) (𝓝 (μ univ)) := by
  unfold radialLaplace
  have h := tendsto_lintegral_filter_of_dominated_convergence (μ := μ)
    (F := fun s t : ℝ => ENNReal.ofReal (Real.exp (-s*t)))
    (f := fun _ => 1) (l := 𝓝[>] (0:ℝ)) (fun _ => 1)
    (Eventually.of_forall (fun s => (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-s*t))))))
    (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [hN] with t ht
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 < s from hs).le) ht)))
    (by simpa using hFinite.ne)
    (ae_of_all _ (fun t => by
      have hc : Continuous (fun s : ℝ => ENNReal.ofReal (Real.exp (-s*t))) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      have hh := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using hh))
  simpa using h

theorem cutoffLaplace_tendsto_cost {K : GreavesQuadratic.Kernel} (b : ℝ)
    (hm : ∀ n, Measurable (K n)) (hCost : cutoffCost b K < ∞) :
    Tendsto (cutoffLaplace b · K) (𝓝[>] (0:ℝ)) (𝓝 (cutoffCost b K)) := by
  have hEq : radialLaplace (cutoffRadial b K) = (cutoffLaplace b · K) :=
    funext (fun s => radialWeighted_laplace (cutoffAxis b) s K hm)
  rw [← hEq, ← cutoffRadial_mass]
  exact tendsto_radialLaplace_zero_of_finite (cutoffRadial_nonneg b K)
    (by rw [cutoffRadial_mass]; exact hCost)

lemma tendsto_prefix_scaled_laplace_zero {μ : Measure ℝ} {b : ℝ}
    (hN : ∀ᵐ t ∂μ, 0 ≤ t) (hFinite : μ (Icc 0 b) < ∞) :
    Tendsto (fun s : ℝ => ENNReal.ofReal s * radialLaplace (μ.restrict (Iic b)) s)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have heq : μ (Iic b) = μ (Icc 0 b) := by
    apply measure_congr
    filter_upwards [hN] with t ht
    exact propext ⟨fun hb => ⟨ht,hb⟩,fun h => h.2⟩
  have hFin : (μ.restrict (Iic b)) univ < ∞ := by rw [Measure.restrict_apply_univ,heq]; exact hFinite
  have hl := tendsto_radialLaplace_zero_of_finite (ae_restrict_of_ae hN : ∀ᵐ t ∂μ.restrict (Iic b), 0 ≤ t) hFin
  have hS : Tendsto (fun s : ℝ => ENNReal.ofReal s) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using ENNReal.Tendsto.mul hS (Or.inr hFin.ne) hl (Or.inr (by simp))

lemma scaled_laplace_exponential_density {b c s : ℝ} (hc : 0 ≤ c) (hs : 0 < s) :
    ENNReal.ofReal s *
      radialLaplace (ENNReal.ofReal (2*c) • (volume : Measure ℝ).restrict (Ioi b)) s =
      ENNReal.ofReal (2*c*Real.exp (-s*b)) := by
  unfold radialLaplace
  rw [lintegral_smul_measure,smul_eq_mul,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) b)
      (ae_of_all _ (fun _ => Real.exp_nonneg _)),
    integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]
  simp only [neg_div_neg_eq]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*c),← ENNReal.ofReal_mul hs.le]
  congr 1
  field_simp

theorem allLaplace_scaled_tendsto_common_tail {K : GreavesQuadratic.Kernel} {b c : ℝ}
    (hm : ∀ n, Measurable (K n)) (hc : 0 ≤ c) (h : commonTailDensity K b c)
    (hFinite : allBandMass (Icc 0 b) (GreavesQuadratic.ennKernel K) undampedWeight < ∞) :
    Tendsto (fun s : ℝ => ENNReal.ofReal s * allLaplace s K)
      (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal (2*c))) := by
  let μ := originalRadial K
  have hEq (s : ℝ) : radialLaplace μ s = allLaplace s K :=
    radialWeighted_laplace positiveAxis s K hm
  have hCut : μ.restrict (Ioi b) = ENNReal.ofReal (2*c) • (volume : Measure ℝ).restrict (Ioi b) :=
    originalRadial_restrict_tail hc h
  have hPrefix := tendsto_prefix_scaled_laplace_zero (b := b) (originalRadial_nonneg K)
    (by rw [originalRadial_apply K measurableSet_Icc]; exact hFinite)
  have hTail : Tendsto (fun s : ℝ => ENNReal.ofReal (2*c*Real.exp (-s*b)))
      (𝓝[>] (0:ℝ)) (𝓝 (ENNReal.ofReal (2*c))) := by
    have hM : Continuous (fun s : ℝ => ENNReal.ofReal (2*c*Real.exp (-s*b))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (hM.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hsum := hPrefix.add hTail
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hSplit : μ.restrict (Iic b) + μ.restrict (Ioi b) = μ := by
    simpa only [compl_Iic] using (Measure.restrict_add_restrict_compl (μ := μ) measurableSet_Iic)
  rw [← scaled_laplace_exponential_density hc (show 0 < s from hs),← hCut,← mul_add]
  have hh : radialLaplace (μ.restrict (Iic b)) s + radialLaplace (μ.restrict (Ioi b)) s =
      radialLaplace μ s := by
    unfold radialLaplace
    rw [← lintegral_add_measure,hSplit]
  rw [hh,hEq]

#print axioms measure_above_eq_density_from_bounded
#print axioms originalRadial_restrict_tail
#print axioms tendsto_radialLaplace_zero_of_finite
#print axioms cutoffLaplace_tendsto_cost
#print axioms tendsto_prefix_scaled_laplace_zero
#print axioms scaled_laplace_exponential_density
#print axioms allLaplace_scaled_tendsto_common_tail

end
end GreavesMarkedBudget
