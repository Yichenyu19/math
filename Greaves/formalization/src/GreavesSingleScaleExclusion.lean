import GreavesScaledCost

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

/-- The b-wise data after the downstream balance argument. This is the
unscaled correction with cost measured on (0,1/2]. No lower bound
relative to x, product convergence, or regularity in b is assumed. -/
structure CriticalCorrection (g : ℝ → ℝ) (b : ℝ) (F : Kernel) : Prop where
  measurable : ∀ n, Measurable (F n)
  symmetric : ∀ n (e : Equiv.Perm (Fin n)) z, F n (z ∘ e) = F n z
  nonneg : positiveNonneg F
  level : positiveLevel F b
  empty : F 0 Fin.elim0 = g b
  first : ∀ᵐ y ∂openWindowBase b, g y ≤ kernelSingleton F y
  cost : cutoffCost (1/2) F ≤ ENNReal.ofReal (g b/(poissonConstant*b))

theorem scaled_first {b : ℝ} {g : ℝ → ℝ} {F : Kernel} (hb : 0 < b)
    (hg : 0 < g b) (hF : CriticalCorrection g b F)
    (hnear : ∀ᵐ y ∂openWindowBase b, slope * (g b/b) ≤ g y/y) :
    ∀ᵐ x ∂volume.restrict oneWindow, slope*x ≤ kernelSingleton (scaledKernel F b (g b)) x := by
  have h := (scale_openAxis_qmp hb).ae (hnear.and hF.first)
  filter_upwards [h,ae_restrict_mem (μ := volume)
    (show MeasurableSet oneWindow from measurableSet_Ioo)] with x hx hw
  have hpos := mul_pos hb hw.1
  have hlow : slope * (g b/b) * (b*x) ≤ kernelSingleton F (b*x) :=
    ((le_div_iff₀ hpos).mp hx.1).trans hx.2
  change slope*x ≤ kernelSingleton F (b*x) / g b
  apply (le_div_iff₀ hg).mpr
  convert hlow using 1
  field_simp

theorem scaled_empty {b : ℝ} {g : ℝ → ℝ} {F : Kernel}
    (hg : 0 < g b) (hF : CriticalCorrection g b F) :
    scaledKernel F b (g b) 0 Fin.elim0 = 1 := by
  have hu : dilate b (Fin.elim0 : Fin 0 → ℝ) = Fin.elim0 := Subsingleton.elim _ _
  unfold scaledKernel
  rw [hu,hF.empty,div_self hg.ne']

/-- Bypass the second diagonal extraction in R36: choose one good scale
by a true infimum and use the strict quantitative upper obstruction. -/
theorem single_scale_exclusion (ht : commonTailRule) (he : exponentialTailRule)
    {x₀ d₀ : ℝ} {g : ℝ → ℝ} (hx : 0 < x₀) (hx' : x₀ ≤ 1/2) (hd : 0 < d₀)
    (hm : manyInequality x₀ d₀ g)
    (hCorr : ∀ᵐ b ∂openWindowBase x₀, ∃ F : Kernel, CriticalCorrection g b F) : False := by
  obtain ⟨b,hb,⟨F,hF⟩,hg,hnear⟩ := select_single_good_scale hx hd hm hCorr
  have hc := scaled_cost_upper hb.1 (hb.2.le.trans hx') hg hF.measurable hF.level hF.cost ht hF.nonneg
  exact upper_obstruction_of_support ht he (scaled_empty hg hF) (scaled_measurable hF.measurable _ _)
    (scaled_symm hF.symmetric _ _) (scaled_nonneg hb.1 hg hF.nonneg) (scaled_level hb.1 _ hF.level)
    (scaled_first hb.1 hg hF hnear) hc

#print axioms scaled_first
#print axioms scaled_empty
#print axioms single_scale_exclusion
end GreavesQuadratic
