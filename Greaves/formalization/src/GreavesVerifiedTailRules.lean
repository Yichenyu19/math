import GreavesActualTailRules
import GreavesConvSupportPositive
import GreavesSingleScaleExclusion

open Filter MeasureTheory Set GreavesMarkedBudget GreavesSupport
open scoped Topology ENNReal BigOperators
noncomputable section
namespace GreavesQuadratic

lemma radialKernel_eq_parities (ν : Measure ℝ) (F : Kernel) :
    radialKernel ν F = radialParity ν F 0 + radialParity ν F 1 := by
  ext I hI
  rw [radialKernel, radialParity, radialParity, Measure.add_apply,
    Measure.sum_apply _ hI, Measure.sum_apply _ hI, Measure.sum_apply _ hI, ← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  by_cases hn : n % 2 = 0
  · have h0 : n%2 ≠ 1 := by omega
    simp [hn]
  · have h1 : n%2 = 1 := by omega
    simp [h1]

/-- Actual Möbius support applies to the positive radial measures for all
cutoffs b, windows R and damping parameters. -/
theorem actualDampedSeedSupportRule_verified : actualDampedSeedSupportRule := by
  intro F b hF a R _
  obtain ⟨h₁,h₂⟩ := actual_damped_radial_reverse_convolution_support a hF.measurable hF.nonneg hF.level
  have hsub : Ioc b R ⊆ Ioi b := fun _ h => h.1
  rw [radialKernel_eq_parities] at h₁
  have hcut (μ ν : Measure ℝ) (h : μ.restrict (Ioi b) = ν.restrict (Ioi b)) :
      μ.restrict (Ioc b R) = ν.restrict (Ioc b R) := by
    have H := congrArg (fun m : Measure ℝ => m.restrict (Ioc b R)) h
    simpa only [Measure.restrict_restrict_of_subset hsub] using H
  exact ⟨hcut _ _ h₁,hcut _ _ h₂⟩

/-- Verified actual undamped parity tails, uniformly over every bounded measurable high window. -/
theorem commonTailRule_verified : commonTailRule :=
  commonTailRule_of_actualDampedSeedSupportRule actualDampedSeedSupportRule_verified

/-- Verified actual damped parity spectral tails, with nonnegative densities. -/
theorem exponentialTailRule_verified : exponentialTailRule :=
  exponentialTailRule_of_actualDampedSeedSupportRule actualDampedSeedSupportRule_verified

/-- The quantitative continuum obstruction with both tail hypotheses
removed. Finite-sieve separation and arithmetic realization are separate. -/
theorem verified_relaxed_upper_obstruction
    {K : Kernel} (h0 : K 0 Fin.elim0 = 1) (hm : ∀ n, Measurable (K n))
    (hs : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z)
    (hn : positiveNonneg K) (hl : positiveLevel K 1)
    (h1 : ∀ᵐ x ∂volume.restrict oneWindow, slope*x ≤ GreavesSecondOrder.kernelSingleton K x)
    (hc : cutoffCost 1 K ≤ ENNReal.ofReal (2/poissonConstant)) : False :=
  upper_obstruction_of_support commonTailRule_verified exponentialTailRule_verified
    h0 hm hs hn hl h1 hc

/-- No external tail-rule assumptions in the single-scale exclusion. -/
theorem verified_single_scale_exclusion
    {x₀ d₀ : ℝ} {g : ℝ → ℝ} (hx : 0 < x₀) (hx' : x₀ ≤ 1/2) (hd : 0 < d₀)
    (hm : manyInequality x₀ d₀ g)
    (hCorr : ∀ᵐ b ∂GreavesSecondOrder.openWindowBase x₀, ∃ F : Kernel, CriticalCorrection g b F) : False :=
  single_scale_exclusion commonTailRule_verified exponentialTailRule_verified hx hx' hd hm hCorr

#print axioms verified_single_scale_exclusion
#print axioms verified_relaxed_upper_obstruction
#print axioms actualDampedSeedSupportRule_verified
#print axioms commonTailRule_verified
#print axioms exponentialTailRule_verified
#print axioms upper_obstruction_of_support

end GreavesQuadratic
