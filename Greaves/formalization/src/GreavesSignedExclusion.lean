import GreavesMajorantCost

open Filter MeasureTheory GreavesSecondOrder GreavesMarkedBudget Set
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

/-- The signed comparison needs only one strictly positive correction at a good scale. -/
theorem signed_balance_of_corrections {D : Kernel} {g M : ℝ → ℝ}
    (hmD : ∀ n, Measurable (D n)) (hlD : positiveLevel D 1)
    (hiD : ignoresLargeAE D (1/2)) (hMany : smallMultiNonpositive D)
    (hfD : cutoffCost (1/2) D < ∞) (hfN : cutoffCost (1/2) (negKernel D) < ∞)
    (hgm : AEMeasurable g (openWindowBase (1/2)))
    (hgp : ¬ (∀ᵐ b ∂openWindowBase (1/2), g b ≤ 0))
    (hMn : ∀ᵐ x ∂openWindowBase (1/2), 0 ≤ M x)
    (hCorr : ∀ᵐ b ∂openWindowBase (1/2), ∃ F : Kernel, PreBalanceCorrection D g M b F)
    (hd : ∀ᵐ x ∂openWindowBase (1/2), kernelSingleton D x ≤ g x)
    (hInt : Integrable (fun x => M x/(1-x)) (openWindowBase (1/2)))
    (hUpper : (∫ x, M x/(1-x) ∂openWindowBase (1/2)) ≤
      (cutoffCost (1/2) D).toReal - (cutoffCost (1/2) (negKernel D)).toReal) :
    ∀ᵐ x ∂openWindowBase (1/2), g x = max (kernelSingleton D x) 0 ∧
      M x = g x/(poissonConstant*x) := by
  have hmem : ∀ᵐ b ∂openWindowBase (1/2), b ∈ Ioo (0:ℝ) (1/2) :=
    ae_restrict_mem measurableSet_Ioo
  have hchosen : ∃ b : ℝ, 0 < g b ∧ b < 1/2 ∧ ∃ F : Kernel, PreBalanceCorrection D g M b F := by
    by_contra hnone
    apply hgp
    filter_upwards [hCorr,hmem] with b hb hmb
    exact le_of_not_gt fun hp => hnone ⟨b,hp,hmb.2,hb⟩
  obtain ⟨b,hp,hb,F,hF⟩ := hchosen
  have hlevel := hF.level.mono hb.le
  have hmH := majorant_measurable hmD hF.measurable (g b)
  have hnH := majorant_nonneg D hp hF.nonneg
  have hnG := majorant_dominates hp hF.empty hF.nonneg hlevel hiD hMany
  have hlH := majorant_level D (g b) hlevel
  have hiH := majorant_ignores D (g b) hlevel
  have hfH := majorant_finite hmD hF.measurable hp hF.nonneg hfD
    (hF.cost.trans_lt ENNReal.ofReal_lt_top)
  exact (balance_from_positive_thin_band hmH hmD hnH hnG hlH (subtract_level hlH hlD)
    hiH (subtract_ignores hiH hiD) hfH (subtract_finite hmH hfH hfN) hiD hMany hgm hMn
    (preBalance_g_over_scale_le hMn hCorr) hd hInt hUpper).1

/-- Choosing a positive scale only after the equality case is available
avoids assuming the positive and negative weak limits are disjoint. -/
theorem exclude_signed_corrections {D : Kernel} {g M : ℝ → ℝ}
    (hmD : ∀ n, Measurable (D n)) (hlD : positiveLevel D 1)
    (hiD : ignoresLargeAE D (1/2)) (hMany : smallMultiNonpositive D)
    (hfD : cutoffCost (1/2) D < ∞) (hfN : cutoffCost (1/2) (negKernel D) < ∞)
    (hgm : AEMeasurable g (openWindowBase (1/2)))
    (hgp : ¬ (∀ᵐ b ∂openWindowBase (1/2), g b ≤ 0))
    (hMn : ∀ᵐ x ∂openWindowBase (1/2), 0 ≤ M x)
    (hCorr : ∀ᵐ b ∂openWindowBase (1/2), ∃ F : Kernel, PreBalanceCorrection D g M b F)
    (hd : ∀ᵐ x ∂openWindowBase (1/2), kernelSingleton D x ≤ g x)
    (hma : ∀ᵐ x ∂openWindowBase (1/2), manyInequality x (kernelSingleton D x) g)
    (hInt : Integrable (fun x => M x/(1-x)) (openWindowBase (1/2)))
    (hUpper : (∫ x, M x/(1-x) ∂openWindowBase (1/2)) ≤
      (cutoffCost (1/2) D).toReal - (cutoffCost (1/2) (negKernel D)).toReal) : False := by
  have hBal := signed_balance_of_corrections hmD hlD hiD hMany hfD hfN hgm hgp hMn hCorr hd hInt hUpper
  have hmem : ∀ᵐ b ∂openWindowBase (1/2), b ∈ Ioo (0:ℝ) (1/2) :=
    ae_restrict_mem measurableSet_Ioo
  apply hgp
  filter_upwards [hBal,hma,hmem] with b hb hmb hu
  rw [hb.1]
  apply max_le _ le_rfl
  exact le_of_not_gt fun hp =>
    exclusion_of_preBalanceCorrection_and_balance hu.1 hu.2.le hp hmb hCorr hBal

#print axioms signed_balance_of_corrections
#print axioms exclude_signed_corrections
end GreavesQuadratic
