import GreavesThinBandCostBalance
import GreavesVerifiedTailRules

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped Topology ENNReal BigOperators
noncomputable section
namespace GreavesQuadratic

structure PreBalanceCorrection (D : Kernel) (g M : ℝ → ℝ) (b : ℝ) (F : Kernel) : Prop where
  measurable : ∀ n, Measurable (F n)
  symmetric : ∀ n (e : Equiv.Perm (Fin n)) z, F n (z ∘ e) = F n z
  nonneg : positiveNonneg F
  level : positiveLevel F b
  empty : F 0 Fin.elim0 = g b
  first : ∀ᵐ y ∂openWindowBase b, kernelSingleton D y ≤ kernelSingleton F y
  cost : cutoffCost (1/2) F ≤ ENNReal.ofReal (M b)

lemma positiveNonneg_empty {F : Kernel} (hF : positiveNonneg F) :
    0 ≤ F 0 Fin.elim0 := by
  have hmass : positiveBox 0 univ ≠ 0 := by
    unfold positiveBox
    simp
  obtain ⟨z,_,hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    hmass (ae_restrict_of_ae (hF 0))
  rw [show z = Fin.elim0 from Subsingleton.elim _ _] at hz
  exact hz

lemma positiveNonneg_singleton {F : Kernel} (hF : positiveNonneg F) :
    ∀ᵐ x ∂positiveAxis, 0 ≤ kernelSingleton F x := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hem : MeasurePreserving e.symm positiveAxis (positiveBox 1) :=
    (measurePreserving_piUnique (fun _ : Fin 1 => positiveAxis)).symm
  filter_upwards [hem.quasiMeasurePreserving.ae (hF 1)] with x hx
  have he : e.symm x = fun _ => x := by funext i; fin_cases i; rfl
  simpa [he, kernelSingleton] using hx

theorem preBalance_empty_nonnegative_over_scale {D : Kernel} {g M : ℝ → ℝ}
    (hCorr : ∀ᵐ b ∂openWindowBase (1/2), ∃ F : Kernel, PreBalanceCorrection D g M b F) :
    ∀ᵐ b ∂openWindowBase (1/2), 0 ≤ g b := by
  filter_upwards [hCorr] with b hb
  obtain ⟨F,hF⟩ := hb
  rw [← hF.empty]
  exact positiveNonneg_empty hF.nonneg

/-- The real M must be nonnegative: without this, the ofReal cutoff-cost
inequality alone only controls max M 0. -/
theorem preBalance_g_over_scale_le {D : Kernel} {g M : ℝ → ℝ}
    (hMn : ∀ᵐ b ∂openWindowBase (1/2), 0 ≤ M b)
    (hCorr : ∀ᵐ b ∂openWindowBase (1/2), ∃ F : Kernel, PreBalanceCorrection D g M b F) :
    ∀ᵐ b ∂openWindowBase (1/2), 0 ≤ g b/b ∧ g b/b ≤ poissonConstant * M b := by
  have hbase : ∀ᵐ b ∂openWindowBase (1/2), b ∈ Ioo (0:ℝ) (1/2) :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hbase,hMn,hCorr] with b hb hMb hCorr
  obtain ⟨F,hF⟩ := hCorr
  have h0 := positiveNonneg_empty hF.nonneg
  have hfin := hF.cost.trans_lt ENNReal.ofReal_lt_top
  have hL := singleton_half_cost_lower hb.1 hb.2 hF.measurable hF.nonneg hF.level h0 hfin
  have hCost := ENNReal.toReal_mono ENNReal.ofReal_ne_top hF.cost
  rw [ENNReal.toReal_ofReal hMb] at hCost
  rw [← hF.empty]
  exact ⟨div_nonneg h0 hb.1.le, hL.trans (mul_le_mul_of_nonneg_left hCost poissonConstant_pos.le)⟩

theorem criticalCorrection_ae_of_balance {D : Kernel} {g M : ℝ → ℝ} {x₀ : ℝ}
    (hx' : x₀ ≤ 1/2)
    (hCorr : ∀ᵐ b ∂openWindowBase (1/2), ∃ F : Kernel, PreBalanceCorrection D g M b F)
    (hBal : ∀ᵐ x ∂openWindowBase (1/2),
      g x = max (kernelSingleton D x) 0 ∧ M x = g x/(poissonConstant*x)) :
    ∀ᵐ b ∂openWindowBase x₀, ∃ F : Kernel, CriticalCorrection g b F := by
  have hRestr : openWindowBase x₀ ≤ openWindowBase (1/2) :=
    Measure.restrict_mono (Ioo_subset_Ioo_right hx') le_rfl
  have hMem : ∀ᵐ b ∂openWindowBase x₀, b ∈ Ioo (0:ℝ) x₀ :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [ae_mono hRestr hCorr,ae_mono hRestr hBal,hMem] with b hb hBalb hMb
  obtain ⟨F,hF⟩ := hb
  have hBs : openWindowBase b ≤ openWindowBase (1/2) :=
    Measure.restrict_mono (Ioo_subset_Ioo_right (hMb.2.le.trans hx')) le_rfl
  have hBp : openWindowBase b ≤ positiveAxis :=
    Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
  refine ⟨F,⟨hF.measurable,hF.symmetric,hF.nonneg,hF.level,hF.empty,?_,?_⟩⟩
  · filter_upwards [hF.first,ae_mono hBs hBal,
      ae_mono hBp (positiveNonneg_singleton hF.nonneg)] with y hy hBy hn
    rw [hBy.1]
    exact max_le hy hn
  · rw [← hBalb.2]
    exact hF.cost

theorem exclusion_of_preBalanceCorrection_and_balance
    {D : Kernel} {g M : ℝ → ℝ} {x₀ d₀ : ℝ}
    (hx : 0 < x₀) (hx' : x₀ ≤ 1/2) (hd : 0 < d₀)
    (hm : manyInequality x₀ d₀ g)
    (hCorr : ∀ᵐ b ∂openWindowBase (1/2), ∃ F : Kernel, PreBalanceCorrection D g M b F)
    (hBal : ∀ᵐ x ∂openWindowBase (1/2),
      g x = max (kernelSingleton D x) 0 ∧ M x = g x/(poissonConstant*x)) : False :=
  verified_single_scale_exclusion hx hx' hd hm (criticalCorrection_ae_of_balance hx' hCorr hBal)

/-- Assemble the positive comparisons and the a.e. scale witnesses.
The remaining hypotheses are precisely the data to be extracted from
the signed limiting sieve functional. -/
theorem exclusion_of_preBalanceCorrection_and_positive_comparison
    {H D : Kernel} {g M : ℝ → ℝ} {x₀ d₀ : ℝ}
    (hx : 0 < x₀) (hx' : x₀ ≤ 1/2) (hd₀ : 0 < d₀)
    (hmany : manyInequality x₀ d₀ g)
    (hCorr : ∀ᵐ b ∂openWindowBase (1/2), ∃ F : Kernel, PreBalanceCorrection D g M b F)
    (hmH : ∀ n, Measurable (H n)) (hmD : ∀ n, Measurable (D n))
    (hnH : positiveNonneg H) (hnG : positiveNonneg (subtractKernel H D))
    (hlH : positiveLevel H 1) (hlG : positiveLevel (subtractKernel H D) 1)
    (hiH : ignoresLargeAE H (1/2)) (hiG : ignoresLargeAE (subtractKernel H D) (1/2))
    (hfH : cutoffCost (1/2) H < ∞) (hfG : cutoffCost (1/2) (subtractKernel H D) < ∞)
    (hiD : ignoresLargeAE D (1/2)) (hMany : nonpos_at_many_small D)
    (hgm : AEMeasurable g (openWindowBase (1/2)))
    (hMn : ∀ᵐ x ∂openWindowBase (1/2), 0 ≤ M x)
    (hd : ∀ᵐ x ∂openWindowBase (1/2), kernelSingleton D x ≤ g x)
    (hInt : Integrable (fun x => M x/(1-x)) (openWindowBase (1/2)))
    (hUpper : (∫ x, M x/(1-x) ∂openWindowBase (1/2)) ≤
      (cutoffCost (1/2) D).toReal - (cutoffCost (1/2) (negKernel D)).toReal) : False := by
  have hBal := (balance_from_positive_thin_band hmH hmD hnH hnG hlH hlG hiH hiG hfH hfG hiD hMany
    hgm hMn (preBalance_g_over_scale_le hMn hCorr) hd hInt hUpper).1
  exact exclusion_of_preBalanceCorrection_and_balance hx hx' hd₀ hmany hCorr hBal

#print axioms exclusion_of_preBalanceCorrection_and_positive_comparison
#print axioms preBalance_g_over_scale_le
#print axioms criticalCorrection_ae_of_balance
#print axioms exclusion_of_preBalanceCorrection_and_balance

end GreavesQuadratic
