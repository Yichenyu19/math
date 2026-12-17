import GreavesSignedComparison

open Filter MeasureTheory Set GreavesSecondOrder GreavesQuadratic
open scoped Topology ENNReal BigOperators

namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 850000

lemma level_gives_singleton_equal_empty {F : Kernel} {b : ℝ}
    (hLevel : positiveLevel F b) :
    ∀ᵐ t ∂positiveAxis, b < t → kernelSingleton F t = F 0 Fin.elim0 := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hem : MeasurePreserving e.symm positiveAxis (positiveBox 1) :=
    (measurePreserving_piUnique (fun _ : Fin 1 => positiveAxis)).symm
  have h := hem.quasiMeasurePreserving.ae (level_ignores_large_coordinates hLevel 1)
  filter_upwards [h] with t ht
  intro hb
  have heq : e.symm t = fun _ => t := by funext i; fin_cases i; rfl
  rw [heq] at ht
  have hs : smallLabels b (fun _ : Fin 1 => t) = ∅ := by
    ext i; simp [smallLabels,not_le_of_gt hb]
  rw [hs,kernelOnPacket_empty] at ht
  exact ht

lemma singleton_band_positive_axis {F : Kernel} {I : Set ℝ} (hI : MeasurableSet I)
    (hSub : I ⊆ Ioi 0) :
    bandOrder I 1 (ennKernel F 1) (undampedWeight 1) =
      ∫⁻ t in I, ENNReal.ofReal (kernelSingleton F t) * ENNReal.ofReal t⁻¹ ∂(volume : Measure ℝ) := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hem : MeasurePreserving e.symm positiveAxis (positiveBox 1) :=
    (measurePreserving_piUnique (fun _ : Fin 1 => positiveAxis)).symm
  unfold bandOrder
  norm_num [Nat.factorial,undampedWeight]
  rw [← hem.lintegral_comp_emb e.symm.measurableEmbedding]
  have heq (t : ℝ) : e.symm t = fun _ => t := by funext i; fin_cases i; rfl
  simp only [heq,total,Fin.sum_univ_one]
  have hInd (t : ℝ) : I.indicator (fun _ => (1:ℝ≥0∞)) t *
      (ennKernel F 1 (fun _ => t) * ENNReal.ofReal t⁻¹) =
      I.indicator (fun t => ENNReal.ofReal (kernelSingleton F t) * ENNReal.ofReal t⁻¹) t := by
    by_cases ht : t ∈ I
    · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht,one_mul]; rfl
    · rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem ht,zero_mul]
  simp_rw [hInd]
  rw [lintegral_indicator hI,show positiveAxis.restrict I = (volume : Measure ℝ).restrict I
    from Measure.restrict_restrict_of_subset hSub]

theorem singleton_c_over_b_le_common_density {F : Kernel} {b c : ℝ}
    (hb : 0 < b) (hc : 0 ≤ c) (hG : 0 ≤ F 0 Fin.elim0)
    (hLevel : positiveLevel F b) (hTail : commonTailDensity F b c) :
    F 0 Fin.elim0 / b ≤ c := by
  have hquot (h : ℝ) (hh : 0 < h) : F 0 Fin.elim0 / (b+h) ≤ c := by
    let I := Ioo b (b+h)
    have hI : MeasurableSet I := measurableSet_Ioo
    have hSub : I ⊆ Ioi b := fun _ ht => ht.1
    have hS : I ⊆ Ioi 0 := fun _ ht => hb.trans ht.1
    have hV : (volume : Measure ℝ) I = ENNReal.ofReal h := by
      rw [show I = Ioo b (b+h) from rfl, Real.volume_Ioo]; congr 1; ring
    have hSing := singleton_band_positive_axis (F := F) hI hS
    have hSingAE : ∀ᵐ t ∂((volume : Measure ℝ).restrict I), kernelSingleton F t = F 0 Fin.elim0 := by
      have hμ : (volume : Measure ℝ).restrict I ≤ positiveAxis := Measure.restrict_mono hS le_rfl
      filter_upwards [ae_mono hμ (level_gives_singleton_equal_empty hLevel),
        ae_restrict_mem (μ := volume) hI] with t ht ht'
      exact ht ht'.1
    -- Use nonnegative constant density on the window as a lower test.
    have hLower' : (∫⁻ _t in I, ENNReal.ofReal (F 0 Fin.elim0/(b+h)) ∂(volume : Measure ℝ)) ≤
        bandOrder I 1 (ennKernel F 1) (undampedWeight 1) := by
      rw [hSing]
      apply lintegral_mono_ae
      filter_upwards [hSingAE,ae_restrict_mem (μ := volume) hI] with t ht hm
      rw [ht,div_eq_mul_inv,ENNReal.ofReal_mul hG]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (inv_anti₀ (hb.trans hm.1) hm.2.le)) _
    rw [lintegral_const,Measure.restrict_apply_univ,hV,
      ← ENNReal.ofReal_mul (div_nonneg hG (by linarith))] at hLower'
    have hOne : bandOrder I 1 (ennKernel F 1) (undampedWeight 1) ≤
        oddBandMass I (ennKernel F) undampedWeight := by
      rw [oddBandMass_decompose]; exact le_self_add
    have hTail' := (hTail I (b+h) hI hSub (fun _ ht => ht.2.le)).2
    have ha := hLower'.trans (hOne.trans hTail'.le)
    rw [hV,← ENNReal.ofReal_mul hc] at ha
    exact le_of_mul_le_mul_right ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hh.le)).mp ha) hh
  have hcont : ContinuousAt (fun h : ℝ => F 0 Fin.elim0/(b+h)) 0 := by
    apply continuousAt_const.div
    · fun_prop
    · simp [hb.ne']
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hlim : Tendsto (fun h : ℝ => F 0 Fin.elim0/(b+h)) (𝓝[>] (0:ℝ))
      (𝓝 (F 0 Fin.elim0/b)) := by simpa using ht
  have hnear : ∀ᶠ h : ℝ in 𝓝[>] (0:ℝ), h ∈ Ioi 0 := self_mem_nhdsWithin
  exact le_of_tendsto hlim (hnear.mono (fun h hh => hquot h hh))

theorem singleton_half_cost_lower {F : Kernel} {b : ℝ}
    (hb : 0 < b) (hb' : b < 1/2) (hm : ∀ n, Measurable (F n))
    (hn : positiveNonneg F) (hLevel : positiveLevel F b) (hG : 0 ≤ F 0 Fin.elim0)
    (hFin : cutoffCost (1/2) F < ∞) :
    F 0 Fin.elim0 / b ≤ poissonConstant * (cutoffCost (1/2) F).toReal := by
  let hLocal : LocalPositive F b := ⟨hm,hn,hLevel,
    locally_finite_of_cutoffCost (by norm_num : 0 < (1/2:ℝ)) hm (hLevel.mono hb'.le) hFin⟩
  obtain ⟨c,hc,hTail⟩ := commonTailRule_verified F b hb (by linarith) hLocal
  have h := common_density_normalization hb hb'.le hm hLevel hFin hc hTail
  have hh := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hc),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg poissonConstant_pos.le (by norm_num))] at hh
  have he : c = poissonConstant * (cutoffCost (1/2) F).toReal := by linarith only [hh]
  exact (singleton_c_over_b_le_common_density hb hc hG hLevel hTail).trans_eq he

theorem balance_of_upper_lower {κ δ : ℝ} (hκ : 0 < κ)
    {M g d : ℝ → ℝ}
    (hgm : AEMeasurable g (openWindowBase (1/2)))
    (hdm : AEMeasurable d (openWindowBase (1/2)))
    (hM : ∀ᵐ x ∂openWindowBase (1/2), 0 ≤ M x)
    (hg : ∀ᵐ x ∂openWindowBase (1/2), 0 ≤ g x / x ∧ g x / x ≤ κ * M x)
    (hd : ∀ᵐ x ∂openWindowBase (1/2), d x ≤ g x)
    (hInt : Integrable (fun x => M x/(1-x)) (openWindowBase (1/2)))
    (hLower : δ ≤ (∫ x, max (d x) 0 / (x*(1-x)) ∂openWindowBase (1/2)) / κ)
    (hUpper : (∫ x, M x/(1-x) ∂openWindowBase (1/2)) ≤ δ) :
    (∀ᵐ x ∂openWindowBase (1/2), g x = max (d x) 0 ∧ M x = g x / (κ*x)) ∧
      Integrable (fun x => g x / x) (openWindowBase (1/2)) ∧
      (∫ x, M x/(1-x) ∂openWindowBase (1/2)) = δ := by
  let μ := openWindowBase (1/2)
  let P (x : ℝ) := max (d x) 0
  let X (x : ℝ) := (P x/(x*(1-x)))/κ
  let Y (x : ℝ) := (g x/x/κ)/(1-x)
  let Z (x : ℝ) := M x/(1-x)
  have hmem : ∀ᵐ x ∂μ, x ∈ Ioo (0:ℝ) (1/2) := ae_restrict_mem measurableSet_Ioo
  have hOrd : ∀ᵐ x ∂μ, 0 ≤ X x ∧ X x ≤ Y x ∧ Y x ≤ Z x := by
    filter_upwards [hmem,hM,hg,hd] with x hx hMx hgx hdx
    have h1 : 0 < 1-x := by linarith [hx.2]
    have hgn : 0 ≤ g x := by
      have := (le_div_iff₀ hx.1).mp hgx.1; simpa using this
    have hP : P x ≤ g x := max_le hdx hgn
    have hX : X x = (P x/x/κ)/(1-x) := by
      unfold X
      field_simp [hx.1.ne',h1.ne',hκ.ne']
    refine ⟨div_nonneg (div_nonneg (by exact le_max_right _ _) (mul_nonneg hx.1.le h1.le)) hκ.le, ?_, ?_⟩
    · rw [hX]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right hP hx.1.le) hκ.le) h1.le
    · apply div_le_div_of_nonneg_right _ h1.le
      exact (div_le_iff₀ hκ).mpr (by simpa [mul_comm] using hgx.2)
  have hXm : AEMeasurable X μ := by unfold X P; fun_prop
  have hYm : AEMeasurable Y μ := by unfold Y; fun_prop
  have hXI : Integrable X μ := by
    apply hInt.mono' hXm.aestronglyMeasurable
    filter_upwards [hOrd] with x hx
    rw [Real.norm_of_nonneg hx.1]
    exact hx.2.1.trans hx.2.2
  have hYI : Integrable Y μ := by
    apply hInt.mono' hYm.aestronglyMeasurable
    filter_upwards [hOrd] with x hx
    rw [Real.norm_of_nonneg (hx.1.trans hx.2.1)]
    exact hx.2.2
  have hXL : δ ≤ ∫ x, X x ∂μ := by
    unfold X P
    rw [integral_div]
    exact hLower
  have hXY := integral_mono_ae hXI hYI (hOrd.mono (fun _ h => h.2.1))
  have hYZ := integral_mono_ae hYI hInt (hOrd.mono (fun _ h => h.2.2))
  have hXeq : (∫ x, X x ∂μ) = ∫ x, Y x ∂μ := by linarith
  have hYeq : (∫ x, Y x ∂μ) = ∫ x, Z x ∂μ := by linarith
  have hXae := (integral_eq_iff_of_ae_le hXI hYI (hOrd.mono (fun _ h => h.2.1))).mp hXeq
  have hYae := (integral_eq_iff_of_ae_le hYI hInt (hOrd.mono (fun _ h => h.2.2))).mp hYeq
  refine ⟨?_, ?_, by linarith⟩
  · filter_upwards [hXae,hYae,hmem] with x hx hy hm
    have h1 : 0 < 1-x := by linarith [hm.2]
    change (P x/(x*(1-x)))/κ = (g x/x/κ)/(1-x) at hx
    change (g x/x/κ)/(1-x) = M x/(1-x) at hy
    constructor
    · change g x = P x
      field_simp [hm.1.ne',h1.ne',hκ.ne'] at hx
      nlinarith only [hx]
    · field_simp [hm.1.ne',h1.ne',hκ.ne'] at hy ⊢
      nlinarith only [hy]
  · apply (hInt.const_mul κ).mono' (hgm.div aemeasurable_id).aestronglyMeasurable
    filter_upwards [hmem,hM,hg] with x hx hMx hgx
    have h1 : 0 < 1-x := by linarith [hx.2]
    change ‖g x / x‖ ≤ κ*(M x/(1-x))
    rw [Real.norm_of_nonneg hgx.1]
    exact hgx.2.trans (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ h1).mpr (by nlinarith [mul_nonneg hMx hx.1.le])) hκ.le)

#print axioms level_gives_singleton_equal_empty
#print axioms singleton_band_positive_axis
#print axioms singleton_c_over_b_le_common_density
#print axioms singleton_half_cost_lower
#print axioms balance_of_upper_lower

end
end GreavesMarkedBudget
