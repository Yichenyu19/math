import GreavesSmallCostMeasured
import GreavesPreBalanceToScale

open MeasureTheory Set Filter GreavesSecondOrder GreavesQuadratic
open scoped ENNReal BigOperators
namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 950000

local instance (c : ℝ) : SigmaFinite (openWindowBase c) := by unfold openWindowBase; infer_instance

abbrev correctionBase : Measure ℝ := openWindowBase (1/2)
abbrev correctionTuple (n : ℕ) : Measure (Fin n → ℝ) :=
  GreavesSupport.tupleMeasure correctionBase n

def correctionScaleWeight (b : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1-b)⁻¹

def correctionEmpty (C : ℝ → Kernel) (b : ℝ) : ℝ := C b 0 Fin.elim0

def correctionFull (C : ℝ → Kernel) (b : ℝ) : Kernel := extendSmallSym (1/2) (C b)

def correctionSpectrum (C : ℝ → Kernel) (b : ℝ) : ℝ≥0∞ :=
  cutoffCost (1/2) (correctionFull C b)

def correctionRealCost (C : ℝ → Kernel) (b : ℝ) : ℝ :=
  (correctionSpectrum C b).toReal

def jointCorrectionCost (C : ℝ → Kernel) : ℝ≥0∞ :=
  ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ p : ℝ × (Fin n → ℝ), ENNReal.ofReal (C p.1 n p.2) *
      (∏ i, ENNReal.ofReal (p.2 i)⁻¹) * correctionScaleWeight p.1
      ∂correctionBase.prod (correctionTuple n)

theorem measurable_correctionScaleWeight : Measurable correctionScaleWeight := by
  unfold correctionScaleWeight
  fun_prop

theorem measurable_correctionEmpty {C : ℝ → Kernel}
    (hm : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ) => C p.1 n p.2)) :
    Measurable (correctionEmpty C) :=
  (hm 0).comp (measurable_id.prodMk measurable_const)

theorem measurable_correctionSpectrum {C : ℝ → Kernel}
    (hm : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ) => C p.1 n p.2)) :
    Measurable (correctionSpectrum C) :=
  measurable_cutoffCost_joint _ (measurable_extendSmallSym_joint _ hm)

lemma measurable_correctionIntegrand {C : ℝ → Kernel}
    (hm : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ) => C p.1 n p.2)) (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) =>
      ENNReal.ofReal (C p.1 n p.2) * ∏ i, ENNReal.ofReal (p.2 i)⁻¹) := by
  apply (hm n).ennreal_ofReal.mul
  have h : Measurable (fun x : ℝ => ENNReal.ofReal x⁻¹) := by fun_prop
  exact (measurable_tupleDensity h n).comp measurable_snd

theorem jointCorrectionCost_fubini {C : ℝ → Kernel}
    (hm : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ) => C p.1 n p.2))
    (hs : ∀ᵐ b ∂correctionBase, ∀ n (e : Equiv.Perm (Fin n)),
      ∀ᵐ z ∂correctionTuple n, C b n (z ∘ e) = C b n z) :
    jointCorrectionCost C =
      ∫⁻ b, correctionSpectrum C b * correctionScaleWeight b ∂correctionBase := by
  let f (n : ℕ) (p : ℝ × (Fin n → ℝ)) :=
    ENNReal.ofReal (C p.1 n p.2) * ∏ i, ENNReal.ofReal (p.2 i)⁻¹
  let A (n : ℕ) (b : ℝ) := (n.factorial : ℝ≥0∞)⁻¹ *
    (∫⁻ z, f n (b,z) ∂correctionTuple n)
  have hM (n : ℕ) : Measurable (f n) := measurable_correctionIntegrand hm n
  have hA (n : ℕ) : Measurable (A n) := (hM n).lintegral_prod_right'.const_mul _
  have hE : jointCorrectionCost C =
      ∑' n, ∫⁻ b, A n b * correctionScaleWeight b ∂correctionBase := by
    unfold jointCorrectionCost
    apply tsum_congr
    intro n
    let h : ℝ × (Fin n → ℝ) → ℝ≥0∞ := fun p => f n p * correctionScaleWeight p.1
    have hh : Measurable h := (hM n).mul (measurable_correctionScaleWeight.comp measurable_fst)
    change (n.factorial : ℝ≥0∞)⁻¹ *
      (∫⁻ p, h p ∂correctionBase.prod (correctionTuple n)) = _
    rw [lintegral_prod h hh.aemeasurable,← lintegral_const_mul _ hh.lintegral_prod_right']
    apply lintegral_congr
    intro b
    have hFb : Measurable (fun z => f n (b,z)) :=
      (hM n).comp (measurable_const.prodMk measurable_id)
    change (n.factorial : ℝ≥0∞)⁻¹ * (∫⁻ z, f n (b,z) * correctionScaleWeight b ∂correctionTuple n) = _
    rw [lintegral_mul_const _ hFb]
    exact (mul_assoc _ _ _).symm
  rw [hE,← lintegral_tsum (μ := correctionBase) (f := fun n b => A n b * correctionScaleWeight b)
    (fun n => ((hA n).mul measurable_correctionScaleWeight).aemeasurable)]
  apply lintegral_congr_ae
  filter_upwards [hs] with b hb
  rw [ENNReal.tsum_mul_right]
  change (∑' n, A n b) * correctionScaleWeight b = correctionSpectrum C b * correctionScaleWeight b
  congr 1
  exact (cutoffCost_extendSmallSym hb).symm

theorem correctionSpectrum_ae_finite {C : ℝ → Kernel}
    (hm : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ) => C p.1 n p.2))
    (hF : (∫⁻ b, correctionSpectrum C b * correctionScaleWeight b ∂correctionBase) < ∞) :
    ∀ᵐ b ∂correctionBase, correctionSpectrum C b < ∞ := by
  have hb : ∀ᵐ b ∂correctionBase, b ∈ Ioo (0:ℝ) (1/2) := ae_restrict_mem measurableSet_Ioo
  have hM := (measurable_correctionSpectrum hm).mul measurable_correctionScaleWeight
  filter_upwards [ae_lt_top hM hF.ne,hb] with b h hb
  have hb' : 0 < 1-b := by linarith [hb.2]
  have hw : correctionScaleWeight b ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hb'))
  exact ENNReal.lt_top_of_mul_ne_top_left h.ne hw

theorem integral_correctionRealCost {C : ℝ → Kernel}
    (hm : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ) => C p.1 n p.2))
    (hs : ∀ᵐ b ∂correctionBase, ∀ n (e : Equiv.Perm (Fin n)),
      ∀ᵐ z ∂correctionTuple n, C b n (z ∘ e) = C b n z)
    (hFin : jointCorrectionCost C < ∞) :
    Integrable (fun b => correctionRealCost C b/(1-b)) correctionBase ∧
      (∫ b, correctionRealCost C b/(1-b) ∂correctionBase) = (jointCorrectionCost C).toReal := by
  let f (b : ℝ) := correctionRealCost C b/(1-b)
  have hm0 : Measurable (correctionRealCost C) := (measurable_correctionSpectrum hm).ennreal_toReal
  have hmF : Measurable f := hm0.div (measurable_const.sub measurable_id)
  have hW : ∀ᵐ b ∂correctionBase, b ∈ Ioo (0:ℝ) (1/2) := ae_restrict_mem measurableSet_Ioo
  have hN : 0 ≤ᵐ[correctionBase] f := by
    filter_upwards [hW] with b hb
    exact div_nonneg ENNReal.toReal_nonneg (by linarith [hb.2])
  have hJ := jointCorrectionCost_fubini hm hs
  have hF : (∫⁻ b, correctionSpectrum C b * correctionScaleWeight b ∂correctionBase) < ∞ :=
    hJ ▸ hFin
  have he : (∫⁻ b, ENNReal.ofReal (f b) ∂correctionBase) = jointCorrectionCost C := by
    rw [hJ]
    apply lintegral_congr_ae
    filter_upwards [correctionSpectrum_ae_finite hm hF] with b h
    unfold f correctionRealCost correctionScaleWeight
    rw [div_eq_mul_inv,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal h.ne]
  refine ⟨⟨hmF.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hN).2 (he ▸ hFin)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hN hmF.aestronglyMeasurable,he]

theorem preBalanceCorrection_ae {C : ℝ → Kernel} {D : Kernel}
    (hm : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ) => C p.1 n p.2))
    (hs : ∀ᵐ b ∂correctionBase, ∀ n (e : Equiv.Perm (Fin n)),
      ∀ᵐ z ∂correctionTuple n, C b n (z ∘ e) = C b n z)
    (hn : ∀ᵐ b ∂correctionBase, ∀ n, ∀ᵐ z ∂correctionTuple n, 0 ≤ C b n z)
    (hl : ∀ᵐ b ∂correctionBase, ∀ n, ∀ᵐ z ∂correctionTuple n, b < total z →
      packetMobius (kernelOnPacket (C b) z) Finset.univ = 0)
    (hfirst : ∀ᵐ b ∂correctionBase, ∀ᵐ x ∂openWindowBase b,
      kernelSingleton D x ≤ kernelSingleton (C b) x)
    (hFin : jointCorrectionCost C < ∞) :
    ∀ᵐ b ∂correctionBase, ∃ F : Kernel,
      PreBalanceCorrection (extendSmallSym (1/2) D) (correctionEmpty C) (correctionRealCost C) b F := by
  have hJ := jointCorrectionCost_fubini hm hs
  have hF : (∫⁻ b, correctionSpectrum C b * correctionScaleWeight b ∂correctionBase) < ∞ :=
    hJ ▸ hFin
  have hW : ∀ᵐ b ∂correctionBase, b ∈ Ioo (0:ℝ) (1/2) := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hW,hs,hn,hl,hfirst,correctionSpectrum_ae_finite hm hF] with b hb hs hn hl hf hfin
  have hMb (n : ℕ) : Measurable (C b n) := (hm n).comp (measurable_const.prodMk measurable_id)
  refine ⟨correctionFull C b,⟨measurable_extendSmallSym _ hMb,
    symmetric_extendSmallSym _ _,extendSmallSym_nonneg hs hn,extendSmallSym_level hs hl,
    extendSmallSym_empty _ _,?_,?_⟩⟩
  · filter_upwards [hf,ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := b))]
      with x hx hmem
    have hx' : x < (1/2:ℝ) := hmem.2.trans hb.2
    change kernelSingleton (extendSmallSym (1/2) D) x ≤ kernelSingleton (extendSmallSym (1/2) (C b)) x
    rw [extendSmallSym_singleton _ _ hx',extendSmallSym_singleton _ _ hx']
    exact hx
  · change correctionSpectrum C b ≤ ENNReal.ofReal (correctionSpectrum C b).toReal
    rw [ENNReal.ofReal_toReal hfin.ne]

theorem preBalanceCorrection_bundle {C : ℝ → Kernel} {D : Kernel}
    (hm : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ) => C p.1 n p.2))
    (hs : ∀ᵐ b ∂correctionBase, ∀ n (e : Equiv.Perm (Fin n)),
      ∀ᵐ z ∂correctionTuple n, C b n (z ∘ e) = C b n z)
    (hn : ∀ᵐ b ∂correctionBase, ∀ n, ∀ᵐ z ∂correctionTuple n, 0 ≤ C b n z)
    (hl : ∀ᵐ b ∂correctionBase, ∀ n, ∀ᵐ z ∂correctionTuple n, b < total z →
      packetMobius (kernelOnPacket (C b) z) Finset.univ = 0)
    (hfirst : ∀ᵐ b ∂correctionBase, ∀ᵐ x ∂openWindowBase b,
      kernelSingleton D x ≤ kernelSingleton (C b) x)
    (hFin : jointCorrectionCost C < ∞) :
    Measurable (correctionEmpty C) ∧ (∀ b, 0 ≤ correctionRealCost C b) ∧
    Integrable (fun b => correctionRealCost C b/(1-b)) correctionBase ∧
    (∫ b, correctionRealCost C b/(1-b) ∂correctionBase) = (jointCorrectionCost C).toReal ∧
    (∀ᵐ b ∂correctionBase, ∃ F : Kernel,
      PreBalanceCorrection (extendSmallSym (1/2) D) (correctionEmpty C) (correctionRealCost C) b F) :=
  ⟨measurable_correctionEmpty hm,fun _ => ENNReal.toReal_nonneg,
    (integral_correctionRealCost hm hs hFin).1,(integral_correctionRealCost hm hs hFin).2,
    preBalanceCorrection_ae hm hs hn hl hfirst hFin⟩

#print axioms measurable_correctionEmpty
#print axioms measurable_correctionSpectrum
#print axioms jointCorrectionCost_fubini
#print axioms correctionSpectrum_ae_finite
#print axioms integral_correctionRealCost
#print axioms preBalanceCorrection_ae
#print axioms preBalanceCorrection_bundle

end
end GreavesMarkedBudget
