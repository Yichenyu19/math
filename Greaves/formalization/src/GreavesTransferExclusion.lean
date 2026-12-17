import GreavesReferenceOrder
import GreavesManyNontrivial

open Filter MeasureTheory GreavesSecondOrder GreavesQuadratic GreavesSupport GreavesMarkedBudget Set
open scoped Topology ENNReal
noncomputable section
namespace GreavesMertens

lemma integrated_correction_empty {D : Kernel} {g M : ℝ → ℝ}
    (hgm : AEMeasurable g correctionBase)
    (hMn : ∀ᵐ x ∂correctionBase, 0 ≤ M x)
    (hInt : Integrable (fun x => M x/(1-x)) correctionBase)
    (hCorr : ∀ᵐ b ∂correctionBase, ∃ F : Kernel, PreBalanceCorrection D g M b F) :
    Integrable (fun x => g x/x) correctionBase := by
  have hg := preBalance_g_over_scale_le hMn hCorr
  have hmem : ∀ᵐ x ∂correctionBase, x ∈ Ioo (0:ℝ) (1/2) :=
    ae_restrict_mem measurableSet_Ioo
  apply (hInt.const_mul poissonConstant).mono' (hgm.div aemeasurable_id).aestronglyMeasurable
  filter_upwards [hmem,hMn,hg] with x hx hMx hgx
  have h1 : 0 < 1-x := by linarith [hx.2]
  change ‖g x / x‖ ≤ poissonConstant*(M x/(1-x))
  rw [Real.norm_of_nonneg hgx.1]
  exact hgx.2.trans (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ h1).mpr (by nlinarith [mul_nonneg hMx hx.1.le])) poissonConstant_pos.le)

/-- Last analytic reduction on the *actual* four weak limits. All hypotheses
here are transfer statements from the finite ordered packet measures. -/
theorem OrderedDefectLimits.exclusion_of_transfer {s : ActualR36DefectSequence}
    (L : OrderedDefectLimits s)
    (hU : ∀ n, ∀ᵐ z ∂orderedSmallReference n, 1 < total z →
      packetMobius (kernelOnPacket L.d z) Finset.univ = 0)
    (hC : ∀ n, ∀ᵐ p ∂orderedCorrectionReference n, p.1 < total p.2 →
      packetMobius (kernelOnPacket (L.v true p.1) p.2) Finset.univ = 0)
    (hfirst : ∀ᵐ p ∂correctionBase.prod correctionBase, p.2 < p.1 →
      kernelSingleton L.d p.2 ≤ kernelSingleton (L.v true p.1) p.2)
    (hmany : ∀ᵐ x ∂correctionBase, manyInequality x (kernelSingleton (L.u true) x)
      (correctionEmpty (L.v true)))
    (hEmpty : ∀ᵐ b ∂packetBox (1/2) 3,
      (∀ i, b i ∈ Ioo (7/20 : ℝ) (2/5)) → L.u true 0 Fin.elim0 ≤ ∑ i, L.v true (b i) 0 Fin.elim0)
    (hNorm : (1/2 : ℝ≥0∞) ≤ ENNReal.ofReal (L.u true 0 Fin.elim0) +
      ∫⁻ x, ENNReal.ofReal (kernelSingleton (L.u true) x) * ENNReal.ofReal x⁻¹ ∂correctionBase)
    (hFin : smallPacketMass (L.u true) < ∞)
    (hBudget : smallPacketMass (L.u false) + jointCorrectionCost (L.v true) ≤
      smallPacketMass (L.u true)) : False := by
  let D := extendSmallSym (1/2) L.d
  let g := correctionEmpty (L.v true)
  let M := correctionRealCost (L.v true)
  have hsym : smallSymmetric L.d := smallSymmetric_sub (L.small_symmetric true) (L.small_symmetric false)
  have hsm (p : Bool) : smallNonnegative (L.u p) :=
    fun n => ae_of_all _ (L.u_nonneg p n)
  obtain ⟨hJoint,hD,hN,hB⟩ := smallSigned_budget
    (L.u_measurable true) (L.u_measurable false)
    (L.small_symmetric true) (L.small_symmetric false) (hsm true) (hsm false) hFin hBudget
  obtain ⟨hgm,hM,hInt,hEq,hCorr⟩ := preBalanceCorrection_of_joint (C := L.v true) (D := L.d)
    (L.v_measurable true) (L.joint_symmetric true)
    (fun n => ae_of_all _ (fun p => L.v_nonneg true p.1 n p.2))
    (fun n => ae_mono (orderedCorrectionReference_ge_open n) (hC n)) hfirst hJoint
  have hMn : ∀ᵐ x ∂correctionBase, 0 ≤ M x := ae_of_all _ hM
  have hgInt := integrated_correction_empty hgm.aemeasurable hMn hInt hCorr
  have hgp := correction_nontrivial_of_many hmany hgInt hNorm hEmpty
  have hPG := ae_le_of_manyInequality hmany hgInt
  have hDP : ∀ᵐ x ∂correctionBase, kernelSingleton D x ≤ kernelSingleton (L.u true) x := by
    have hm : ∀ᵐ x ∂correctionBase, x ∈ Ioo (0:ℝ) (1/2) := ae_restrict_mem measurableSet_Ioo
    filter_upwards [hm] with x hx
    unfold D
    rw [extendSmallSym_singleton _ _ hx.2]
    exact sub_le_self _ (L.u_nonneg false 1 (fun _ => x))
  have hma : ∀ᵐ x ∂correctionBase, manyInequality x (kernelSingleton D x) g := by
    filter_upwards [hDP,hmany] with x hx ht
    intro k
    filter_upwards [ht k] with y hy
    exact fun hu => hx.trans (hy hu)
  have hd : ∀ᵐ x ∂correctionBase, kernelSingleton D x ≤ g x :=
    hDP.and hPG |>.mono (fun _ h => h.1.trans h.2)
  have hDmeas : ∀ n, Measurable (D n) :=
    measurable_extendSmallSym (1/2) (measurable_subtractKernel
      (L.u_measurable true) (L.u_measurable false))
  have hDlevel : positiveLevel D 1 := extendSmallSym_level hsym
    (fun n => ae_mono (orderedSmallReference_ge_open n) (hU n))
  exact exclude_signed_corrections hDmeas hDlevel (extendSmallSym_ignore _ _)
    (extendSmallSym_smallMultiNonpositive hsym L.small_multi)
    hD hN hgm.aemeasurable hgp hMn hCorr hd hma hInt (hEq.trans_le hB)

#print axioms integrated_correction_empty
#print axioms OrderedDefectLimits.exclusion_of_transfer
end GreavesMertens
