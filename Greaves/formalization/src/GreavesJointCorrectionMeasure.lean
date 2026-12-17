import GreavesJointCorrectionFubini

open MeasureTheory Set Filter GreavesSecondOrder GreavesQuadratic
open scoped ENNReal BigOperators
namespace GreavesMarkedBudget
noncomputable section

local instance (c : ℝ) : SigmaFinite (openWindowBase c) := by unfold openWindowBase; infer_instance

def correctionAtomWeight (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal x⁻¹
def correctionWeightedBase : Measure ℝ := correctionBase.withDensity correctionScaleWeight
def correctionWeightedAtom : Measure ℝ := correctionBase.withDensity correctionAtomWeight
abbrev correctionWeightedJoint (n : ℕ) : Measure (ℝ × (Fin n → ℝ)) :=
  correctionWeightedBase.prod (GreavesSupport.tupleMeasure correctionWeightedAtom n)

theorem measurable_correctionAtomWeight : Measurable correctionAtomWeight := by
  unfold correctionAtomWeight
  fun_prop

instance : SigmaFinite correctionWeightedBase := by
  unfold correctionWeightedBase
  apply SigmaFinite.withDensity_of_ne_top'
  intro b
  exact ENNReal.ofReal_ne_top

instance : SigmaFinite correctionWeightedAtom := by
  unfold correctionWeightedAtom
  apply SigmaFinite.withDensity_of_ne_top'
  intro x
  exact ENNReal.ofReal_ne_top

theorem correctionWeightedJoint_withDensity (n : ℕ) :
    correctionWeightedJoint n = (correctionBase.prod (correctionTuple n)).withDensity
      (fun p => correctionScaleWeight p.1 * tupleDensity n correctionAtomWeight p.2) := by
  unfold correctionWeightedJoint correctionWeightedBase correctionWeightedAtom
  haveI : SigmaFinite (correctionBase.withDensity correctionAtomWeight) :=
    show SigmaFinite correctionWeightedAtom from inferInstance
  rw [tupleMeasure_withDensity_const correctionBase correctionAtomWeight measurable_correctionAtomWeight]
  exact prod_withDensity measurable_correctionScaleWeight
    (measurable_tupleDensity measurable_correctionAtomWeight n)

theorem correction_joint_absolutelyContinuous (n : ℕ) :
    correctionBase.prod (correctionTuple n) ≪ correctionWeightedJoint n := by
  rw [correctionWeightedJoint_withDensity]
  have hm : Measurable (fun p : ℝ × (Fin n → ℝ) =>
      correctionScaleWeight p.1 * tupleDensity n correctionAtomWeight p.2) :=
    (measurable_correctionScaleWeight.comp measurable_fst).mul
      ((measurable_tupleDensity measurable_correctionAtomWeight n).comp measurable_snd)
  apply withDensity_absolutelyContinuous' hm.aemeasurable
  have hb : ∀ᵐ b ∂correctionBase, b ∈ Ioo (0:ℝ) (1/2) := ae_restrict_mem measurableSet_Ioo
  have hz : ∀ᵐ z ∂correctionTuple n, ∀ i, 0 < z i := by
    change ∀ᵐ z ∂GreavesSupport.tupleMeasure (openWindowBase (1/2)) n, ∀ i, 0 < z i
    rw [← restrict_strictTuple (1/2) n]
    exact ae_mono Measure.restrict_le_self (positiveBox_ae n)
  apply (Measure.ae_prod_iff_ae_ae (hm (measurableSet_singleton 0).compl)).mpr
  filter_upwards [hb] with b h_b
  filter_upwards [hz] with z h_z
  change correctionScaleWeight b * tupleDensity n correctionAtomWeight z ≠ 0
  have hp : 0 < 1-b := by linarith [h_b.2]
  apply mul_ne_zero (ENNReal.ofReal_pos.mpr (inv_pos.mpr hp)).ne'
  exact Finset.prod_ne_zero_iff.mpr (fun i _ =>
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (h_z i))).ne')

theorem correction_weighted_absolutelyContinuous (n : ℕ) :
    correctionWeightedJoint n ≪ correctionBase.prod (correctionTuple n) := by
  rw [correctionWeightedJoint_withDensity]
  exact withDensity_absolutelyContinuous _ _

theorem jointCorrectionCost_weighted_measure {C : ℝ → Kernel}
    (hm : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ) => C p.1 n p.2)) :
    jointCorrectionCost C =
      ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ p, ENNReal.ofReal (C p.1 n p.2) ∂correctionWeightedJoint n := by
  unfold jointCorrectionCost
  apply tsum_congr
  intro n
  rw [correctionWeightedJoint_withDensity,lintegral_withDensity_eq_lintegral_mul _ _
    (hm n).ennreal_ofReal]
  · congr 1
    apply lintegral_congr
    intro p
    change ENNReal.ofReal (C p.1 n p.2) * (∏ i, ENNReal.ofReal (p.2 i)⁻¹) * _ =
      (correctionScaleWeight p.1 * ∏ i, ENNReal.ofReal (p.2 i)⁻¹) * ENNReal.ofReal (C p.1 n p.2)
    ac_rfl
  · exact (measurable_correctionScaleWeight.comp measurable_fst).mul
      ((measurable_tupleDensity measurable_correctionAtomWeight n).comp measurable_snd)

#print axioms correctionWeightedJoint_withDensity
#print axioms correction_joint_absolutelyContinuous
#print axioms correction_weighted_absolutelyContinuous
#print axioms jointCorrectionCost_weighted_measure

end
end GreavesMarkedBudget
