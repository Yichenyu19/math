import GreavesActualOrderedBudget
import GreavesDefectLimits
import GreavesSignedParts
import GreavesJointCorrection
import GreavesDampedSpectrumBridge

open Set Finset Filter MeasureTheory GreavesQuadratic GreavesSecondOrder GreavesMarkedBudget GreavesSupport
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1500000
namespace GreavesMertens

def normalizedOrderedMassENN {X : Type*} [MeasurableSpace X] (n : ℕ)
    (m : FiniteMeasure X) : ℝ≥0∞ := (n.factorial : ℝ≥0∞)⁻¹ * (m : Measure X) univ

lemma normalizedOrderedMassENN_eq_ofReal {X : Type*} [MeasurableSpace X] (n : ℕ)
    (m : FiniteMeasure X) :
    normalizedOrderedMassENN n m = ENNReal.ofReal (normalizedOrderedMass n m) := by
  unfold normalizedOrderedMassENN normalizedOrderedMass
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ← FiniteMeasure.ennreal_mass,
    ENNReal.div_eq_inv_mul]
  simp

lemma normalizedOrderedMass_tendsto {X ι : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (n : ℕ) {f : ι → FiniteMeasure X} {l : Filter ι}
    {m : FiniteMeasure X} (h : Tendsto f l (𝓝 m)) :
    Tendsto (fun j => normalizedOrderedMass n (f j)) l (𝓝 (normalizedOrderedMass n m)) := by
  exact ((NNReal.continuous_coe.tendsto _).comp h.mass).div_const _

variable {s : ActualR36DefectSequence}

theorem orderedDefectLimits_variation_prefix_le (L : OrderedDefectLimits s) (N : ℕ) :
    (∑ n ∈ range N,
      ((normalizedOrderedMass n (L.U n true) + normalizedOrderedMass n (L.U n false)) +
      (normalizedOrderedMass n (L.C n true) + normalizedOrderedMass n (L.C n false)))) ≤ 1 := by
  have hT := tendsto_finsetSum (s := range N) (fun n _ =>
    ((normalizedOrderedMass_tendsto n (L.small_tendsto n true)).add
      (normalizedOrderedMass_tendsto n (L.small_tendsto n false))).add
      ((normalizedOrderedMass_tendsto n (L.corr_tendsto n true)).add
        (normalizedOrderedMass_tendsto n (L.corr_tendsto n false))))
  apply le_of_tendsto hT
  exact Eventually.of_forall fun j =>
    (actual_ordered_variation_prefix_le (s.deleted j) (s.exceptions j) (s.probabilities j) (s.coefficients j)
      (s.normalized j).1 N).trans_eq (s.normalized j).2.1

/-- No signed lower semicontinuity or limsup is invoked. Pass to the common
weak limit in each finite prefix using continuity of finite-measure mass,
then take the supremum of these positive prefixes. -/
theorem orderedDefectLimits_variation_le (L : OrderedDefectLimits s) :
    (∑' n, ((normalizedOrderedMassENN n (L.U n true) + normalizedOrderedMassENN n (L.U n false)) +
      (normalizedOrderedMassENN n (L.C n true) + normalizedOrderedMassENN n (L.C n false)))) ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  have hu n := add_nonneg (normalizedOrderedMass_nonneg n (L.U n true))
    (normalizedOrderedMass_nonneg n (L.U n false))
  have hc n := add_nonneg (normalizedOrderedMass_nonneg n (L.C n true))
    (normalizedOrderedMass_nonneg n (L.C n false))
  simp_rw [normalizedOrderedMassENN_eq_ofReal]
  have ha (n : ℕ) :
      (ENNReal.ofReal (normalizedOrderedMass n (L.U n true)) +
        ENNReal.ofReal (normalizedOrderedMass n (L.U n false))) +
      (ENNReal.ofReal (normalizedOrderedMass n (L.C n true)) +
        ENNReal.ofReal (normalizedOrderedMass n (L.C n false))) =
      ENNReal.ofReal ((normalizedOrderedMass n (L.U n true) + normalizedOrderedMass n (L.U n false)) +
        (normalizedOrderedMass n (L.C n true) + normalizedOrderedMass n (L.C n false))) := by
    rw [← ENNReal.ofReal_add (normalizedOrderedMass_nonneg _ _) (normalizedOrderedMass_nonneg _ _),
      ← ENNReal.ofReal_add (normalizedOrderedMass_nonneg _ _) (normalizedOrderedMass_nonneg _ _),
      ← ENNReal.ofReal_add (hu n) (hc n)]
  simp_rw [ha]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => add_nonneg (hu n) (hc n)), ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (orderedDefectLimits_variation_prefix_le L N)

lemma orderedSmallReference_eq_density (n : ℕ) :
    orderedSmallReference n =
      (tupleMeasure (openWindowBase (1/2)) n).withDensity
        (fun z => ∏ i, ENNReal.ofReal (z i)⁻¹) := by
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal x⁻¹) := by fun_prop
  change tupleMeasure smallPrimeReference n = _
  have hm : smallPrimeReference = (openWindowBase (1/2)).withDensity (fun x => ENNReal.ofReal x⁻¹) := by
    simp only [smallPrimeReference,openWindowBase,one_div]
  rw [hm]
  exact tupleMeasure_withDensity_const (openWindowBase (1/2)) _ hf n

lemma orderedCorrectionReference_eq_density (n : ℕ) :
    orderedCorrectionReference n =
      (correctionBase.prod (correctionTuple n)).withDensity
        (fun p : ℝ × (Fin n → ℝ) =>
          correctionScaleWeight p.1 * ∏ i, ENNReal.ofReal (p.2 i)⁻¹) := by
  unfold orderedCorrectionReference markPrimeReference
  rw [orderedSmallReference_eq_density]
  simp_rw [one_div]
  have hf : Measurable (fun x : ℝ => ENNReal.ofReal (1-x)⁻¹) := by fun_prop
  have hg : Measurable (fun z : Fin n → ℝ => ∏ i, ENNReal.ofReal (z i)⁻¹) := by fun_prop
  simpa only [correctionBase, correctionTuple, correctionScaleWeight, openWindowBase, one_div] using
    (prod_withDensity (μ := correctionBase) (ν := correctionTuple n) hf hg)

lemma integral_u_eq_reference_rn (L : OrderedDefectLimits s) (σ : Bool) (n : ℕ) :
    (∫⁻ z, ENNReal.ofReal (L.u σ n z) * ∏ i, ENNReal.ofReal (z i)⁻¹
      ∂tupleMeasure (openWindowBase (1/2)) n) =
      ∫⁻ z, (L.U n σ : Measure _).rnDeriv (orderedSmallReference n) z
        ∂orderedSmallReference n := by
  let ν := tupleMeasure (openWindowBase (1/2)) n
  let r := orderedSmallReference n
  let w (z : Fin n → ℝ) := ∏ i, ENNReal.ofReal (z i)⁻¹
  have he : r = ν.withDensity w := orderedSmallReference_eq_density n
  have hObs :
      (∫⁻ z, ENNReal.ofReal (L.u σ n z) ∂r) =
        ∫⁻ z, ENNReal.ofReal (L.u σ n z) * w z ∂ν := by
    conv_lhs => rw [he]
    rw [lintegral_withDensity_eq_lintegral_mul _ (by unfold w; fun_prop)
      (L.u_measurable σ n).ennreal_ofReal]
    simp only [Pi.mul_apply, mul_comm]
  change (∫⁻ z, ENNReal.ofReal (L.u σ n z) * w z ∂ν) = _
  rw [← hObs]
  apply lintegral_congr_ae
  filter_upwards [(L.U n σ : Measure _).rnDeriv_ne_top r] with z hz
  exact ENNReal.ofReal_toReal hz

lemma integral_v_eq_reference_rn (L : OrderedDefectLimits s) (σ : Bool) (n : ℕ) :
    (∫⁻ p : ℝ × (Fin n → ℝ), ENNReal.ofReal (L.v σ p.1 n p.2) *
      (∏ i, ENNReal.ofReal (p.2 i)⁻¹) * correctionScaleWeight p.1
      ∂correctionBase.prod (correctionTuple n)) =
    ∫⁻ p, (L.C n σ : Measure _).rnDeriv (orderedCorrectionReference n) p
      ∂orderedCorrectionReference n := by
  let ν := correctionBase.prod (correctionTuple n)
  let r := orderedCorrectionReference n
  let w (p : ℝ × (Fin n → ℝ)) := correctionScaleWeight p.1 * ∏ i, ENNReal.ofReal (p.2 i)⁻¹
  have he : r = ν.withDensity w := orderedCorrectionReference_eq_density n
  have hObs :
      (∫⁻ p, ENNReal.ofReal (L.v σ p.1 n p.2) ∂r) =
        ∫⁻ p, ENNReal.ofReal (L.v σ p.1 n p.2) * w p ∂ν := by
    conv_lhs => rw [he]
    rw [lintegral_withDensity_eq_lintegral_mul _
      (by unfold w correctionScaleWeight; fun_prop) (L.v_measurable σ n).ennreal_ofReal]
    simp only [Pi.mul_apply, mul_comm]
  calc
    _ = ∫⁻ p, ENNReal.ofReal (L.v σ p.1 n p.2) * w p ∂ν := by
      apply lintegral_congr
      intro p
      unfold w
      ac_rfl
    _ = _ := by
      rw [← hObs]
      apply lintegral_congr_ae
      filter_upwards [(L.C n σ : Measure _).rnDeriv_ne_top r] with p hp
      exact ENNReal.ofReal_toReal hp

/-- The four RN parts consume at most the original common variation budget.
Possible singular mass is not treated as an absolutely continuous density. -/
theorem orderedDefectLimits_rn_budget (L : OrderedDefectLimits s) :
    smallPacketMass (L.u true) + smallPacketMass (L.u false) +
      (jointCorrectionCost (L.v true) + jointCorrectionCost (L.v false)) ≤ 1 := by
  have hU n σ := Measure.lintegral_rnDeriv_le
    (μ := (L.U n σ : Measure _)) (ν := orderedSmallReference n)
  have hC n σ := Measure.lintegral_rnDeriv_le
    (μ := (L.C n σ : Measure _)) (ν := orderedCorrectionReference n)
  unfold smallPacketMass jointCorrectionCost
  simp_rw [integral_u_eq_reference_rn, integral_v_eq_reference_rn]
  rw [← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  apply le_trans _ (orderedDefectLimits_variation_le L)
  apply ENNReal.tsum_le_tsum
  intro n
  unfold normalizedOrderedMassENN
  exact add_le_add (add_le_add (mul_le_mul_right (hU n true) _) (mul_le_mul_right (hU n false) _))
    (add_le_add (mul_le_mul_right (hC n true) _) (mul_le_mul_right (hC n false) _))

theorem orderedDefectLimits_rn_budget_of_retention (L : OrderedDefectLimits s)
    (hRet : (1/2 : ℝ≥0∞) ≤ smallPacketMass (L.u true)) :
    smallPacketMass (L.u true) < ∞ ∧
      smallPacketMass (L.u false) + jointCorrectionCost (L.v true) ≤ smallPacketMass (L.u true) := by
  let P := smallPacketMass (L.u true)
  let N := smallPacketMass (L.u false)
  let C := jointCorrectionCost (L.v true)
  let Q := jointCorrectionCost (L.v false)
  have hB : P+N+(C+Q) ≤ 1 := orderedDefectLimits_rn_budget L
  have hP : P < ∞ := (le_trans le_self_add (le_trans le_self_add hB)).trans_lt (by simp)
  have hHalf : N + C + (1/2 : ℝ≥0∞) ≤ (1/2 : ℝ≥0∞) + 1/2 := by
    calc
      _ ≤ N+C+P := add_le_add_right hRet _
      _ ≤ N+C+P+Q := le_self_add
      _ = P+N+(C+Q) := by ac_rfl
      _ ≤ 1 := hB
      _ = _ := by
        have h₂ : (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2) := by
          rw [ENNReal.ofReal_div_of_pos (show (0:ℝ) < 2 by norm_num)]
          norm_num
        rw [h₂, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num
  have hpre := (ENNReal.add_le_add_iff_right (show (1/2 : ℝ≥0∞) ≠ ∞ by norm_num)).1 hHalf
  exact ⟨hP,hpre.trans hRet⟩

#print axioms orderedDefectLimits_variation_prefix_le
#print axioms orderedDefectLimits_variation_le
#print axioms orderedDefectLimits_rn_budget
#print axioms orderedDefectLimits_rn_budget_of_retention

end GreavesMertens
