import GreavesOrderedVanishing
import GreavesSignedParts
import GreavesJointCorrectionFubini

open Filter MeasureTheory GreavesSecondOrder GreavesQuadratic GreavesSupport GreavesMarkedBudget Set
open scoped Topology ENNReal
noncomputable section
namespace GreavesMertens

theorem smallPrimeReference_ge_open : openWindowBase (1/2) ≤ smallPrimeReference := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [smallPrimeReference,withDensity_apply _ hS]
  change _ ≤ ∫⁻ x in S, ENNReal.ofReal (1/x) ∂openWindowBase (1/2)
  have h : ∀ᵐ x ∂openWindowBase (1/2), x ∈ Ioo (0:ℝ) (1/2) :=
    ae_restrict_mem measurableSet_Ioo
  rw [← setLIntegral_one]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae h] with x hx
  rw [ENNReal.one_le_ofReal]
  exact (one_le_div hx.1).mpr (by linarith [hx.2])

theorem markPrimeReference_ge_open : openWindowBase (1/2) ≤ markPrimeReference := by
  apply Measure.le_iff.mpr
  intro S hS
  rw [markPrimeReference,withDensity_apply _ hS]
  change _ ≤ ∫⁻ x in S, ENNReal.ofReal (1/(1-x)) ∂openWindowBase (1/2)
  have h : ∀ᵐ x ∂openWindowBase (1/2), x ∈ Ioo (0:ℝ) (1/2) :=
    ae_restrict_mem measurableSet_Ioo
  rw [← setLIntegral_one]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae h] with x hx
  rw [ENNReal.one_le_ofReal]
  exact (one_le_div (by linarith [hx.2] : 0 < 1-x)).mpr (by linarith [hx.1])

theorem tupleOrder_mono {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν] (h : μ ≤ ν) (k : ℕ) :
    tupleMeasure μ k ≤ tupleMeasure ν k := by
  induction k with
  | zero =>
    unfold tupleMeasure
    rw [Measure.pi_of_empty _ Fin.elim0,Measure.pi_of_empty _ Fin.elim0]
  | succ k ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (0 : Fin (k+1))).symm
    have he (ρ : Measure ℝ) [SigmaFinite ρ] :
        (ρ.prod (tupleMeasure ρ k)).map e = tupleMeasure ρ (k+1) :=
      (measurePreserving_piFinSuccAbove (fun _ => ρ) (0 : Fin (k+1))).symm.map_eq
    rw [← he μ, ← he ν]
    unfold tupleMeasure at *
    exact Measure.map_mono (Measure.prod_mono h ih) e.measurable

theorem orderedSmallReference_ge_open (k : ℕ) :
    tupleMeasure (openWindowBase (1/2)) k ≤ orderedSmallReference k := by
  have : SigmaFinite (openWindowBase (1/2)) := by unfold openWindowBase; infer_instance
  exact tupleOrder_mono smallPrimeReference_ge_open k

theorem orderedCorrectionReference_ge_open (k : ℕ) :
    correctionBase.prod (correctionTuple k) ≤ orderedCorrectionReference k := by
  exact Measure.prod_mono markPrimeReference_ge_open (orderedSmallReference_ge_open k)

variable {s : ActualR36DefectSequence}

theorem OrderedDefectLimits.small_symmetric (L : OrderedDefectLimits s) (σ : Bool) :
    smallSymmetric (L.u σ) := fun n e =>
  ae_mono (orderedSmallReference_ge_open n) (L.u_symmetric σ n e)

theorem OrderedDefectLimits.joint_symmetric (L : OrderedDefectLimits s) (σ : Bool)
    (n : ℕ) (e : Equiv.Perm (Fin n)) :
    ∀ᵐ z ∂correctionBase.prod (correctionTuple n), L.v σ z.1 n (z.2 ∘ e) = L.v σ z.1 n z.2 :=
  ae_mono (orderedCorrectionReference_ge_open n) (L.v_symmetric σ n e)

theorem OrderedDefectLimits.small_multi (L : OrderedDefectLimits s) (k : ℕ) (hk : 2 ≤ k) :
    ∀ᵐ z ∂tupleMeasure (openWindowBase (1/2)) k, L.d k z ≤ 0 := by
  have h := ae_mono (orderedSmallReference_ge_open k) (Measure.rnDeriv_zero (orderedSmallReference k))
  filter_upwards [h] with z hz
  apply sub_nonpos.mpr
  refine le_trans ?_ (L.u_nonneg false k z)
  unfold OrderedDefectLimits.u
  rw [L.losses.1 k hk]
  change (Measure.rnDeriv (0 : Measure _) (orderedSmallReference k) z).toReal ≤ 0
  rw [hz]
  simp

theorem OrderedDefectLimits.marked_negative_vanishes (L : OrderedDefectLimits s) (k : ℕ) :
    ∀ᵐ z ∂orderedCorrectionReference k, L.v false z.1 k z.2 = 0 := by
  filter_upwards [Measure.rnDeriv_zero (orderedCorrectionReference k)] with z hz
  unfold OrderedDefectLimits.v
  rw [L.losses.2 k]
  change (Measure.rnDeriv (0 : Measure _) (orderedCorrectionReference k) z).toReal = 0
  rw [hz]
  simp

#print axioms smallPrimeReference_ge_open
#print axioms markPrimeReference_ge_open
#print axioms tupleOrder_mono
#print axioms orderedSmallReference_ge_open
#print axioms orderedCorrectionReference_ge_open
#print axioms OrderedDefectLimits.small_symmetric
#print axioms OrderedDefectLimits.joint_symmetric
#print axioms OrderedDefectLimits.small_multi
#print axioms OrderedDefectLimits.marked_negative_vanishes
end GreavesMertens
