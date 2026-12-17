import GreavesQuadraticIID
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
The independent tests can use any open interval with normalized
Lebesgue measure. This makes transport of the manuscript's Lebesgue-a.e.
conditions explicit and does not legitimise testing on atoms.
-/
namespace GreavesSecondOrder
open Finset MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable def normalizedWindow (a b : ℝ) : Measure ℝ :=
  ((volume : Measure ℝ) (Ioo a b))⁻¹ • (volume : Measure ℝ).restrict (Ioo a b)

theorem normalizedWindow_isProbability {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (normalizedWindow a b) := by
  constructor
  rw [normalizedWindow, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  apply ENNReal.inv_mul_cancel
  · rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_ne_zero_iff).mpr (sub_pos.mpr hab)
  · rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top

theorem normalizedWindow_ae_mem (a b : ℝ) :
    ∀ᵐ x ∂normalizedWindow a b, x ∈ Ioo a b := by
  have h : (normalizedWindow a b) (Ioo a b)ᶜ = 0 := by
    rw [normalizedWindow, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioo.compl]
    simp
  have hh := (measure_eq_zero_iff_ae_notMem.mp h)
  simpa using hh

/-- Explicit normalization at every finite cardinality. -/
theorem iid_normalizedWindow_formula {a b : ℝ} (hab : a < b) (n : Nat) :
    iidLaw (normalizedWindow a b) n =
      (((volume : Measure ℝ) (Ioo a b))⁻¹)^n •
      (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
        (Set.univ.pi (fun _ : Fin n => Ioo a b)) := by
  let hProb := normalizedWindow_isProbability hab
  rw [Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro S _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [normalizedWindow, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem iid_normalizedWindow_absolutelyContinuous {a b : ℝ} (hab : a < b) (n : Nat) :
    iidLaw (normalizedWindow a b) n ≪ Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) := by
  rw [iid_normalizedWindow_formula hab n]
  exact Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict

theorem iid_normalizedWindow_ae_of_volume {a b : ℝ} (hab : a < b) (n : Nat)
    {P : (Fin n → ℝ) → Prop}
    (h : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)), P x) :
    ∀ᵐ x ∂iidLaw (normalizedWindow a b) n, P x :=
  h.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr (iid_normalizedWindow_absolutelyContinuous hab n))

#print axioms normalizedWindow_isProbability
#print axioms normalizedWindow_ae_mem
#print axioms iid_normalizedWindow_formula
#print axioms iid_normalizedWindow_absolutelyContinuous
#print axioms iid_normalizedWindow_ae_of_volume
end GreavesSecondOrder
