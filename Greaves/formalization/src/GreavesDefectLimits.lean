import GreavesOrderedSymmetry
import GreavesR36References
import GreavesMarginSequence

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
noncomputable section
namespace GreavesMertens

/-- One common refinement for every order, mark and sign. -/
structure OrderedDefectLimits (s : ActualR36DefectSequence) where
  V : Ultrafilter ℕ
  refines : (V : Filter ℕ) ≤ atTop
  U : ∀ k : ℕ, Bool → FiniteMeasure (Fin k → ℝ)
  C : ∀ k : ℕ, Bool → FiniteMeasure (ℝ × (Fin k → ℝ))
  small_tendsto : ∀ k σ, Tendsto (fun j =>
    actualSmallOrdered (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j) (s.coefficients j) k σ) V (𝓝 (U k σ))
  corr_tendsto : ∀ k σ, Tendsto (fun j =>
    actualCorrectionOrdered (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j) (s.coefficients j) k σ) V (𝓝 (C k σ))

theorem orderedDefectLimits_nonempty (s : ActualR36DefectSequence) : Nonempty (OrderedDefectLimits s) := by
  obtain ⟨V,hV,⟨U,hU⟩,⟨C,hC⟩⟩ := actual_all_signed_packet_limits (fun j => (s.D j : ℝ))
    defectVanishing defectCutoff defectVanishing s.deleted s.exceptions s.probabilities
    s.coefficients s.D_tendsto (Eventually.of_forall fun j => (s.normalized j).1)
  exact ⟨⟨V,hV,U,C,fun k σ => (hU k σ).2.2,fun k σ => (hC k σ).2.2⟩⟩

variable {s : ActualR36DefectSequence}

def OrderedDefectLimits.u (L : OrderedDefectLimits s) (σ : Bool) (k : ℕ) (z : Fin k → ℝ) : ℝ :=
  ((L.U k σ : Measure _).rnDeriv (orderedSmallReference k) z).toReal

def OrderedDefectLimits.v (L : OrderedDefectLimits s) (σ : Bool) (b : ℝ) (k : ℕ)
    (z : Fin k → ℝ) : ℝ :=
  ((L.C k σ : Measure _).rnDeriv (orderedCorrectionReference k) (b,z)).toReal

def OrderedDefectLimits.d (L : OrderedDefectLimits s) (k : ℕ) (z : Fin k → ℝ) : ℝ :=
  L.u true k z - L.u false k z

theorem OrderedDefectLimits.u_nonneg (L : OrderedDefectLimits s) (σ : Bool) (k : ℕ)
    (z : Fin k → ℝ) : 0 ≤ L.u σ k z := ENNReal.toReal_nonneg

theorem OrderedDefectLimits.v_nonneg (L : OrderedDefectLimits s) (σ : Bool) (b : ℝ) (k : ℕ)
    (z : Fin k → ℝ) : 0 ≤ L.v σ b k z := ENNReal.toReal_nonneg

theorem OrderedDefectLimits.u_measurable (L : OrderedDefectLimits s) (σ : Bool) (k : ℕ) :
    Measurable (L.u σ k) := (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem OrderedDefectLimits.v_measurable (L : OrderedDefectLimits s) (σ : Bool) (k : ℕ) :
    Measurable (fun p : ℝ × (Fin k → ℝ) => L.v σ p.1 k p.2) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

theorem OrderedDefectLimits.u_symmetric (L : OrderedDefectLimits s) (σ : Bool) (k : ℕ)
    (e : Equiv.Perm (Fin k)) :
    ∀ᵐ z ∂orderedSmallReference k, L.u σ k (z ∘ e) = L.u σ k z :=
  smallLimit_symmetry (D := fun j => (s.D j : ℝ)) (S := s.deleted) (E := s.exceptions)
    (θ := s.probabilities) (c := s.coefficients) (L.small_tendsto k σ) e smallPrimeReference

theorem OrderedDefectLimits.v_symmetric (L : OrderedDefectLimits s) (σ : Bool) (k : ℕ)
    (e : Equiv.Perm (Fin k)) :
    ∀ᵐ z ∂orderedCorrectionReference k, L.v σ z.1 k (z.2 ∘ e) = L.v σ z.1 k z.2 :=
  correctionLimit_symmetry (D := fun j => (s.D j : ℝ)) (S := s.deleted) (E := s.exceptions)
    (θ := s.probabilities) (c := s.coefficients) (L.corr_tendsto k σ) e
    smallPrimeReference markPrimeReference

#print axioms orderedDefectLimits_nonempty
#print axioms OrderedDefectLimits.u_nonneg
#print axioms OrderedDefectLimits.v_nonneg
#print axioms OrderedDefectLimits.u_measurable
#print axioms OrderedDefectLimits.v_measurable
#print axioms OrderedDefectLimits.u_symmetric
#print axioms OrderedDefectLimits.v_symmetric
end GreavesMertens
