import GreavesDampedVolterra
import GreavesMobiusBothSigns
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace GreavesSupport

def dampedWindow (a R : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc 0 R)).withDensity (fun x => ENNReal.ofReal (damp a x / x))

theorem dampedWindow_bound (a R : ℝ) :
    dampedWindow a R ≤ ENNReal.ofReal a • volume.restrict (Ioc 0 R) := by
  unfold dampedWindow
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := R))]
    with x hx
  apply ENNReal.ofReal_le_ofReal
  exact (div_le_iff₀ hx.1).2 (damp_le a x)

theorem dampedWindow_mass_le (a R : ℝ) :
    dampedWindow a R univ ≤ ENNReal.ofReal a * ENNReal.ofReal R := by
  have h := dampedWindow_bound a R univ
  simpa [Measure.smul_apply, Real.volume_Ioc] using h

instance (a R : ℝ) : IsFiniteMeasure (dampedWindow a R) :=
  ⟨(dampedWindow_mass_le a R).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩

theorem dampedWindow_ae_pos (a R : ℝ) : ∀ᵐ x ∂dampedWindow a R, 0 < x := by
  have ht : ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) R), 0 < x := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := R))]
      with _ hx using hx.1
  exact ht.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

/-- Common coordinate absolute continuity lifts to every finite tuple:
the distinct labeled coordinates are not identified by their values. -/
theorem tupleMeasure_absolutelyContinuous (μ ν : Measure ℝ) [SigmaFinite μ] [SigmaFinite ν]
    (h : μ ≪ ν) (n : ℕ) : tupleMeasure μ n ≪ tupleMeasure ν n := by
  induction n with
  | zero =>
    have he : tupleMeasure μ 0 = tupleMeasure ν 0 := by
      apply Measure.pi_eq
      intro s hs
      simp
    rw [he]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have hm : Measure.map e (μ.prod (tupleMeasure μ n)) = tupleMeasure μ (n+1) :=
      ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm).map_eq
    have hv : Measure.map e (ν.prod (tupleMeasure ν n)) = tupleMeasure ν (n+1) :=
      ((measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => ν) 0).symm).map_eq
    rw [← hm, ← hv]
    intro t ht
    rw [e.map_apply] at ht ⊢
    exact h.prod ih ht

theorem dampedWindow_level_from_positiveVolume (a R : ℝ)
    (K : (n : ℕ) → (Fin n → ℝ) → ℝ) (b : ℝ)
    (hlevel : ∀ n, ∀ᵐ ω : Fin n → ℝ ∂tupleMeasure (volume.restrict (Ioi 0)) n,
      b < (∑ i, ω i) →
        GreavesSecondOrder.packetMobius (GreavesSecondOrder.kernelOnPacket K ω) Finset.univ = 0)
    (n : ℕ) :
    ∀ᵐ ω : Fin n → ℝ ∂tupleMeasure (dampedWindow a R) n,
      b < (∑ i, ω i) →
        GreavesSecondOrder.packetMobius (GreavesSecondOrder.kernelOnPacket K ω) Finset.univ = 0 := by
  have hr : volume.restrict (Ioc (0:ℝ) R) ≪ volume.restrict (Ioi 0) :=
    Measure.absolutelyContinuous_of_le (Measure.restrict_mono
      (fun _ hx => hx.1) le_rfl)
  have ha : dampedWindow a R ≪ volume.restrict (Ioi 0) :=
    (withDensity_absolutelyContinuous _ _).trans hr
  exact (hlevel n).filter_mono (tupleMeasure_absolutelyContinuous _ _ ha n).ae_le

/-- Both reverse-convolution sign choices for the actual damped coordinate
measure; the manuscript-level Lebesgue-a.e. condition on positive tuples suffices. -/
theorem actual_dampedWindow_both_support
    (a : ℝ) (K : (n : ℕ) → (Fin n → ℝ) → ℝ) (hK : ∀ k, Measurable (K k))
    (φ : ℝ → ℝ) (hφ : Measurable φ) (b R H : ℝ) (hH : 0 ≤ H)
    (hmax : ∀ t, ‖φ t‖ ≤ H) (hwindow : ∀ t > R, φ t = 0)
    (hloc : ∀ k, Integrable (radialAbs K R k) (tupleMeasure (dampedWindow a R) k))
    (hmas : Summable (fun k => (∫ x, radialAbs K R k x ∂tupleMeasure (dampedWindow a R) k) /
      (k.factorial : ℝ)))
    (hlevel : ∀ n, ∀ᵐ ω : Fin n → ℝ ∂tupleMeasure (volume.restrict (Ioi 0)) n,
      b < (∑ i, ω i) →
        GreavesSecondOrder.packetMobius (GreavesSecondOrder.kernelOnPacket K ω) Finset.univ = 0)
    (htest : ∀ t ≤ b, φ t = 0) :
    (∑' k, ∑' j, reverseConvolutionTerm (dampedWindow a R) K φ k j) = 0 ∧
    (∑' k, ∑' j, reverseConvolutionMinusTerm (dampedWindow a R) K φ k j) = 0 := by
  have hp : ∀ᵐ x ∂dampedWindow a R, 0 ≤ x := (dampedWindow_ae_pos a R).mono fun _ h => h.le
  exact ⟨finite_window_reverse_convolution_support _ hp K hK φ hφ b R H hH hmax
      hwindow hloc hmas (dampedWindow_level_from_positiveVolume a R K b hlevel) htest,
    finite_window_reverse_convolution_minus_support _ hp K hK φ hφ b R H hH hmax
      hwindow hloc hmas (dampedWindow_level_from_positiveVolume a R K b hlevel) htest⟩

#print axioms tupleMeasure_absolutelyContinuous
#print axioms actual_dampedWindow_both_support
#print axioms dampedWindow_bound
#print axioms dampedWindow_mass_le
#print axioms dampedWindow_ae_pos

end GreavesSupport
