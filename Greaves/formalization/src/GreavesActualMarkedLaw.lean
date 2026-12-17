import GreavesMarkedMobiusLimit
import GreavesActualWindowInputs

/-! Selected marked atoms are an exact coordinate reindex of the
actual R36 large-prime correction measure, including θ_q. -/

open Set Filter Finset Real MeasureTheory
open scoped ENNReal NNReal Topology BigOperators

namespace GreavesMertens

theorem selectedMarkedAtoms_as_sum {I P Q : Type*} [Fintype I] [Fintype P] [Fintype Q]
    [DecidableEq I] [DecidableEq P]
    (x : P → ℝ) (b : Q → ℝ) (w : P → ℝ≥0) (t : Q → ℝ≥0)
    (F : Q → Finset P → ℝ) (T : Finset I) (pos : Bool) :
    selectedMarkedAtoms x b w t F T pos =
      ∑ q : Q, t q • (selectedTupleAtoms x w (F q) T pos).map (fun z => (b q,z)) := by
  classical
  unfold selectedMarkedAtoms selectedTupleAtoms
  have hm (q : Q) := finiteAtoms_map Finset.univ (fun (z : T → P) => x ∘ z)
    (selectedTupleWeight w (F q) pos) (fun (z : T → ℝ) => (b q,z)) (measurable_const.prodMk measurable_id)
  simp_rw [hm]
  unfold finiteAtoms
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_smul]
  rfl

theorem actualCorrectionSelected_reindex {I : Type*} [Fintype I] [LinearOrder I]
    (T : Finset I) {D h₀ B δ : ℝ} (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ)
    (h : PrimeSignData D h₀ B δ S E θ c) (pos : Bool) :
    selectedMarkedAtoms (primePosition D ∘ Subtype.val)
        (fun q : largePrimes D S E => 1-primePosition D q.val) (actualSmallWeight D S E θ)
        (fun q => (θ q.val).toNNReal)
        (fun q => primeSubtypeCoeff (smallPrimes D S E) (packetCorrection c q.val)) T pos =
      (actualCorrectionOrdered D S E θ c T.card pos).map
        (fun z => (z.1,MeasurableEquiv.piCongrLeft (fun _ : T => ℝ) (T.orderIsoOfFin rfl).toEquiv z.2)) := by
  classical
  let e := MeasurableEquiv.piCongrLeft (fun _ : T => ℝ) (T.orderIsoOfFin rfl).toEquiv
  let e' : (ℝ × (Fin T.card → ℝ)) → (ℝ × (T → ℝ)) := fun z => (z.1,e z.2)
  have he : Measurable e' := measurable_fst.prodMk (e.measurable.comp measurable_snd)
  rw [selectedMarkedAtoms_as_sum,actualCorrectionOrdered]
  change _ = FiniteMeasure.mapHom (f:=e') he _
  rw [map_sum,Finset.sum_subtype (largePrimes D S E) (fun _ => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro q _
  have hs := orderedPacket_coordinate_reindex T (smallPrimes D S E) (primePosition D) (odds θ)
    (packetCorrection c q.val) pos
    (fun p hp => (odds_nonneg_retained S E θ h.prob p (Finset.mem_filter.mp hp).1).1)
  unfold actualSmallWeight
  rw [hs]
  change _ = (_ : FiniteMeasure (ℝ × (Fin T.card → ℝ))).map e'
  rw [FiniteMeasure.map_smul _ he.aemeasurable]
  congr 1
  apply Subtype.ext
  simp only [FiniteMeasure.val_eq_toMeasure,FiniteMeasure.toMeasure_map]
  let b := 1-primePosition D q.val
  let m : Measure (Fin T.card → ℝ) := orderedPacketPositiveMeasure (smallPrimes D S E) (primePosition D) T.card
    (fun P => packetWeight (odds θ) P * signedWeight pos (packetCorrection c q.val P))
  let f₁ : (T → ℝ) → (ℝ × (T → ℝ)) := fun z => (b,z)
  let f₂ : (Fin T.card → ℝ) → (ℝ × (Fin T.card → ℝ)) := fun z => (b,z)
  change Measure.map f₁ (Measure.map e m) = Measure.map e' (Measure.map f₂ m)
  have hf₁ : Measurable f₁ := measurable_const.prodMk measurable_id
  have hf₂ : Measurable f₂ := measurable_const.prodMk measurable_id
  rw [Measure.map_map hf₁ e.measurable,Measure.map_map he hf₂]
  rfl

#print axioms selectedMarkedAtoms_as_sum
#print axioms actualCorrectionSelected_reindex
end GreavesMertens
