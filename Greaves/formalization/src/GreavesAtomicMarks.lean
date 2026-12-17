import GreavesAxisRadon
import GreavesActualSelectedLaw
import GreavesPrimeAtomWindow
import Mathlib.MeasureTheory.Group.Prod

/-! The exact singleton/empty atom laws of the common ordered limits. -/
noncomputable section
namespace GreavesMertens
open Set Filter Finset MeasureTheory
open scoped Topology NNReal ENNReal BigOperators
set_option maxHeartbeats 2400000

def markReflection : ℝ ≃ᵐ ℝ where
  toEquiv := ⟨fun r => 1-r,fun r => 1-r,fun r => by ring,fun r => by ring⟩
  measurable_toFun := measurable_const.sub measurable_id
  measurable_invFun := measurable_const.sub measurable_id

theorem markReflection_preserves_volume :
    MeasurePreserving markReflection (volume : Measure ℝ) volume :=
  (volume : Measure ℝ).measurePreserving_sub_left 1

def markAxisLimit : FiniteMeasure ℝ :=
  (primeReferenceWindow (1/2) 1 (by norm_num)).map markReflection

theorem markAxisLimit_toMeasure : (markAxisLimit : Measure ℝ) = markPrimeReference := by
  let f (x : ℝ) : ℝ≥0∞ := (Set.Ioc (1/2:ℝ) 1).indicator (fun x => ((1/x).toNNReal : ℝ≥0∞)) x
  let g (x : ℝ) : ℝ≥0∞ := (Set.Ioo (0:ℝ) (1/2)).indicator (fun x => ENNReal.ofReal (1/(1-x))) x
  have hf : Measurable f :=
    (ENNReal.continuous_coe.measurable.comp (continuous_real_toNNReal.measurable.comp
      (measurable_const.div measurable_id))).indicator measurableSet_Ioc
  have hgf : g =ᵐ[volume] fun x => f (markReflection x) := by
    have h0 : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h0] with x hx
    have he : markReflection x = 1-x := rfl
    by_cases h : x ∈ Set.Ioo (0:ℝ) (1/2)
    · have he' : markReflection x ∈ Set.Ioc (1/2:ℝ) 1 := ⟨by rw [he]; linarith [h.2],by rw [he]; linarith [h.1]⟩
      dsimp [g,f]
      rw [Set.indicator_of_mem h,Set.indicator_of_mem he',he]
      rfl
    · have he' : markReflection x ∉ Set.Ioc (1/2:ℝ) 1 := by
        intro he'
        apply h
        change 1/2 < 1-x ∧ 1-x ≤ 1 at he'
        exact ⟨lt_of_le_of_ne (by linarith [he'.2]) (Ne.symm hx),by linarith [he'.1]⟩
      simp only [g,f,Set.indicator_of_notMem h,Set.indicator_of_notMem he']
  change Measure.map markReflection ((volume.restrict (Set.Ioc (1/2:ℝ) 1)).withDensity
    (fun x => ((1/x).toNNReal : ℝ≥0∞))) =
      (volume.restrict (Set.Ioo (0:ℝ) (1/2))).withDensity (fun x => ENNReal.ofReal (1/(1-x)))
  rw [← withDensity_indicator measurableSet_Ioc,← withDensity_indicator measurableSet_Ioo]
  change Measure.map markReflection (volume.withDensity f) = volume.withDensity g
  rw [withDensity_congr_ae hgf]
  apply Measure.ext
  intro A hA
  rw [markReflection.map_apply,withDensity_apply _ (markReflection.measurable hA),withDensity_apply _ hA]
  have hAux : (volume.restrict A).map markReflection =
      volume.restrict (markReflection ⁻¹' A) := by
    apply Measure.ext
    intro U hU
    rw [markReflection.map_apply,Measure.restrict_apply (markReflection.measurable hU),Measure.restrict_apply hU]
    have hEq : (markReflection ⁻¹' U) ∩ A = markReflection ⁻¹' (U ∩ (markReflection ⁻¹' A)) := by
      ext x
      have hi : markReflection (markReflection x) = x := by change 1-(1-x)=x; ring
      simp [hi]
    rw [hEq,← Measure.map_apply markReflection.measurable (hU.inter (markReflection.measurable hA)),
      markReflection_preserves_volume.map_eq]
  rw [← hAux,lintegral_map hf markReflection.measurable]

def actualMarkAxis (D : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ) : FiniteMeasure ℝ :=
  finiteAtoms (largePrimes D S E) (largeParameter D) (fun q => (θ q).toNNReal)

theorem actualMarkAxis_tendsto (s : ActualR36DefectSequence) :
    Tendsto (fun j => actualMarkAxis (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j)) atTop (𝓝 markAxisLimit) := by
  have h := actualPrimeAtomWindow_weak (fun j => (s.D j : ℝ)) defectVanishing defectCutoff defectVanishing
    s.deleted s.exceptions s.probabilities s.coefficients s.D_tendsto
    (a := 1/2) (b := 1) (by norm_num) (by norm_num) le_rfl tendsto_defectVanishing
    (Filter.Eventually.of_forall (fun j => (s.normalized j).1)) false
  have hc : Continuous markReflection := continuous_const.sub continuous_id
  apply ((FiniteMeasure.continuous_map hc).tendsto _ |>.comp h).congr
  intro j
  have hDj : (1:ℝ) < s.D j := by exact_mod_cast lt_of_lt_of_le (by decide : (1:ℕ) < 2) (s.D_large j)
  change (finiteAtoms (signBox (s.D j) (1/2) 1 (s.deleted j) (s.exceptions j)) (primePosition (s.D j))
    (fun p => (s.probabilities j p).toNNReal)).map markReflection = actualMarkAxis (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j)
  rw [signBox_large_eq hDj,finiteAtoms_map _ _ _ _ markReflection.measurable]
  rfl

theorem ordered_singleton_atoms (S : Finset ℕ) (x w : ℕ → ℝ)
    (F : Finset ℕ → ℝ) (σ : Bool) (hw : ∀ p ∈ S, 0 ≤ w p) :
    orderedPacketPositiveMeasure S x 1 (fun T => packetWeight w T*signedWeight σ (F T)) =
      finiteAtoms S (fun p (_ : Fin 1) => x p) (fun p => (w p).toNNReal*(signedWeight σ (F {p})).toNNReal) := by
  classical
  rw [orderedPacket_as_all_tuples S x w 1 F σ hw]
  unfold finiteAtoms
  let e := Equiv.funUnique (Fin 1) ↥S
  rw [← e.symm.sum_comp]
  rw [← sum_attach S]
  apply sum_congr rfl
  intro p hp
  have hi : Function.Injective (e.symm p) := fun a b _ => Subsingleton.elim _ _
  unfold selectedTupleWeight
  rw [ite_eq_left hi]
  have he : (univ : Finset (Fin 1)).image (e.symm p) = {p} := by
    ext q
    simp [e,Equiv.funUnique]
  rw [he]
  simp [primeSubtypeCoeff,tupleProductWeight,e,Equiv.funUnique]
  rfl

end GreavesMertens
#print axioms GreavesMertens.markAxisLimit_toMeasure
#print axioms GreavesMertens.actualMarkAxis_tendsto
#print axioms GreavesMertens.ordered_singleton_atoms
