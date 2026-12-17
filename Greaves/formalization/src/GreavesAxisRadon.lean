import GreavesAtomicAxisProducts
import Mathlib.MeasureTheory.Integral.Marginal

/-! Replacing one product-coordinate law changes exactly its RN
density on that coordinate, even when its measure has a singular part. -/
noncomputable section
namespace GreavesMertens
open Set Filter Finset MeasureTheory
open scoped BigOperators Topology ENNReal NNReal
set_option maxHeartbeats 2400000

theorem finite_axis_rnDeriv {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    (ρ : I → FiniteMeasure X) (μ : FiniteMeasure X) (i : I) :
    ∀ᵐ z ∂(Measure.pi fun j => (ρ j : Measure X)),
      (FiniteMeasure.pi (Function.update ρ i μ) : Measure (I → X)).rnDeriv
        (Measure.pi fun j => (ρ j : Measure X)) z =
      (μ : Measure X).rnDeriv (ρ i : Measure X) (z i) := by
  let T : Finset I := {i}
  let a : ↥T := ⟨i,mem_singleton_self i⟩
  letI : Unique ↥T := ⟨⟨a⟩,fun j => Subtype.ext (mem_singleton.mp j.property)⟩
  let e : ((↥T → X) × (Remaining T → X)) ≃ᵐ (I → X) := subsetMerge T
  let ν := FiniteMeasure.pi (fun j : Remaining T => ρ j)
  let μT := FiniteMeasure.pi (fun _ : ↥T => μ)
  let ρT := FiniteMeasure.pi (fun _ : ↥T => ρ i)
  have hPi : (packetLift e μT ν : Measure (I → X)) =
      (FiniteMeasure.pi (Function.update ρ i μ) : Measure (I → X)) := by
    rw [packetLift_toMeasure]
    simp only [FiniteMeasure.toMeasure_pi,e,subsetMerge]
    have h := (measurePreserving_piEquivPiSubtypeProd
      (fun j => (Function.update ρ i μ j : Measure X)) (fun j => j ∈ T)).symm.map_eq
    convert h using 3
    · change (Measure.pi fun _ : ↥T => (μ : Measure X)) = _
      have he : (fun _ : ↥T => (μ : Measure X)) =
          (fun j : ↥T => (Function.update ρ i μ j : Measure X)) := by
        funext j
        have hj : (j : I) = i := mem_singleton.mp j.property
        simp [hj]
      rw [he]
      congr 1 <;> exact Subsingleton.elim _ _
    · change (Measure.pi fun j : Remaining T => (ρ j : Measure X)) = _
      apply congrArg Measure.pi
      funext j
      have hj : (j : I) ≠ i := fun hj => j.property (by simp [T,hj])
      simp [Function.update_of_ne hj]
  have hρ : (packetLift e ρT ν : Measure (I → X)) = Measure.pi (fun j => (ρ j : Measure X)) := by
    rw [packetLift_toMeasure]
    simp only [FiniteMeasure.toMeasure_pi,e,subsetMerge]
    have h := (measurePreserving_piEquivPiSubtypeProd
      (fun j => (ρ j : Measure X)) (fun j => j ∈ T)).symm.map_eq
    convert h using 3
    change (Measure.pi fun _ : ↥T => (ρ i : Measure X)) = _
    have he : (fun _ : ↥T => (ρ i : Measure X)) =
        (fun j : ↥T => (ρ j : Measure X)) := by
      funext j
      rw [show (j : I) = i from mem_singleton.mp j.property]
    rw [he]
    congr 1 <;> exact Subsingleton.elim _ _
    all_goals rfl
  let f : (↥T → X) ≃ᵐ X := MeasurableEquiv.funUnique ↥T X
  have hμF : Measure.map f (μT : Measure (↥T → X)) = (μ : Measure X) :=
    (measurePreserving_funUnique (μ : Measure X) ↥T).map_eq
  have hρF : Measure.map f (ρT : Measure (↥T → X)) = (ρ i : Measure X) :=
    (measurePreserving_funUnique (ρ i : Measure X) ↥T).map_eq
  have hF := f.measurableEmbedding.rnDeriv_map (μT : Measure (↥T → X)) (ρT : Measure (↥T → X))
  rw [hμF,hρF] at hF
  let R := (ρT : Measure (↥T → X)).prod (ν : Measure (Remaining T → X))
  have hFprod := (Measure.quasiMeasurePreserving_fst
    (μ := (ρT : Measure (↥T → X))) (ν := (ν : Measure (Remaining T → X)))).ae hF
  have hFmap : ∀ᵐ z ∂R.map e,
      (μ : Measure X).rnDeriv (ρ i : Measure X) (f (e.symm z).1) =
      (μT : Measure (↥T → X)).rnDeriv (ρT : Measure (↥T → X)) (e.symm z).1 := by
    rw [e.measurableEmbedding.ae_map_iff]
    filter_upwards [hFprod] with y hy
    simpa only [e.symm_apply_apply] using hy
  have hBase := packetLift_rnDeriv_reference e μT ν (ρT : Measure (↥T → X))
  have hR : R.map e = Measure.pi (fun j => (ρ j : Measure X)) :=
    (packetLift_toMeasure e ρT ν).symm.trans hρ
  change ∀ᵐ z ∂R.map e,
    (packetLift e μT ν : Measure (I → X)).rnDeriv (R.map e) z =
      (μT : Measure (↥T → X)).rnDeriv (ρT : Measure (↥T → X)) (e.symm z).1 at hBase
  rw [hR,hPi] at hBase
  rw [hR] at hFmap
  filter_upwards [hBase,hFmap] with z hz hf
  rw [hz,← hf]
  congr 1

end GreavesMertens
#print axioms GreavesMertens.finite_axis_rnDeriv
