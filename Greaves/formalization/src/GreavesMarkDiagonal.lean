import GreavesAtomicMarks
import GreavesWindowDensityCompatibility
import Mathlib.MeasureTheory.Integral.Marginal

/-! Unequal mark coordinates have full measure. The strict local
ordered inequalities need no repeated-prime approximation. -/
noncomputable section
namespace GreavesMertens
open MeasureTheory Filter Finset Set
open scoped Topology ENNReal NNReal
set_option maxHeartbeats 2300000

theorem nonatomic_pi_diagonal {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : I → Measure ℝ) [∀ l, SigmaFinite (ρ l)] (i j : I) (hij : i ≠ j) [NullSingletonClass (ρ j)] :
    ∀ᵐ z ∂Measure.pi (fun l => ρ l), z i ≠ z j := by
  let T : Finset I := {i}
  let a : ↥T := ⟨i,mem_singleton_self _⟩
  let b : Remaining T := ⟨j,by simpa [T] using Ne.symm hij⟩
  let e : ((↥T → ℝ) × (Remaining T → ℝ)) ≃ᵐ (I → ℝ) := subsetMerge T
  let μ₁ := Measure.pi (fun l : ↥T => ρ l)
  let μ₂ := Measure.pi (fun l : Remaining T => ρ l)
  have he : (μ₁.prod μ₂).map e = Measure.pi (fun l => ρ l) := by
    have hh := (measurePreserving_piEquivPiSubtypeProd (fun l => ρ l) (fun l => l ∈ T)).symm.map_eq
    simp only [μ₁,μ₂,e,subsetMerge]
    convert hh using 3 <;> congr 1 <;> exact Subsingleton.elim _ _
  rw [← he,e.measurableEmbedding.ae_map_iff]
  have hm : MeasurableSet {z : (↥T → ℝ) × (Remaining T → ℝ) | z.1 a ≠ z.2 b} :=
    (measurableSet_eq_fun ((measurable_pi_apply a).comp measurable_fst)
      ((measurable_pi_apply b).comp measurable_snd)).compl
  have hr : ∀ᵐ z ∂μ₁.prod μ₂, z.1 a ≠ z.2 b := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    apply Eventually.of_forall
    intro f
    have hh : ∀ᵐ y ∂ρ j, f a ≠ y := by rw [ae_iff]; simp [eq_comm]
    exact (Measure.quasiMeasurePreserving_eval (fun l : Remaining T => ρ l) b).ae hh
  filter_upwards [hr] with z hz
  change e z i ≠ e z j
  have hi : e z i = z.1 a := by
    unfold e subsetMerge
    simp [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,T,a]
  have hj : e z j = z.2 b := by
    unfold e subsetMerge
    simp [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,T,b,Ne.symm hij]
  rwa [hi,hj]

theorem nonatomic_pi_injective {I : Type*} [Fintype I] [DecidableEq I]
    (ρ : Measure ℝ) [SigmaFinite ρ] [NullSingletonClass ρ] :
    ∀ᵐ z ∂Measure.pi (fun _ : I => ρ), Function.Injective z := by
  rw [show (fun z : I → ℝ => Function.Injective z) =
    (fun z => ∀ (i j : I), i ≠ j → z i ≠ z j) from funext fun z => propext (by
      constructor
      · exact fun h i j hij he => hij (h he)
      · exact fun h i j he => by by_contra hn; exact h i j hn he)]
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  by_cases h : i = j
  · simp [h]
  · exact (nonatomic_pi_diagonal (fun _ : I => ρ) i j h).mono (fun _ hn _ => hn)

end GreavesMertens
#print axioms GreavesMertens.nonatomic_pi_injective
