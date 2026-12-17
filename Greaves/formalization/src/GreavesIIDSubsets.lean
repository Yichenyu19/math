import GreavesWindowAC

/-!
An a.e. identity on a lower-dimensional packet can be pulled back to
every labelled subset of an iid vector. This is not specialization to
the same numerical value on two coordinates.
-/
namespace GreavesSecondOrder
open Finset MeasureTheory Set
open scoped BigOperators

theorem iid_map_labelled_subset {ι U : Type*} [Fintype ι] [MeasurableSpace U]
    (μ : Measure U) [IsProbabilityMeasure μ] (S : Finset ι) :
    (Measure.pi (fun _ : ι => μ)).map (fun ω : ι → U => fun i : S => ω i) =
      Measure.pi (fun _ : S => μ) := by
  classical
  have hMeas : Measurable (fun ω : ι → U => fun i : S => ω i) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ι)
  symm
  apply Measure.pi_eq
  intro V hV
  let R : ι → Set U := fun i => if h : i ∈ S then V ⟨i,h⟩ else Set.univ
  have hpre : (fun ω : ι → U => fun i : S => ω i) ⁻¹' (Set.univ.pi V) = Set.univ.pi R := by
    ext ω
    change (fun i : S => ω i) ∈ Set.univ.pi V ↔ ω ∈ Set.univ.pi R
    rw [Set.mem_univ_pi, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · simpa [R,hi] using h ⟨i,hi⟩
      · simp [R,hi]
    · intro h i
      simpa [R,i.property] using h i
  rw [Measure.map_apply hMeas (.univ_pi hV), hpre, Measure.pi_pi,
    ← Finset.attach_eq_univ (s := S), Finset.prod_attach_eq_prod_dite]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [R,hi]

theorem iid_ae_all_labelled_subsets {ι U : Type*} [Fintype ι] [MeasurableSpace U]
    (μ : Measure U) [IsProbabilityMeasure μ] (P : (S : Finset ι) → (S → U) → Prop)
    (hP : ∀ S, ∀ᵐ x ∂Measure.pi (fun _ : S => μ), P S x) :
    ∀ᵐ ω ∂Measure.pi (fun _ : ι => μ), ∀ S : Finset ι, P S (fun i : S => ω i) := by
  classical
  rw [ae_all_iff]
  intro S
  have hmp : MeasurePreserving (fun ω : ι → U => fun i : S => ω i)
      (Measure.pi (fun _ : ι => μ)) (Measure.pi (fun _ : S => μ)) :=
    ⟨measurable_pi_iff.mpr fun i => measurable_pi_apply (i : ι), iid_map_labelled_subset μ S⟩
  exact hmp.quasiMeasurePreserving.tendsto_ae.eventually (hP S)

#print axioms iid_map_labelled_subset
#print axioms iid_ae_all_labelled_subsets
end GreavesSecondOrder
