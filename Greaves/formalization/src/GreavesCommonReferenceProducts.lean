import GreavesWindowCollisionMass
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-! Weak convergence and common reference products in the window.
Every subset lift uses the very same full product reference, including
in cases where the limiting background mass is zero. -/

open Set Filter Finset MeasureTheory TopologicalSpace
open scoped Topology NNReal ENNReal BigOperators

namespace GreavesMertens

theorem finiteMeasure_pi_const_normalize {I X : Type*} [Fintype I] [MeasurableSpace X]
    [Nonempty X] (μ : FiniteMeasure X) (hμ : μ ≠ 0) :
    (FiniteMeasure.pi (fun _ : I => μ)).normalize =
      ProbabilityMeasure.pi (fun _ : I => μ.normalize) := by
  classical
  have hPi : (FiniteMeasure.pi (fun _ : I => μ)) ≠ 0 := by
    apply (FiniteMeasure.mass_nonzero_iff _).mp
    simp only [FiniteMeasure.mass_pi,Finset.prod_const,Finset.card_univ]
    exact pow_ne_zero _ ((FiniteMeasure.mass_nonzero_iff _).mpr hμ)
  apply Subtype.ext
  simp only [ProbabilityMeasure.val_eq_to_measure,ProbabilityMeasure.toMeasure_pi,
    FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hμ,
    FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hPi]
  symm
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply,FiniteMeasure.toMeasure_pi,Measure.pi_pi,FiniteMeasure.mass_pi,
    Finset.prod_const,Finset.card_univ,Finset.prod_mul_distrib]
  simp only [ENNReal.smul_def,smul_eq_mul,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,ENNReal.coe_pow,inv_pow]
  rw [← ENNReal.coe_pow,← inv_pow]

theorem finiteMeasure_pi_const_tendsto {I X ι : Type*} [Fintype I]
    [MeasurableSpace X] [TopologicalSpace X] [SecondCountableTopology X] [PseudoMetrizableSpace X]
    [OpensMeasurableSpace X] [Nonempty X] {F : Filter ι}
    {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X} (hμ : Tendsto μs F (𝓝 μ)) :
    Tendsto (fun j => FiniteMeasure.pi (fun _ : I => μs j)) F
      (𝓝 (FiniteMeasure.pi (fun _ : I => μ))) := by
  have hm : Tendsto (fun j => (FiniteMeasure.pi (fun _ : I => μs j)).mass)
      F (𝓝 (FiniteMeasure.pi (fun _ : I => μ)).mass) := by
    simpa only [FiniteMeasure.mass_pi,Finset.prod_const,Finset.card_univ] using hμ.mass.pow (Fintype.card I)
  by_cases hI : IsEmpty I
  · letI := hI
    have he (j : ι) : FiniteMeasure.pi (fun _ : I => μs j) = FiniteMeasure.pi (fun _ : I => μ) :=
      congrArg FiniteMeasure.pi (funext fun i => isEmptyElim i)
    exact tendsto_const_nhds.congr fun j => (he j).symm
  · have hI' : Nonempty I := not_isEmpty_iff.mp hI
    by_cases h : μ = 0
    · have hz : FiniteMeasure.pi (fun _ : I => μ) = 0 := by
        apply (FiniteMeasure.mass_zero_iff _).mp
        simp only [h,FiniteMeasure.mass_pi,FiniteMeasure.zero_mass,Finset.prod_const,Finset.card_univ]
        exact zero_pow (Fintype.card_ne_zero)
      rw [hz] at hm ⊢
      exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa only [FiniteMeasure.zero_mass] using hm)
    · have hz : (FiniteMeasure.pi (fun _ : I => μ)) ≠ 0 := by
        apply (FiniteMeasure.mass_nonzero_iff _).mp
        simp only [FiniteMeasure.mass_pi,Finset.prod_const,Finset.card_univ]
        exact pow_ne_zero _ ((FiniteMeasure.mass_nonzero_iff _).mpr h)
      apply (FiniteMeasure.tendsto_normalize_iff_tendsto hz).mp
      refine ⟨?_,hm⟩
      have hp := (ProbabilityMeasure.continuous_pi.tendsto (fun _ : I => μ.normalize)).comp
        (tendsto_pi_nhds.mpr (fun (_ : I) => FiniteMeasure.tendsto_normalize_of_tendsto hμ h))
      rw [finiteMeasure_pi_const_normalize μ h]
      refine hp.congr' ?_
      filter_upwards [hμ.mass.eventually_ne ((FiniteMeasure.mass_nonzero_iff _).mpr h)] with j hj
      exact (finiteMeasure_pi_const_normalize (μs j) ((FiniteMeasure.mass_nonzero_iff _).mp hj)).symm

noncomputable def oneAtomLaw {P X : Type*} [Fintype P] [MeasurableSpace X] (x : P → X) (w : P → ℝ≥0) :
    FiniteMeasure X :=
  finiteAtoms Finset.univ x w

theorem freeTupleAtoms_eq_pi {I P X : Type*} [Fintype I] [DecidableEq I] [Fintype P]
    [MeasurableSpace X] (T : Finset I) (x : P → X) (v : P → ℝ≥0) :
    freeTupleAtoms x v T = FiniteMeasure.pi (fun _ : Remaining T => oneAtomLaw x v) := by
  classical
  apply Subtype.ext
  symm
  apply Measure.pi_eq
  intro s hs
  change (finiteAtoms Finset.univ (fun (z : Remaining T → P) => x ∘ z)
      (tupleProductWeight v) : Measure (Remaining T → X)) (Set.univ.pi s) =
        ∏ i, (finiteAtoms Finset.univ x v : Measure X) (s i)
  rw [finiteAtoms_apply _ _ _ (MeasurableSet.univ_pi hs)]
  have hh (i : Remaining T) := finiteAtoms_apply Finset.univ x v (hs i)
  simp_rw [hh]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : ∀ i, x (z i) ∈ s i
  · rw [Set.indicator_of_mem (by simp [Set.mem_pi,h])]
    simp_rw [Set.indicator_of_mem (h _),tupleProductWeight,ENNReal.coe_finsetProd]
  · push_neg at h
    obtain ⟨i,hi⟩ := h
    rw [Set.indicator_of_notMem (by
      intro hz
      exact hi (hz i (Set.mem_univ _)))]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Set.indicator_of_notMem hi _

theorem subsetMerge_continuous {I X : Type*} [DecidableEq I] [MeasurableSpace X] [TopologicalSpace X]
    (T : Finset I) : Continuous (subsetMerge (X:=X) T) :=
  (Homeomorph.piEquivPiSubtypeProd (fun i => i ∈ T) (fun _ : I => X)).symm.continuous

theorem reference_subsetMerge_eq {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    (T : Finset I) (ρ : FiniteMeasure X) :
    (packetLift (subsetMerge T) (FiniteMeasure.pi (fun _ : T => ρ))
       (FiniteMeasure.pi (fun _ : Remaining T => ρ)) : Measure (I → X)) =
      Measure.pi (fun _ : I => (ρ : Measure X)) := by
  rw [packetLift_toMeasure]
  simp only [FiniteMeasure.toMeasure_pi,subsetMerge]
  have h := (measurePreserving_piEquivPiSubtypeProd (fun _ : I => (ρ : Measure X)) (fun i => i ∈ T)).symm.map_eq
  convert h using 2 <;> congr <;> exact Subsingleton.elim _ _

#print axioms finiteMeasure_pi_const_tendsto
#print axioms freeTupleAtoms_eq_pi
#print axioms reference_subsetMerge_eq
end GreavesMertens
