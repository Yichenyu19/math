import GreavesCommonReferenceProducts
import GreavesOrderedLargeSign
import GreavesR36References

/-! Finite products with different base weights at each coordinate.
All signed comparisons can therefore use the same true reference. -/
noncomputable section
namespace GreavesMertens
open Set Finset Real Filter MeasureTheory TopologicalSpace
open scoped BigOperators Topology ENNReal NNReal
set_option maxHeartbeats 2300000

theorem finiteMeasure_pi_normalize_of_nonzero {I X : Type*} [Fintype I] [MeasurableSpace X] [Nonempty X]
    (μ : I → FiniteMeasure X) (hμ : ∀ i, μ i ≠ 0) :
    (FiniteMeasure.pi μ).normalize = ProbabilityMeasure.pi (fun i => (μ i).normalize) := by
  classical
  have hPi : FiniteMeasure.pi μ ≠ 0 := by
    apply (FiniteMeasure.mass_nonzero_iff _).mp
    rw [FiniteMeasure.mass_pi]
    exact prod_ne_zero_iff.mpr fun i _ => (FiniteMeasure.mass_nonzero_iff _).mpr (hμ i)
  apply Subtype.ext
  simp only [ProbabilityMeasure.val_eq_to_measure,ProbabilityMeasure.toMeasure_pi,
    FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ hPi,
    FiniteMeasure.toMeasure_normalize_eq_of_nonzero _ (hμ _)]
  symm
  apply Measure.pi_eq
  intro s hs
  simp only [Measure.smul_apply,smul_eq_mul,FiniteMeasure.toMeasure_pi,Measure.pi_pi,
    FiniteMeasure.mass_pi,ENNReal.smul_def,Finset.prod_mul_distrib]
  rw [← ENNReal.ofNNReal_finsetProd,← Finset.prod_inv_distrib]

theorem finiteMeasure_pi_tendsto_general {I X ι : Type*} [Fintype I]
    [MeasurableSpace X] [TopologicalSpace X] [SecondCountableTopology X] [PseudoMetrizableSpace X]
    [OpensMeasurableSpace X] [Nonempty X] {F : Filter ι}
    {μs : ι → I → FiniteMeasure X} {μ : I → FiniteMeasure X}
    (hμ : ∀ i, Tendsto (fun j => μs j i) F (𝓝 (μ i))) :
    Tendsto (fun j => FiniteMeasure.pi (μs j)) F (𝓝 (FiniteMeasure.pi μ)) := by
  classical
  have hm : Tendsto (fun j => (FiniteMeasure.pi (μs j)).mass) F (𝓝 (FiniteMeasure.pi μ).mass) := by
    simpa only [FiniteMeasure.mass_pi] using tendsto_finsetProd Finset.univ (fun i _ => (hμ i).mass)
  by_cases h : ∀ i, μ i ≠ 0
  · have hn : FiniteMeasure.pi μ ≠ 0 := by
      apply (FiniteMeasure.mass_nonzero_iff _).mp
      rw [FiniteMeasure.mass_pi]
      exact prod_ne_zero_iff.mpr (fun i _ => (FiniteMeasure.mass_nonzero_iff _).mpr (h i))
    apply (FiniteMeasure.tendsto_normalize_iff_tendsto hn).mp
    refine ⟨?_,hm⟩
    have hw := (ProbabilityMeasure.continuous_pi.tendsto (fun i => (μ i).normalize)).comp
      (tendsto_pi_nhds.mpr fun i => FiniteMeasure.tendsto_normalize_of_tendsto (hμ i) (h i))
    rw [finiteMeasure_pi_normalize_of_nonzero μ h]
    refine hw.congr' ?_
    have he : ∀ᶠ j in F, ∀ i, μs j i ≠ 0 := by
      rw [eventually_all]
      intro i
      exact ((hμ i).mass.eventually_ne ((FiniteMeasure.mass_nonzero_iff _).mpr (h i))).mono
        (fun j hj => (FiniteMeasure.mass_nonzero_iff _).mp hj)
    exact he.mono fun j hj => (finiteMeasure_pi_normalize_of_nonzero (μs j) hj).symm
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hz : FiniteMeasure.pi μ = 0 := by
      apply (FiniteMeasure.mass_zero_iff _).mp
      rw [FiniteMeasure.mass_pi]
      exact prod_eq_zero (mem_univ i) (by simp [hi])
    rw [hz] at hm ⊢
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa only [FiniteMeasure.zero_mass] using hm)

theorem finiteAtoms_indexed_pi {I P X : Type*} [Fintype I] [DecidableEq I]
    [Fintype P] [MeasurableSpace X] (loc : I → P → X) (w : I → P → ℝ≥0) :
    FiniteMeasure.pi (fun i => finiteAtoms Finset.univ (loc i) (w i)) =
      finiteAtoms (Finset.univ : Finset (I → P)) (fun z i => loc i (z i))
        (fun z => ∏ i,w i (z i)) := by
  classical
  apply Subtype.ext
  apply Measure.pi_eq
  intro s hs
  change (finiteAtoms Finset.univ (fun (z : I → P) i => loc i (z i))
      (fun z => ∏ i,w i (z i)) : Measure (I → X)) (Set.univ.pi s) =
        ∏ i, (finiteAtoms Finset.univ (loc i) (w i) : Measure X) (s i)
  rw [finiteAtoms_apply _ _ _ (MeasurableSet.univ_pi hs)]
  simp_rw [finiteAtoms_apply Finset.univ _ _ (hs _)]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro z _
  by_cases h : ∀ i, loc i (z i) ∈ s i
  · rw [Set.indicator_of_mem (by simpa [Set.mem_pi] using h)]
    simp_rw [Set.indicator_of_mem (h _),ENNReal.ofNNReal_finsetProd]
  · push Not at h
    obtain ⟨i,hi⟩ := h
    rw [Set.indicator_of_notMem (by intro h; exact hi (h i (Set.mem_univ i)))]
    symm
    exact prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)

theorem singleton_marked_weight_identity {I P : Type*} [Fintype I] [DecidableEq I]
    (w : I → P → ℝ≥0) (i : I) (F : P → ℝ) (positive : Bool) (z : I → P) :
    (∏ j, (if j = i then w j (z j)*(signedWeight positive (F (z j))).toNNReal
      else w j (z j))) =
      (∏ j,w j (z j))*(signedWeight positive (F (z i))).toNNReal := by
  let g (j : I) : ℝ≥0 := if j=i then (signedWeight positive (F (z i))).toNNReal else 1
  have hh : (∏ j, g j) = (signedWeight positive (F (z i))).toNNReal := by
    rw [prod_eq_single i]
    · simp [g]
    · intro j hj hji; simp [g,hji]
    · simp
  rw [← hh,← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  by_cases he : j=i <;> simp [g,he]

end GreavesMertens
#print axioms GreavesMertens.finiteMeasure_pi_tendsto_general
#print axioms GreavesMertens.finiteAtoms_indexed_pi
