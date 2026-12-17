import GreavesOneParameterLimit

/-! Empty packets are literally mass on one point rather than a
formal density standing for a missing coordinate. -/
noncomputable section
namespace GreavesMertens
open Set Finset Filter MeasureTheory
open scoped BigOperators Topology ENNReal NNReal
set_option maxHeartbeats 2500000

def zeroMarkCoord : (ℝ × (Fin 0 → ℝ)) ≃ᵐ ℝ where
  toEquiv := Equiv.prodUnique ℝ (Fin 0 → ℝ)
  measurable_toFun := measurable_fst
  measurable_invFun := measurable_id.prodMk measurable_const

theorem zero_tuple_support (A : Set (Fin 0 → ℝ)) (h : Fin.elim0 ∈ A) : A = Set.univ := by
  ext z; have he : z = Fin.elim0 := Subsingleton.elim _ _; simp [he,h]

theorem zero_tuple_no_support (A : Set (Fin 0 → ℝ)) (h : Fin.elim0 ∉ A) : A = ∅ := by
  ext z; have he : z = Fin.elim0 := Subsingleton.elim _ _; simp [he,h]

theorem zero_tuple_law_mass (S : Finset ℕ) (x : ℕ → ℝ) (w : Finset ℕ → ℝ) :
    (orderedPacketPositiveMeasure S x 0 w).mass = (w ∅).toNNReal := by
  rw [orderedPacketPositiveMeasure_mass]
  simp

theorem zero_tuple_reference_univ : orderedSmallReference 0 Set.univ = 1 := by
  unfold orderedSmallReference
  rw [← Set.pi_univ (Set.univ : Set (Fin 0)),Measure.pi_pi]
  exact Finset.prod_of_isEmpty _

theorem zeroMark_reference : (orderedCorrectionReference 0).map zeroMarkCoord = markPrimeReference := by
  change (markPrimeReference.prod (orderedSmallReference 0)).map Prod.fst = _
  rw [Measure.map_fst_prod,zero_tuple_reference_univ,one_smul]

def actualEmptyMarkAxis (D : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ)
    (c : Finset ℕ → ℝ) (σ : Bool) : FiniteMeasure ℝ :=
  finiteAtoms (largePrimes D S E) (largeParameter D)
    (fun q => (θ q).toNNReal*(signedWeight σ (packetCorrection c q ∅)).toNNReal)

theorem actualEmptyMarkAxis_eq (D : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ)
    (c : Finset ℕ → ℝ) (σ : Bool) :
    (actualCorrectionOrdered D S E θ c 0 σ).map zeroMarkCoord = actualEmptyMarkAxis D S E θ c σ := by
  classical
  let Y := largePrimes D S E
  let X := smallPrimes D S E
  apply Subtype.ext
  apply Measure.ext
  intro A hA
  change (((actualCorrectionOrdered D S E θ c 0 σ).map zeroMarkCoord : FiniteMeasure ℝ) : Measure ℝ) A =
    (actualEmptyMarkAxis D S E θ c σ : Measure ℝ) A
  rw [FiniteMeasure.map_apply' _ zeroMarkCoord.measurable.aemeasurable hA,actualCorrectionOrdered,
    FiniteMeasure.toMeasure_sum,Measure.coe_finsetSum,Finset.sum_apply,
    actualEmptyMarkAxis,finiteAtoms_apply _ _ _ hA]
  apply sum_congr rfl
  intro q hq
  let U := orderedPacketPositiveMeasure X (primePosition D) 0
    (fun T => packetWeight (odds θ) T*signedWeight σ (packetCorrection c q T))
  change (((θ q).toNNReal • U.map (fun z => (1-primePosition D q,z)) : FiniteMeasure _) :
    Measure _) (zeroMarkCoord ⁻¹' A) = _
  rw [FiniteMeasure.toMeasure_smul,Measure.smul_apply]
  have hmap : Measurable (fun z : Fin 0 → ℝ => (1-primePosition D q,z)) := measurable_const.prodMk measurable_id
  rw [FiniteMeasure.map_apply' U hmap.aemeasurable (zeroMarkCoord.measurable hA)]
  have hm : U.mass = (signedWeight σ (packetCorrection c q ∅)).toNNReal := by
    dsimp [U]; rw [zero_tuple_law_mass]
    simp [packetWeight]
  by_cases hh : largeParameter D q ∈ A
  · rw [Set.indicator_of_mem hh]
    have he : (fun (z : Fin 0 → ℝ) => (1-primePosition D q,z)) ⁻¹' (zeroMarkCoord ⁻¹' A) = Set.univ :=
      zero_tuple_support _ hh
    rw [he,← FiniteMeasure.ennreal_mass,hm]
    simp [ENNReal.smul_def]
  · rw [Set.indicator_of_notMem hh]
    have he : (fun (z : Fin 0 → ℝ) => (1-primePosition D q,z)) ⁻¹' (zeroMarkCoord ⁻¹' A) = ∅ :=
      zero_tuple_no_support _ hh
    rw [he,measure_empty,smul_zero]

theorem OrderedDefectLimits.actualEmptyMarkAxis_tendsto {s : ActualR36DefectSequence} (L : OrderedDefectLimits s)
    (σ : Bool) :
    Tendsto (fun j => actualEmptyMarkAxis (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j) (s.coefficients j) σ)
      L.V (𝓝 ((L.C 0 σ).map zeroMarkCoord)) := by
  have hc : Continuous zeroMarkCoord := continuous_fst
  exact ((FiniteMeasure.continuous_map hc).tendsto _ |>.comp (L.corr_tendsto 0 σ)).congr (fun j =>
    actualEmptyMarkAxis_eq (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j) (s.coefficients j) σ)

theorem OrderedDefectLimits.emptyMark_axis_density {s : ActualR36DefectSequence} (L : OrderedDefectLimits s)
    (σ : Bool) :
    ∀ᵐ b ∂markPrimeReference,
      (((L.C 0 σ).map zeroMarkCoord : Measure ℝ).rnDeriv markPrimeReference b).toReal =
        L.v σ b 0 Fin.elim0 := by
  have h := zeroMarkCoord.measurableEmbedding.rnDeriv_map (L.C 0 σ : Measure _)
    (orderedCorrectionReference 0)
  rw [zeroMark_reference] at h
  rw [← zeroMark_reference,zeroMarkCoord.measurableEmbedding.ae_map_iff]
  filter_upwards [h] with p hp
  rw [zeroMark_reference]
  change ((Measure.map zeroMarkCoord (L.C 0 σ : Measure _)).rnDeriv markPrimeReference p.1).toReal =
    ((L.C 0 σ : Measure _).rnDeriv (orderedCorrectionReference 0) (p.1,Fin.elim0)).toReal
  calc
    _ = ((L.C 0 σ : Measure _).rnDeriv (orderedCorrectionReference 0) p).toReal := congrArg ENNReal.toReal hp
    _ = _ := congrArg (fun z => ((L.C 0 σ : Measure _).rnDeriv (orderedCorrectionReference 0) z).toReal)
      (show p = (p.1,Fin.elim0) by exact Prod.ext rfl (Subsingleton.elim _ _))

theorem OrderedDefectLimits.emptySmall_mass_density {s : ActualR36DefectSequence} (L : OrderedDefectLimits s)
    (σ : Bool) : L.u σ 0 Fin.elim0 = ((L.U 0 σ).mass : ℝ) := by
  let μ := (L.U 0 σ : Measure (Fin 0 → ℝ))
  let ρ := orderedSmallReference 0
  have hconst : μ = 0 + ρ.withDensity (fun _ => ((L.U 0 σ).mass : ℝ≥0∞)) := by
    rw [zero_add,withDensity_const]
    apply Measure.ext
    intro A hA
    by_cases h : Fin.elim0 ∈ A
    · rw [zero_tuple_support A h,Measure.smul_apply,zero_tuple_reference_univ,
        smul_eq_mul,mul_one]
      exact FiniteMeasure.ennreal_mass.symm
    · rw [zero_tuple_no_support A h,measure_empty,measure_empty]
  have h := (Measure.eq_rnDeriv measurable_const Measure.MutuallySingular.zero_left
    hconst).symm
  have hh : ∃ z : Fin 0 → ℝ, μ.rnDeriv ρ z = ((L.U 0 σ).mass : ℝ≥0∞) := by
    haveI : NeZero ρ := ⟨fun hz => by
      have ht := zero_tuple_reference_univ
      change ρ Set.univ = 1 at ht
      rw [hz] at ht
      simp at ht⟩
    exact h.exists
  obtain ⟨z,hz⟩ := hh
  rw [show z = Fin.elim0 from Subsingleton.elim _ _] at hz
  have hh := congrArg ENNReal.toReal hz
  rw [ENNReal.coe_toReal] at hh
  exact hh

end GreavesMertens
#print axioms GreavesMertens.actualEmptyMarkAxis_eq
#print axioms GreavesMertens.OrderedDefectLimits.emptyMark_axis_density
#print axioms GreavesMertens.OrderedDefectLimits.emptySmall_mass_density
