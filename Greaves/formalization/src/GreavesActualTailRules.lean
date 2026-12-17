import GreavesGeneralSpectrumConstants
import GreavesCostNormalization
import GreavesRadialConv
import GreavesPalmLocalFinite

open Filter MeasureTheory Set GreavesMarkedBudget GreavesSupport
open scoped Topology ENNReal BigOperators
noncomputable section
namespace GreavesQuadratic

def actualDampedSeedSupportRule : Prop :=
  ∀ (F : Kernel) (b : ℝ), LocalPositive F b → ∀ (a R : ℝ), 0 ≤ a →
    let E := radialParity (dampedAxis a) F 0
    let O := radialParity (dampedAxis a) F 1
    (((E+O) ∗ seedParity (dampedAxis a) 0).restrict (Ioc b R) =
      ((E+O) ∗ seedParity (dampedAxis a) 1).restrict (Ioc b R)) ∧
    ((E ∗ seedFull (dampedAxis a)).restrict (Ioc b R) =
      (O ∗ seedFull (dampedAxis a)).restrict (Ioc b R))

local instance (ν : Measure ℝ) [SigmaFinite ν] (F : Kernel) (n : ℕ) :
    SFinite (radialOrder ν F n) := by unfold radialOrder; infer_instance

local instance (ν : Measure ℝ) [SigmaFinite ν] (F : Kernel) (r : ℕ) :
    SFinite (radialParity ν F r) := by
  unfold radialParity
  haveI (n : ℕ) : SFinite (if n%2 = r then radialOrder ν F n else 0) := by
    split_ifs <;> infer_instance
  infer_instance

lemma radialParity_damped_nonnegative (a : ℝ) (F : Kernel) (r : ℕ) :
    ∀ᵐ t ∂radialParity (dampedAxis a) F r, 0 ≤ t := by
  rw [radialParity, Measure.ae_sum_iff]
  intro n
  split_ifs
  · unfold radialOrder
    apply Filter.Eventually.filter_mono Measure.smul_absolutelyContinuous.ae_le
    rw [ae_map_iff measurable_total.aemeasurable (p := fun t : ℝ => 0 ≤ t)
      (measurableSet_le measurable_const measurable_id)]
    apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
    have hall : ∀ᵐ z ∂tupleMeasure (dampedAxis a) n, ∀ i, 0 ≤ z i :=
      ae_all_iff.mpr (fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually (dampedAxis_nonnegative a))
    filter_upwards [hall] with z hz
    exact Finset.sum_nonneg (fun i _ => hz i)
  · simp

lemma bandOrder_damped_le_undamped (I : Set ℝ) (a : ℝ) (ha : 0 ≤ a) (n : ℕ)
    (C : (Fin n → ℝ) → ℝ≥0∞) :
    bandOrder I n C (dampedWeight a) ≤ bandOrder I n C (undampedWeight n) := by
  unfold bandOrder undampedWeight
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [positiveBox_ae n] with z hz
  apply mul_le_mul_right
  unfold dampedWeight
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal
    (Finset.prod_le_one₀ (fun i _ => keep_nonneg ha (hz i).le) (fun i _ => keep_le_one _ _))

lemma radialParity_damped_locallyFinite (a : ℝ) (ha : 0 ≤ a) (F : Kernel)
    (b : ℝ) (hF : LocalPositive F b) (r : ℕ) (R : ℝ) :
    locallyFiniteBelow (radialParity (dampedAxis a) F r) R := by
  have he : radialParity (dampedAxis a) F r (Iic R) =
      radialParity (dampedAxis a) F r (Icc 0 R) := by
    apply measure_congr
    filter_upwards [radialParity_damped_nonnegative a F r] with t ht
    exact propext ⟨fun hz => ⟨ht,hz⟩,fun hz => hz.2⟩
  unfold locallyFiniteBelow
  rw [he, radialParity, Measure.sum_apply _ measurableSet_Icc]
  apply ne_of_lt ((ENNReal.tsum_le_tsum ?_).trans_lt (hF.finite R))
  intro n
  split_ifs
  · rw [radialOrder_dampedAxis_apply ha hF.measurable measurableSet_Icc n]
    exact bandOrder_damped_le_undamped _ a ha _ _
  · exact bot_le

def actualDampedCoeffA (F : Kernel) (a b : ℝ) : ℝ :=
  plusTailCoeff (radialParity (dampedAxis a) F 0 + radialParity (dampedAxis a) F 1) a b

def actualDampedCoeffB (F : Kernel) (a b : ℝ) : ℝ :=
  minusTailCoeff (radialParity (dampedAxis a) F 0) (radialParity (dampedAxis a) F 1) a b *
    Real.exp (-a*b)

lemma sumDiffProfile_shift_left_minus (a b A B t : ℝ) :
    sumDiffProfile a A (-B) t = baseExp a b A (B*Real.exp (-a*b)) (-1) t := by
  rw [sumDiffProfile_shift_left]
  unfold baseExp
  ring

theorem actualDampedProfiles_of_seedSupportRule (hS : actualDampedSeedSupportRule)
    (F : Kernel) (a b R : ℝ) (ha : 0 ≤ a) (hF : LocalPositive F b) :
    let A := actualDampedCoeffA F a b
    let B := actualDampedCoeffB F a b
    (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc b R),
      0 ≤ baseExp a b A B 1 t ∧ 0 ≤ baseExp a b A B (-1) t) ∧
    (∀ I, MeasurableSet I → I ⊆ Ioc b R →
      evenBandMass I (ennKernel F) (fun _ => dampedWeight a) =
        ∫⁻ t in I, ENNReal.ofReal (baseExp a b A B 1 t)) ∧
    (∀ I, MeasurableSet I → I ⊆ Ioc b R →
      oddBandMass I (ennKernel F) (fun _ => dampedWeight a) =
        ∫⁻ t in I, ENNReal.ofReal (baseExp a b A B (-1) t)) := by
  obtain ⟨h₁,h₂⟩ := hS F b hF a R ha
  have h := nonnegative_spectra_from_damped_seed_support (radialParity (dampedAxis a) F 0)
    (radialParity (dampedAxis a) F 1) a b R ha
    (radialParity_damped_nonnegative a F 0) (radialParity_damped_nonnegative a F 1)
    (radialParity_damped_locallyFinite a ha F b hF 0 R) (radialParity_damped_locallyFinite a ha F b hF 1 R)
    h₁ h₂
  obtain ⟨hn,he,ho⟩ := h
  have hE I hI hsub := (radialParity_dampedAxis_even_apply ha hF.measurable hI).symm.trans
    (he I hI hsub)
  have hO I hI hsub := (radialParity_dampedAxis_odd_apply ha hF.measurable hI).symm.trans
    (ho I hI hsub)
  simp only [actualDampedCoeffA, actualDampedCoeffB, letFun, ← sumDiffProfile_shift_left,
    ← sumDiffProfile_shift_left_minus]
  exact ⟨hn,hE,hO⟩

theorem commonTailRule_of_actualDampedSeedSupportRule (hS : actualDampedSeedSupportRule) :
    commonTailRule := by
  intro F b hb _ hF
  let A (n : ℕ) := actualDampedCoeffA F n b
  let B (n : ℕ) := actualDampedCoeffB F n b
  have hn (n : ℕ) := (actualDampedProfiles_of_seedSupportRule hS F n b (b+1)
    (Nat.cast_nonneg n) hF).1
  have he (n : ℕ) (I : Set ℝ) (hI : MeasurableSet I) (hs : I ⊆ Ioi b) (hbI : BddAbove I) :
      evenBandMass I (ennKernel F) (fun _ => dampedWeight (n : ℝ)) =
        ∫⁻ t in I, ENNReal.ofReal (baseExp (n : ℝ) b (A n) (B n) 1 t) := by
    obtain ⟨R,hR⟩ := hbI
    exact (actualDampedProfiles_of_seedSupportRule hS F n b R (Nat.cast_nonneg n) hF).2.1
      I hI (fun t ht => ⟨hs ht,hR ht⟩)
  have ho (n : ℕ) (I : Set ℝ) (hI : MeasurableSet I) (hs : I ⊆ Ioi b) (hbI : BddAbove I) :
      oddBandMass I (ennKernel F) (fun _ => dampedWeight (n : ℝ)) =
        ∫⁻ t in I, ENNReal.ofReal (baseExp (n : ℝ) b (A n) (B n) (-1) t) := by
    obtain ⟨R,hR⟩ := hbI
    exact (actualDampedProfiles_of_seedSupportRule hS F n b R (Nat.cast_nonneg n) hF).2.2
      I hI (fun t ht => ⟨hs ht,hR ht⟩)
  have hf : allBandMass (nearTail b) (ennKernel F) undampedWeight < ∞ :=
    (allBandMass_mono_set (show nearTail b ⊆ Icc 0 (b+1) from
      fun _ ht => ⟨hb.le.trans ht.1.le,ht.2⟩) _ _).trans_lt (hF.finite _)
  rw [allBandMass_eq_even_add_odd] at hf
  have hfs := ENNReal.add_ne_top.mp hf.ne
  obtain ⟨c,hc,ht⟩ := general_ordinary_spectrum_constants (ennKernel F)
    (fun n => (hF.measurable n).ennreal_ofReal) b A B hn he ho hfs.1 hfs.2
  exact ⟨c,hc,fun I R hI hs hR => ht I hI hs ⟨R,hR⟩⟩

theorem exponentialTailRule_of_actualDampedSeedSupportRule (hS : actualDampedSeedSupportRule) :
    exponentialTailRule := by
  intro F hF
  filter_upwards [eventually_ge_atTop (0:ℝ)] with a ha
  obtain ⟨hn,he,ho⟩ := actualDampedProfiles_of_seedSupportRule hS F a 1 2 ha hF
  let A := actualDampedCoeffA F a 1
  let B := actualDampedCoeffB F a 1
  have hE : baseExp a 1 A B 1 = evenExp a A B := by funext t; simp [baseExp,evenExp]
  have hO : baseExp a 1 A B (-1) = oddExp a A B := by
    funext t
    unfold baseExp oddExp
    ring
  refine ⟨A,B,?_,?_,?_⟩
  · rw [← hE, ← hO]
    exact ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioc_self hn
  · intro I hI hs
    rw [← hE]
    exact he I hI (hs.trans Ioo_subset_Ioc_self)
  · intro I hI hs
    rw [← hO]
    exact ho I hI (hs.trans Ioo_subset_Ioc_self)

#print axioms commonTailRule_of_actualDampedSeedSupportRule
#print axioms exponentialTailRule_of_actualDampedSeedSupportRule

end GreavesQuadratic
