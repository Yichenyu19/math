import GreavesRadialKernel
import GreavesSeedTransforms

open Filter MeasureTheory Set
open scoped BigOperators ENNReal
namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 700000
local instance (n : ℕ) : SigmaFinite (positiveBox n) := by unfold positiveBox; infer_instance

lemma radialOrder_seedDegree (ν : Measure ℝ) (n : ℕ) :
    radialOrder ν (fun _ _ => 1) n = GreavesSupport.seedDegree ν n := by
  unfold radialOrder GreavesSupport.seedDegree GreavesQuadratic.ennKernel
  simp only [ENNReal.ofReal_one,withDensity_const,one_smul]
  rfl

lemma dampedDensityTuple_eq {a : ℝ} (ha : 0 ≤ a) (n : ℕ) :
    (fun z : Fin n → ℝ =>
      tupleDensity n (fun t => ENNReal.ofReal (GreavesSupport.damp a t / t)) z) =ᵐ[positiveBox n]
      (fun z => dampedWeight a z * ∏ i, ENNReal.ofReal (z i)⁻¹) := by
  filter_upwards [positiveBox_ae n] with z hz
  unfold tupleDensity dampedWeight
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => keep_nonneg ha (hz i).le),
      ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  change ENNReal.ofReal (keep a (z i)/(z i)) =
    ENNReal.ofReal (keep a (z i)) * ENNReal.ofReal (z i)⁻¹
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (keep_nonneg ha (hz i).le)]

theorem radialOrder_dampedAxis_apply {a : ℝ} (ha : 0 ≤ a)
    {K : GreavesQuadratic.Kernel} (hM : ∀ n, Measurable (K n))
    {I : Set ℝ} (hI : MeasurableSet I) (n : ℕ) :
    radialOrder (GreavesSupport.dampedAxis a) K n I =
      bandOrder I n (GreavesQuadratic.ennKernel K n) (dampedWeight a) := by
  let w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (GreavesSupport.damp a t / t)
  have hw : Measurable w := by unfold w GreavesSupport.damp; fun_prop
  have hn : GreavesSupport.tupleMeasure (GreavesSupport.dampedAxis a) n =
      (positiveBox n).withDensity (tupleDensity n w) :=
    tupleMeasure_withDensity_const positiveAxis w hw n
  have hFn : Measurable (GreavesQuadratic.ennKernel K n) := (hM n).ennreal_ofReal
  rw [radialOrder_apply _ _ _ hI, hn, restrict_withDensity (measurable_total hI),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_tupleDensity hw n) hFn,
    bandOrder]
  apply congrArg (fun z : ℝ≥0∞ => (n.factorial : ℝ≥0∞)⁻¹ * z)
  have heq (z : Fin n → ℝ) :
      I.indicator (fun _ => (1:ℝ≥0∞)) (total z) *
          (GreavesQuadratic.ennKernel K n z * ∏ i, ENNReal.ofReal (z i)⁻¹) * dampedWeight a z =
        (total ⁻¹' I).indicator (fun z =>
          (GreavesQuadratic.ennKernel K n z * ∏ i, ENNReal.ofReal (z i)⁻¹) * dampedWeight a z) z := by
    by_cases hz : total z ∈ I
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (show z ∈ total ⁻¹' I from hz),one_mul]
    · rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem (show z ∉ total ⁻¹' I from hz),zero_mul,zero_mul]
  simp_rw [heq]
  rw [lintegral_indicator (measurable_total hI)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae (dampedDensityTuple_eq ha n)] with z hz
  change tupleDensity n w z = dampedWeight a z * ∏ i, ENNReal.ofReal (z i)⁻¹ at hz
  simp only [Pi.mul_apply,hz]
  ac_rfl

theorem radialParity_dampedAxis_even_apply {a : ℝ} (ha : 0 ≤ a)
    {K : GreavesQuadratic.Kernel} (hM : ∀ n, Measurable (K n))
    {I : Set ℝ} (hI : MeasurableSet I) :
    radialParity (GreavesSupport.dampedAxis a) K 0 I =
      evenBandMass I (GreavesQuadratic.ennKernel K) (fun _ => dampedWeight a) := by
  rw [radialParity,Measure.sum_apply _ hI]
  unfold evenBandMass
  apply tsum_congr
  intro n
  split_ifs
  · exact radialOrder_dampedAxis_apply ha hM hI n
  · simp

theorem radialParity_dampedAxis_odd_apply {a : ℝ} (ha : 0 ≤ a)
    {K : GreavesQuadratic.Kernel} (hM : ∀ n, Measurable (K n))
    {I : Set ℝ} (hI : MeasurableSet I) :
    radialParity (GreavesSupport.dampedAxis a) K 1 I =
      oddBandMass I (GreavesQuadratic.ennKernel K) (fun _ => dampedWeight a) := by
  rw [radialParity,Measure.sum_apply _ hI]
  unfold oddBandMass
  apply tsum_congr
  intro n
  split_ifs
  · exact radialOrder_dampedAxis_apply ha hM hI n
  · simp

lemma dampedWindow_as_restrict (a R : ℝ) :
    GreavesSupport.dampedWindow a R = (GreavesSupport.dampedAxis a).restrict (Iic R) := by
  unfold GreavesSupport.dampedWindow GreavesSupport.dampedAxis
  rw [restrict_withDensity measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  rw [show Iic R ∩ Ioi 0 = Ioc 0 R from by ext t; exact and_comm]

lemma dampedWindow_tuple_restrict_total (a R : ℝ) (n : ℕ) :
    (GreavesSupport.tupleMeasure (GreavesSupport.dampedWindow a R) n).restrict
      {z | total z ≤ R} =
        (GreavesSupport.tupleMeasure (GreavesSupport.dampedAxis a) n).restrict {z | total z ≤ R} := by
  have hn : GreavesSupport.tupleMeasure (GreavesSupport.dampedWindow a R) n =
      (GreavesSupport.tupleMeasure (GreavesSupport.dampedAxis a) n).restrict (cutoffTuple R n) := by
    simp_rw [dampedWindow_as_restrict a R]
    exact (Measure.restrict_pi_pi _ _).symm
  have hs : MeasurableSet {z : Fin n → ℝ | total z ≤ R} := measurableSet_le measurable_total measurable_const
  rw [hn,Measure.restrict_restrict hs]
  -- Outside the coordinate-window restriction, bounded total is impossible
  -- almost everywhere, because all coordinate values are positive.
  refine Measure.restrict_congr_set ?_
  have hAe : ∀ᵐ z ∂GreavesSupport.tupleMeasure (GreavesSupport.dampedAxis a) n, ∀ i, 0 ≤ z i := by
    rw [ae_all_iff]
    exact fun i => Measure.tendsto_eval_ae_ae (GreavesSupport.dampedAxis_nonnegative a)
  filter_upwards [hAe] with z hz
  apply propext
  change total z ≤ R ∧ z ∈ cutoffTuple R n ↔ total z ≤ R
  exact ⟨And.left,fun h => ⟨h,Set.mem_univ_pi.mpr
    (fun i => (coordinate_le_total hz i).trans h)⟩⟩

theorem radialOrder_dampedWindow_eq_on_bounded (a R : ℝ) (K : GreavesQuadratic.Kernel)
    (n : ℕ) {I : Set ℝ} (hI : MeasurableSet I) (hs : I ⊆ Iic R) :
    radialOrder (GreavesSupport.dampedWindow a R) K n I =
      radialOrder (GreavesSupport.dampedAxis a) K n I := by
  rw [radialOrder_apply _ _ _ hI,radialOrder_apply _ _ _ hI]
  have hSub : total ⁻¹' I ⊆ {z : Fin n → ℝ | total z ≤ R} := fun z hz => hs hz
  rw [← Measure.restrict_restrict_of_subset hSub, dampedWindow_tuple_restrict_total a R n,
    Measure.restrict_restrict_of_subset hSub]

theorem radialParity_dampedWindow_eq_on_bounded (a R : ℝ) (K : GreavesQuadratic.Kernel)
    (r : ℕ) {I : Set ℝ} (hI : MeasurableSet I) (hs : I ⊆ Iic R) :
    radialParity (GreavesSupport.dampedWindow a R) K r I =
      radialParity (GreavesSupport.dampedAxis a) K r I := by
  unfold radialParity
  simp only [Measure.sum_apply _ hI]
  apply tsum_congr
  intro n
  split_ifs
  · exact radialOrder_dampedWindow_eq_on_bounded a R K n hI hs
  · simp

#print axioms radialOrder_seedDegree
#print axioms dampedDensityTuple_eq
#print axioms radialOrder_dampedAxis_apply
#print axioms radialParity_dampedAxis_even_apply
#print axioms radialParity_dampedAxis_odd_apply
#print axioms dampedWindow_as_restrict
#print axioms dampedWindow_tuple_restrict_total
#print axioms radialOrder_dampedWindow_eq_on_bounded
#print axioms radialParity_dampedWindow_eq_on_bounded

end
end GreavesMarkedBudget
