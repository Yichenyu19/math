import GreavesDefectLimits

open MeasureTheory Filter Set Finset
open scoped Topology NNReal ENNReal
noncomputable section
namespace GreavesMertens

theorem positive_order_bound {k : ℕ} (hk : 2 ≤ k)
    (S : Finset ℕ) (x w : ℕ → ℝ) (c : Finset ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) :
    ((orderedPacketPositiveMeasure S x k (fun T =>
      packetWeight w T * signedWeight true (coefficientKernel c T))).mass : ℝ) ≤
      (k.factorial : ℝ) * positiveMultipacketMass S w c := by
  rw [orderedPacketPositiveMeasure_mass]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hpos (T : Finset ℕ) (hT : T ⊆ S) :
      0 ≤ packetWeight w T * posPart (coefficientKernel c T) :=
    mul_nonneg (Finset.prod_nonneg (fun p hp => hw p (hT hp))) (le_max_right _ _)
  have hsub : S.powersetCard k ⊆ S.powerset.filter (fun T => 2 ≤ T.card) := by
    intro T hT
    obtain ⟨ht,ht'⟩ := mem_powersetCard.mp hT
    exact mem_filter.mpr ⟨mem_powerset.mpr ht,ht'.symm ▸ hk⟩
  unfold positiveMultipacketMass
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun T hT _ => hpos T (mem_powerset.mp (mem_filter.mp hT).1)))
  apply Finset.sum_le_sum
  intro T hT
  exact (Real.coe_toNNReal _ (hpos T (mem_powersetCard.mp hT).1)).le

theorem negative_order_bound (k : ℕ)
    (S : Finset ℕ) (x w : ℕ → ℝ) (c : Finset ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) :
    ((orderedPacketPositiveMeasure S x k (fun T =>
      packetWeight w T * signedWeight false (c T))).mass : ℝ) ≤
      (k.factorial : ℝ) * ∑ T ∈ S.powerset, packetWeight w T * negPart (c T) := by
  rw [orderedPacketPositiveMeasure_mass]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hpos (T : Finset ℕ) (hT : T ⊆ S) :
      0 ≤ packetWeight w T * negPart (c T) :=
    mul_nonneg (Finset.prod_nonneg (fun p hp => hw p (hT hp))) (le_max_right _ _)
  have hsub : S.powersetCard k ⊆ S.powerset :=
    fun _ hT => mem_powerset.mpr (mem_powersetCard.mp hT).1
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun T hT _ => hpos T (mem_powerset.mp hT)))
  apply Finset.sum_le_sum
  intro T hT
  exact (Real.coe_toNNReal _ (hpos T (mem_powersetCard.mp hT).1)).le

theorem negative_correction_order_bound {D h B δ : ℝ} (S E : Finset ℕ)
    (θ : ℕ → ℝ) (c : Finset ℕ → ℝ) (hs : PrimeSignData D h B δ S E θ c) (k : ℕ) :
    ((actualCorrectionOrdered D S E θ c k false).mass : ℝ) ≤
      (k.factorial : ℝ) * negativeCorrectionMass (smallPrimes D S E)
        (largePrimes D S E) (odds θ) θ c := by
  let U := smallPrimes D S E
  let L := largePrimes D S E
  let A (q : ℕ) := orderedPacketPositiveMeasure U (primePosition D) k
    (fun T => packetWeight (odds θ) T * signedWeight false (packetCorrection c q T))
  let r (q : ℕ) (z : Fin k → ℝ) := (1-primePosition D q,z)
  have hθ (q : ℕ) (hq : q ∈ L) : 0 ≤ θ q :=
    (odds_nonneg_retained S E θ hs.prob q (mem_filter.mp hq).1).2
  have hw : ∀ p ∈ U, 0 ≤ odds θ p :=
    fun p hp => (odds_nonneg_retained S E θ hs.prob p (mem_filter.mp hp).1).1
  have hr (q : ℕ) : Measurable (r q) := measurable_const.prodMk measurable_id
  change ((∑ q ∈ L, (θ q).toNNReal • (A q).map (r q)).mass : ℝ) ≤ _
  rw [finiteMeasure_mass_sum,NNReal.coe_sum,negativeCorrectionMass,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q hq
  have hm₁ := FiniteMeasure.mass_map_le (μ:=A q) (hr q).aemeasurable
  have hm₂ : ((A q).mass : ℝ) ≤ (k.factorial : ℝ) *
      ∑ T ∈ U.powerset, packetWeight (odds θ) T * negPart (packetCorrection c q T) := by
    exact negative_order_bound k U (primePosition D) _ _ hw
  rw [mul_left_comm (k.factorial:ℝ)]
  simp only [FiniteMeasure.mass,FiniteMeasure.smul_apply,smul_eq_mul,NNReal.coe_mul,
    Real.coe_toNNReal _ (hθ q hq)]
  exact mul_le_mul_of_nonneg_left ((NNReal.coe_le_coe.mpr hm₁).trans hm₂) (hθ q hq)

theorem vanishing_measure_of_real_upper_bound {ι X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] [T2Space (FiniteMeasure X)] {V : Filter ι} [V.NeBot]
    {μ : ι → FiniteMeasure X} {M : FiniteMeasure X} (hM : Tendsto μ V (𝓝 M))
    {a : ι → ℝ} (ha : Tendsto a V (𝓝 0)) (hu : ∀ᶠ j in V, ((μ j).mass : ℝ) ≤ a j) :
    M = 0 := by
  apply tendsto_nhds_unique hM
  apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
  apply NNReal.tendsto_coe.mp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
    (Eventually.of_forall (fun j => (μ j).mass.property)) hu

theorem OrderedDefectLimits.losses {s : ActualR36DefectSequence} (L : OrderedDefectLimits s) :
    (∀ k : ℕ, 2 ≤ k → L.U k true = 0) ∧ (∀ k : ℕ, L.C k false = 0) := by
  obtain ⟨hC,hU⟩ := actual_greaves_sign_losses_tendsto_zero
    (fun j => (s.D j : ℝ)) defectVanishing defectCutoff defectVanishing s.deleted
    s.exceptions s.probabilities s.coefficients s.D_tendsto
    tendsto_defectVanishing tendsto_defectCutoff tendsto_defectVanishing
    (Eventually.of_forall fun j => (defectVanishing_bounds j).1)
    (Eventually.of_forall fun j => (s.normalized j).1)
  constructor
  · intro k hk
    have hu := ((hU.const_mul (k.factorial : ℝ)).mono_left L.refines)
    rw [mul_zero] at hu
    apply vanishing_measure_of_real_upper_bound (L.small_tendsto k true) hu
    exact Eventually.of_forall fun j => positive_order_bound hk _ _ _ _ fun p hp =>
      (odds_nonneg_retained _ _ _ (s.normalized j).1.prob p (mem_filter.mp hp).1).1
  · intro k
    have hc := (hC.const_mul (k.factorial : ℝ)).mono_left L.refines
    rw [mul_zero] at hc
    exact vanishing_measure_of_real_upper_bound (L.corr_tendsto k false) hc
      (Eventually.of_forall fun j => negative_correction_order_bound _ _ _ _ (s.normalized j).1 k)

#print axioms positive_order_bound
#print axioms negative_order_bound
#print axioms negative_correction_order_bound
#print axioms vanishing_measure_of_real_upper_bound
#print axioms OrderedDefectLimits.losses
end GreavesMertens
