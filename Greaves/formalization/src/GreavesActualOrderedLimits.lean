import GreavesOrderedPacketMeasure

/-!
Both positive and negative pieces of every actual R36 packet
cardinality are globally bounded on a closed cube. A single
ultrafilter extracts all small and correction measures; interior
windows are used for tests, not for unrelated extraction limits.
-/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Topology ENNReal NNReal

namespace GreavesMertens

noncomputable def signedWeight (positive : Bool) (x : ℝ) : ℝ :=
  if positive then posPart x else negPart x

theorem signedWeight_bounds (positive : Bool) (x : ℝ) :
    0 ≤ signedWeight positive x ∧ signedWeight positive x ≤ |x| := by
  unfold signedWeight posPart negPart
  split_ifs
  · exact ⟨le_max_right _ _,max_le (le_abs_self _) (abs_nonneg _)⟩
  · exact ⟨le_max_right _ _,max_le (neg_le_abs _) (abs_nonneg _)⟩

def closedPacketCube (k : ℕ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc 0 (1/2))

theorem closedPacketCube_compact (k : ℕ) : IsCompact (closedPacketCube k) :=
  by
    have h := isCompact_pi_infinite
      (fun _ : Fin k => (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) (1/2))))
    have he : closedPacketCube k = {x : Fin k → ℝ | ∀ i, x i ∈ Set.Icc 0 (1/2)} := by
      ext x
      simp only [closedPacketCube,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_setOf_eq]
    rw [he]
    exact h

theorem closedPacketCube_measurable (k : ℕ) : MeasurableSet (closedPacketCube k) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)

noncomputable def actualSmallOrdered (D : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ)
    (c : Finset ℕ → ℝ) (k : ℕ) (positive : Bool) : FiniteMeasure (Fin k → ℝ) :=
  orderedPacketPositiveMeasure (smallPrimes D S E) (primePosition D) k
    (fun T => packetWeight (odds θ) T*signedWeight positive (coefficientKernel c T))

noncomputable def actualCorrectionOrdered (D : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ)
    (c : Finset ℕ → ℝ) (k : ℕ) (positive : Bool) : FiniteMeasure (ℝ × (Fin k → ℝ)) :=
  ∑ q ∈ largePrimes D S E, (θ q).toNNReal •
    ((orderedPacketPositiveMeasure (smallPrimes D S E) (primePosition D) k
      (fun T => packetWeight (odds θ) T*signedWeight positive (packetCorrection c q T))).map
      (fun z => (1-primePosition D q,z)))

private theorem orderedPacket_mass_le_real (S : Finset ℕ) (x w : ℕ → ℝ) (k : ℕ) (positive : Bool)
    (F : Finset ℕ → ℝ) (hw : ∀ p ∈ S, 0 ≤ w p) :
    ((orderedPacketPositiveMeasure S x k (fun T => packetWeight w T*signedWeight positive (F T))).mass : ℝ) ≤
      (k.factorial : ℝ)*packetNorm S w F := by
  rw [orderedPacketPositiveMeasure_mass]
  push_cast
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold packetNorm
  have hsub : S.powersetCard k ⊆ S.powerset := fun T hT =>
    Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun T hT _ => mul_nonneg (Finset.prod_nonneg (fun p hp => hw p ((Finset.mem_powerset.mp hT) hp))) (abs_nonneg _)))
  apply Finset.sum_le_sum
  intro T hT
  have hwt : 0 ≤ packetWeight w T :=
    Finset.prod_nonneg fun p hp => hw p ((Finset.mem_powersetCard.mp hT).1 hp)
  rw [Real.coe_toNNReal _ (mul_nonneg hwt (signedWeight_bounds positive (F T)).1)]
  exact mul_le_mul_of_nonneg_left (signedWeight_bounds positive (F T)).2 hwt

theorem actual_ordered_small_bounds {D h₀ B δ : ℝ} (hD : 1 < D) (S E : Finset ℕ)
    (θ : ℕ → ℝ) (c : Finset ℕ → ℝ) (h : PrimeSignData D h₀ B δ S E θ c)
    (k : ℕ) (positive : Bool) :
    (actualSmallOrdered D S E θ c k positive).mass ≤ (k.factorial : ℝ≥0) ∧
    actualSmallOrdered D S E θ c k positive (closedPacketCube k)ᶜ = 0 := by
  constructor
  · apply NNReal.coe_le_coe.mp
    push_cast
    have hw : ∀ p ∈ smallPrimes D S E, 0 ≤ odds θ p :=
      fun p hp => (odds_nonneg_retained S E θ h.prob p (Finset.mem_filter.mp hp).1).1
    exact (orderedPacket_mass_le_real _ _ _ k positive (coefficientKernel c) hw).trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h.norm_U (Nat.cast_nonneg k.factorial : (0:ℝ) ≤ _))
  · exact orderedPacketPositiveMeasure_supported _ _ _ _ 0 (1/2) (fun p hp =>
      ⟨(position_retained_bounds hD S E (Finset.mem_filter.mp hp).1).1,(Finset.mem_filter.mp hp).2⟩)

theorem actual_ordered_correction_bounds {D h₀ B δ : ℝ} (hD : 1 < D) (S E : Finset ℕ)
    (θ : ℕ → ℝ) (c : Finset ℕ → ℝ) (h : PrimeSignData D h₀ B δ S E θ c)
    (k : ℕ) (positive : Bool) :
    (actualCorrectionOrdered D S E θ c k positive).mass ≤ (k.factorial : ℝ≥0) ∧
    actualCorrectionOrdered D S E θ c k positive ((Set.Icc 0 (1/2)) ×ˢ closedPacketCube k)ᶜ = 0 := by
  let U := smallPrimes D S E
  let L := largePrimes D S E
  let X := Fin k → ℝ
  let A (q : ℕ) := orderedPacketPositiveMeasure U (primePosition D) k
    (fun T => packetWeight (odds θ) T*signedWeight positive (packetCorrection c q T))
  let r (q : ℕ) (z : X) := (1-primePosition D q,z)
  change (∑ q ∈ L, (θ q).toNNReal • (A q).map (r q)).mass ≤ (k.factorial : ℝ≥0) ∧
    (∑ q ∈ L, (θ q).toNNReal • (A q).map (r q)) ((Set.Icc 0 (1/2)) ×ˢ closedPacketCube k)ᶜ = 0
  have hθ (q : ℕ) (hq : q ∈ L) : 0 ≤ θ q :=
    (odds_nonneg_retained S E θ h.prob q (Finset.mem_filter.mp hq).1).2
  have hw : ∀ p ∈ U, 0 ≤ odds θ p :=
    fun p hp => (odds_nonneg_retained S E θ h.prob p (Finset.mem_filter.mp hp).1).1
  have hr (q : ℕ) : Measurable (r q) := measurable_const.prodMk measurable_id
  constructor
  · rw [finiteMeasure_mass_sum]
    apply NNReal.coe_le_coe.mp
    push_cast
    calc
      _ ≤ ∑ q ∈ L, θ q*((k.factorial:ℝ)*packetNorm U (odds θ) (packetCorrection c q)) := by
        apply Finset.sum_le_sum
        intro q hq
        have hm₁ := FiniteMeasure.mass_map_le (μ:=A q) (hr q).aemeasurable
        have hm₂ := orderedPacket_mass_le_real U (primePosition D) (odds θ) k positive (packetCorrection c q) hw
        simp only [FiniteMeasure.mass,FiniteMeasure.smul_apply,smul_eq_mul,NNReal.coe_mul,Real.coe_toNNReal _ (hθ q hq)]
        exact mul_le_mul_of_nonneg_left ((NNReal.coe_le_coe.mpr hm₁).trans hm₂) (hθ q hq)
      _ = (k.factorial:ℝ)*correctionNorm U L (odds θ) θ c := by
        unfold correctionNorm
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q _
        ring
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left h.norm_C (Nat.cast_nonneg k.factorial : (0:ℝ) ≤ _)
  · let K := ((Set.Icc 0 (1/2)) ×ˢ closedPacketCube k : Set (ℝ × X))
    have hK : MeasurableSet K := measurableSet_Icc.prod (closedPacketCube_measurable k)
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,FiniteMeasure.toMeasure_sum,Measure.coe_finsetSum,
      Finset.sum_apply,ENNReal.coe_zero]
    apply Finset.sum_eq_zero
    intro q hq
    have hqR := (Finset.mem_filter.mp hq).1
    have hqL := (Finset.mem_filter.mp hq).2
    have hb : 1-primePosition D q ∈ Set.Icc 0 (1/2) :=
      ⟨by linarith only [(position_retained_bounds hD S E hqR).2],by linarith only [hqL]⟩
    have hpre : r q ⁻¹' Kᶜ = (closedPacketCube k)ᶜ := by
      ext z
      change ¬ ((1-primePosition D q) ∈ Set.Icc 0 (1/2) ∧ z ∈ closedPacketCube k) ↔ _
      simp only [hb,true_and,Set.mem_compl_iff]
    have hs : A q (closedPacketCube k)ᶜ = 0 :=
      orderedPacketPositiveMeasure_supported _ _ _ _ 0 (1/2) (fun p hp =>
        ⟨(position_retained_bounds hD S E (Finset.mem_filter.mp hp).1).1,(Finset.mem_filter.mp hp).2⟩)
    rw [FiniteMeasure.toMeasure_smul,Measure.smul_apply,FiniteMeasure.map_apply' _ (hr q).aemeasurable hK.compl,
      hpre,← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,hs,ENNReal.coe_zero,smul_zero]

/-- All ordered cardinalities and both sign components of the two
real kernel families converge along a *single* refinement. Limits
are extracted on whole closed cubes, so no equality of weak limits
under arbitrary sharp window restriction is being assumed. -/
theorem actual_all_signed_packet_limits {ι : Type*} {F : Filter ι} [F.NeBot]
    (D h₀ B δ : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ) (c : ι → Finset ℕ → ℝ)
    (hD : Tendsto D F atTop)
    (hg : ∀ᶠ j in F, PrimeSignData (D j) (h₀ j) (B j) (δ j) (S j) (E j) (θ j) (c j)) :
    ∃ V : Ultrafilter ι, (V : Filter ι) ≤ F ∧
      (∃ smallLim : ∀ k : ℕ, Bool → FiniteMeasure (Fin k → ℝ),
       ∀ k σ, (smallLim k σ).mass ≤ (k.factorial:ℝ≥0) ∧ smallLim k σ (closedPacketCube k)ᶜ = 0 ∧
        Tendsto (fun j => actualSmallOrdered (D j) (S j) (E j) (θ j) (c j) k σ) V (𝓝 (smallLim k σ))) ∧
      (∃ corrLim : ∀ k : ℕ, Bool → FiniteMeasure (ℝ × (Fin k → ℝ)),
       ∀ k σ, (corrLim k σ).mass ≤ (k.factorial:ℝ≥0) ∧
        corrLim k σ (Set.Icc 0 (1/2) ×ˢ closedPacketCube k)ᶜ = 0 ∧
        Tendsto (fun j => actualCorrectionOrdered (D j) (S j) (E j) (θ j) (c j) k σ) V (𝓝 (corrLim k σ))) := by
  classical
  obtain ⟨V,hV⟩ := Filter.exists_ultrafilter_le F
  refine ⟨V,hV,?_,?_⟩
  · have hh k σ := finite_measure_limit_on_compact V
      (fun j => actualSmallOrdered (D j) (S j) (E j) (θ j) (c j) k σ) (k.factorial:ℝ≥0)
      (closedPacketCube_compact k) ((by
        filter_upwards [hg,hD.eventually (eventually_gt_atTop (1:ℝ))] with j hj hjD
        exact actual_ordered_small_bounds hjD (S j) (E j) (θ j) (c j) hj k σ : ∀ᶠ j in F, _).filter_mono hV)
    choose smallLim hsmall using hh
    exact ⟨smallLim,hsmall⟩
  · have hh k σ := finite_measure_limit_on_compact V
      (fun j => actualCorrectionOrdered (D j) (S j) (E j) (θ j) (c j) k σ) (k.factorial:ℝ≥0)
      (isCompact_Icc.prod (closedPacketCube_compact k)) ((by
        filter_upwards [hg,hD.eventually (eventually_gt_atTop (1:ℝ))] with j hj hjD
        exact actual_ordered_correction_bounds hjD (S j) (E j) (θ j) (c j) hj k σ : ∀ᶠ j in F, _).filter_mono hV)
    choose corrLim hcorr using hh
    exact ⟨corrLim,hcorr⟩

#print axioms actual_ordered_small_bounds
#print axioms actual_ordered_correction_bounds
#print axioms actual_all_signed_packet_limits
end GreavesMertens

#print axioms GreavesMertens.orderedPacket_mass_le_real
