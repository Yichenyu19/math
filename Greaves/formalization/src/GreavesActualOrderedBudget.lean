import GreavesActualOrderedLimits

open Set Finset Filter MeasureTheory
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace GreavesMertens

def normalizedOrderedMass {X : Type*} [MeasurableSpace X] (n : ℕ)
    (m : FiniteMeasure X) : ℝ := (m.mass : ℝ) / (n.factorial : ℝ)

lemma normalizedOrderedMass_nonneg {X : Type*} [MeasurableSpace X]
    (n : ℕ) (m : FiniteMeasure X) : 0 ≤ normalizedOrderedMass n m := by
  unfold normalizedOrderedMass
  positivity

private lemma real_mass_map_eq {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : FiniteMeasure X} {f : X → Y} (hf : Measurable f) :
    (μ.map f).mass = μ.mass := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass,
    FiniteMeasure.map_apply' _ hf.aemeasurable MeasurableSet.univ, preimage_univ]

lemma normalized_orderedPacket_mass (S : Finset ℕ) (x : ℕ → ℝ)
    (n : ℕ) (f : Finset ℕ → ℝ) (hf : ∀ T ∈ S.powersetCard n, 0 ≤ f T) :
    normalizedOrderedMass n (orderedPacketPositiveMeasure S x n f) =
      ∑ T ∈ S.powersetCard n, f T := by
  unfold normalizedOrderedMass
  rw [orderedPacketPositiveMeasure_mass]
  push_cast
  rw [Finset.sum_congr rfl (fun T hT => Real.coe_toNNReal (f T) (hf T hT))]
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

lemma signedWeight_add_false (x : ℝ) : signedWeight true x + signedWeight false x = |x| := by
  unfold signedWeight posPart negPart
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases h : 0 ≤ x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
  · have hn := le_of_not_ge h
    rw [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn),zero_add,abs_of_nonpos hn]

lemma normalized_actualSmallOrdered_mass_add {D h₀ B δ : ℝ} (S E : Finset ℕ)
    (θ : ℕ → ℝ) (c : Finset ℕ → ℝ) (hg : PrimeSignData D h₀ B δ S E θ c) (n : ℕ) :
    normalizedOrderedMass n (actualSmallOrdered D S E θ c n true) +
      normalizedOrderedMass n (actualSmallOrdered D S E θ c n false) =
    ∑ T ∈ (smallPrimes D S E).powersetCard n,
      packetWeight (odds θ) T * |coefficientKernel c T| := by
  let U := smallPrimes D S E
  have hw (T : Finset ℕ) (hT : T ∈ U.powersetCard n) :
      0 ≤ packetWeight (odds θ) T :=
    prod_nonneg (fun p hp => (odds_nonneg_retained S E θ hg.prob p
      ((mem_filter.mp ((mem_powersetCard.mp hT).1 hp)).1)).1)
  unfold actualSmallOrdered
  rw [normalized_orderedPacket_mass _ _ _ _
      (fun T hT => mul_nonneg (hw T hT) (signedWeight_bounds true _).1),
    normalized_orderedPacket_mass _ _ _ _
      (fun T hT => mul_nonneg (hw T hT) (signedWeight_bounds false _).1),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  rw [← mul_add, signedWeight_add_false]

lemma normalized_actualCorrectionOrdered_mass {D h₀ B δ : ℝ} (S E : Finset ℕ)
    (θ : ℕ → ℝ) (c : Finset ℕ → ℝ) (hg : PrimeSignData D h₀ B δ S E θ c)
    (n : ℕ) (σ : Bool) :
    normalizedOrderedMass n (actualCorrectionOrdered D S E θ c n σ) =
      ∑ q ∈ largePrimes D S E, θ q * ∑ T ∈ (smallPrimes D S E).powersetCard n,
        packetWeight (odds θ) T * signedWeight σ (packetCorrection c q T) := by
  let U := smallPrimes D S E
  have hw (T : Finset ℕ) (hT : T ∈ U.powersetCard n) :
      0 ≤ packetWeight (odds θ) T :=
    prod_nonneg (fun p hp => (odds_nonneg_retained S E θ hg.prob p
      ((mem_filter.mp ((mem_powersetCard.mp hT).1 hp)).1)).1)
  unfold normalizedOrderedMass actualCorrectionOrdered
  rw [finiteMeasure_mass_sum]
  push_cast
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro q hq
  have hθ : 0 ≤ θ q := (odds_nonneg_retained S E θ hg.prob q (mem_filter.mp hq).1).2
  have hmass := real_mass_map_eq
    (μ := orderedPacketPositiveMeasure U (primePosition D) n
      (fun T => packetWeight (odds θ) T * signedWeight σ (packetCorrection c q T)))
    (measurable_const.prodMk measurable_id : Measurable (fun z : Fin n → ℝ => (1-primePosition D q,z)))
  have hsmul (r : ℝ≥0) (m : FiniteMeasure (ℝ × (Fin n → ℝ))) :
      (r • m).mass = r * m.mass := by
    change (r • m) univ = r * m univ
    rw [FiniteMeasure.smul_apply]
    rfl
  rw [hsmul, hmass, NNReal.coe_mul, Real.coe_toNNReal _ hθ, mul_div_assoc]
  congr 1
  exact normalized_orderedPacket_mass _ _ _ _
    (fun T hT => mul_nonneg (hw T hT) (signedWeight_bounds σ _).1)

lemma sum_packet_card_prefix_le (U : Finset ℕ) (f : Finset ℕ → ℝ)
    (hf : ∀ T ∈ U.powerset, 0 ≤ f T) (N : ℕ) :
    (∑ n ∈ range N, ∑ T ∈ U.powersetCard n, f T) ≤ ∑ T ∈ U.powerset, f T := by
  let L := max N (U.card+1)
  have hL : ∀ T ∈ U.powerset, T.card ∈ range L := by
    intro T hT
    have hc := Finset.card_le_card (mem_powerset.mp hT)
    exact mem_range.mpr (hc.trans_lt (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)))
  have hfib (n : ℕ) :
      U.powersetCard n = U.powerset.filter (fun T => T.card = n) := powersetCard_eq_filter
  calc
    _ ≤ ∑ n ∈ range L, ∑ T ∈ U.powersetCard n, f T :=
      sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (le_max_left _ _))
        (fun n _ _ => sum_nonneg (fun T hT => hf T (mem_powerset.mpr (mem_powersetCard.mp hT).1)))
    _ = _ := by simp_rw [hfib]; exact sum_fiberwise_of_maps_to hL f

/-- All four positive measures use a single normalized variation budget,
with each ordered packet counted exactly once after factorial division. -/
theorem actual_ordered_variation_prefix_le {D h₀ B δ : ℝ} (S E : Finset ℕ)
    (θ : ℕ → ℝ) (c : Finset ℕ → ℝ) (hg : PrimeSignData D h₀ B δ S E θ c) (N : ℕ) :
    (∑ n ∈ range N,
      ((normalizedOrderedMass n (actualSmallOrdered D S E θ c n true) +
        normalizedOrderedMass n (actualSmallOrdered D S E θ c n false)) +
      (normalizedOrderedMass n (actualCorrectionOrdered D S E θ c n true) +
        normalizedOrderedMass n (actualCorrectionOrdered D S E θ c n false)))) ≤
      packetNorm (smallPrimes D S E) (odds θ) (coefficientKernel c) +
        correctionNorm (smallPrimes D S E) (largePrimes D S E) (odds θ) θ c := by
  let U := smallPrimes D S E
  let L := largePrimes D S E
  have hw (T : Finset ℕ) (hT : T ∈ U.powerset) : 0 ≤ packetWeight (odds θ) T :=
    prod_nonneg (fun p hp => (odds_nonneg_retained S E θ hg.prob p
      ((mem_filter.mp ((mem_powerset.mp hT) hp)).1)).1)
  have hC (n : ℕ) :
      normalizedOrderedMass n (actualCorrectionOrdered D S E θ c n true) +
        normalizedOrderedMass n (actualCorrectionOrdered D S E θ c n false) =
      ∑ q ∈ L, θ q * ∑ T ∈ U.powersetCard n,
        packetWeight (odds θ) T * |packetCorrection c q T| := by
    rw [normalized_actualCorrectionOrdered_mass S E θ c hg n true,
      normalized_actualCorrectionOrdered_mass S E θ c hg n false,← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    rw [← mul_add, ← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro T _
    rw [← mul_add,signedWeight_add_false]
  simp only [normalized_actualSmallOrdered_mass_add S E θ c hg, hC]
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · exact sum_packet_card_prefix_le U _ (fun T hT => mul_nonneg (hw T hT) (abs_nonneg _)) N
  · unfold correctionNorm
    rw [sum_comm]
    apply sum_le_sum
    intro q hq
    rw [← mul_sum]
    have hθ : 0 ≤ θ q := (odds_nonneg_retained S E θ hg.prob q (mem_filter.mp hq).1).2
    exact mul_le_mul_of_nonneg_left
      (sum_packet_card_prefix_le U _ (fun T hT => mul_nonneg (hw T hT) (abs_nonneg _)) N) hθ

#print axioms actual_ordered_variation_prefix_le

end GreavesMertens

#print axioms GreavesMertens.real_mass_map_eq
