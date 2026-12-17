import GreavesCutoffLaplace

open MeasureTheory Set Filter GreavesSecondOrder
open scoped BigOperators ENNReal
namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 850000
local instance (n : ℕ) : SigmaFinite (positiveBox n) := by unfold positiveBox; infer_instance
local instance (b : ℝ) : SigmaFinite (largeAxis b) := by unfold largeAxis; infer_instance

/-- No level hypothesis is built into this input. A level-one kernel can
ignore atoms above a strictly smaller threshold. -/
def ignoresLargeAE (K : GreavesQuadratic.Kernel) (b : ℝ) :=
  ∀ n, ∀ᵐ z ∂positiveBox n, K n z = kernelOnPacket K z (smallLabels b z)

theorem ignoresLargeAE_of_level {K : GreavesQuadratic.Kernel} {b : ℝ}
    (hLevel : GreavesQuadratic.positiveLevel K b) : ignoresLargeAE K b :=
  level_ignores_large_coordinates hLevel

lemma weighted_lintegral_piece_of_ignores {K : GreavesQuadratic.Kernel} {b : ℝ} (hb : 0 ≤ b)
    (hM : ∀ n, Measurable (K n)) (hIgnore : ignoresLargeAE K b)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (n : ℕ) (S : Finset (Fin n)) :
    (∫⁻ z in {z | smallLabels b z = S}, GreavesQuadratic.ennKernel K n z * tupleDensity n w z
      ∂positiveBox n) =
      (∫⁻ x, GreavesQuadratic.ennKernel K S.card x * tupleDensity S.card w x
        ∂GreavesSupport.tupleMeasure (cutoffAxis b) S.card) *
      (∫⁻ y, tupleDensity Sᶜ.card w y ∂GreavesSupport.tupleMeasure (largeAxis b) Sᶜ.card) := by
  let e := GreavesSupport.packetPartition S
  let f : (Fin S.card → ℝ) → ℝ≥0∞ :=
    fun x => GreavesQuadratic.ennKernel K S.card x * tupleDensity S.card w x
  let g := tupleDensity Sᶜ.card w
  have hMf : Measurable f := (hM _).ennreal_ofReal.mul (measurable_tupleDensity hw _)
  have hMg : Measurable g := measurable_tupleDensity hw _
  have hSet : MeasurableSet {z : Fin n → ℝ | smallLabels b z = S} := by
    have heq : {z : Fin n → ℝ | smallLabels b z = S} =
      e ⁻¹' ((cutoffTuple b S.card) ×ˢ (largeTuple b Sᶜ.card)) := by
      ext z; exact smallLabels_eq_iff_partition b S z
    rw [heq]
    exact e.measurable ((measurableSet_cutoffTuple b _).prod (measurableSet_largeTuple b _))
  have hG : Measurable (fun p : (Fin S.card → ℝ) × (Fin Sᶜ.card → ℝ) =>
      (cutoffTuple b S.card).indicator f p.1 * (largeTuple b Sᶜ.card).indicator g p.2) :=
    ((hMf.indicator (measurableSet_cutoffTuple b _)).comp measurable_fst).mul
      ((hMg.indicator (measurableSet_largeTuple b _)).comp measurable_snd)
  have heMP : MeasurePreserving e (positiveBox n) ((positiveBox S.card).prod (positiveBox Sᶜ.card)) :=
    GreavesSupport.packetPartition_preserves S positiveAxis
  rw [← restrict_cutoffTuple b S.card, ← restrict_largeTuple hb Sᶜ.card,
    ← lintegral_indicator (measurableSet_cutoffTuple b S.card),
    ← lintegral_indicator (measurableSet_largeTuple b Sᶜ.card),
    ← lintegral_prod_mul (hMf.indicator (measurableSet_cutoffTuple b _)).aemeasurable
      (hMg.indicator (measurableSet_largeTuple b _)).aemeasurable,
    ← heMP.lintegral_comp hG,
    ← lintegral_indicator hSet]
  apply lintegral_congr_ae
  filter_upwards [hIgnore n] with z hz
  by_cases hS : smallLabels b z = S
  · have hh := (smallLabels_eq_iff_partition b S z).mp hS
    rw [Set.indicator_of_mem (show z ∈ {z | smallLabels b z = S} from hS),
      Set.indicator_of_mem hh.1,Set.indicator_of_mem hh.2,tupleDensity_partition S z w]
    have hc : (GreavesSupport.packetPartition S z).1 = sortedPacket S z := by
      funext i
      exact GreavesSupport.packetPartition_first S z i
    unfold f g GreavesQuadratic.ennKernel
    rw [hz,hS]
    unfold kernelOnPacket
    rw [hc]
    ac_rfl
  · rw [Set.indicator_of_notMem (show z ∉ {z | smallLabels b z = S} from hS)]
    have hh : ¬ ((e z).1 ∈ cutoffTuple b S.card ∧ (e z).2 ∈ largeTuple b Sᶜ.card) :=
      fun hzS => hS ((smallLabels_eq_iff_partition b S z).mpr hzS)
    by_cases h₁ : (e z).1 ∈ cutoffTuple b S.card
    · rw [Set.indicator_of_notMem (fun h₂ => hh ⟨h₁,h₂⟩),mul_zero]
    · rw [Set.indicator_of_notMem h₁,zero_mul]

theorem weightedOrder_cutoff_split_of_ignores {K : GreavesQuadratic.Kernel} {b : ℝ} (hb : 0 ≤ b)
    (hM : ∀ n, Measurable (K n)) (hIgnore : ignoresLargeAE K b)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (n : ℕ) :
    weightedOrder positiveAxis w n (GreavesQuadratic.ennKernel K n) =
      ∑ k ∈ Finset.range (n+1),
        weightedOrder (cutoffAxis b) w k (GreavesQuadratic.ennKernel K k) *
        weightedOrder (largeAxis b) w (n-k) (fun _ => 1) := by
  let A (k : ℕ) := ∫⁻ x, GreavesQuadratic.ennKernel K k x * tupleDensity k w x
        ∂GreavesSupport.tupleMeasure (cutoffAxis b) k
  let B (j : ℕ) := ∫⁻ y, tupleDensity j w y ∂GreavesSupport.tupleMeasure (largeAxis b) j
  unfold weightedOrder
  have hF : Measurable (fun z : Fin n → ℝ => GreavesQuadratic.ennKernel K n z * tupleDensity n w z) :=
    (hM n).ennreal_ofReal.mul (measurable_tupleDensity hw n)
  rw [show (∫⁻ z, GreavesQuadratic.ennKernel K n z * tupleDensity n w z
      ∂GreavesSupport.tupleMeasure positiveAxis n) = _ from lintegral_split_labelPieces b hF]
  simp_rw [weighted_lintegral_piece_of_ignores hb hM hIgnore hw]
  have hf (S : Finset (Fin n)) :
      A S.card * B Sᶜ.card = A S.card * B (n-S.card) := by simp [Finset.card_compl]
  change (↑(n.factorial) : ℝ≥0∞)⁻¹ * (∑ S : Finset (Fin n), A S.card * B Sᶜ.card) = _
  simp_rw [hf]
  rw [sum_powerset_group_card_enn n (fun k => A k * B (n-k)),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [one_mul]
  change (n.factorial : ℝ≥0∞)⁻¹ * ((n.choose k : ℝ≥0∞) * (A k * B (n-k))) =
    ((k.factorial : ℝ≥0∞)⁻¹ * A k) * (((n-k).factorial : ℝ≥0∞)⁻¹ * B (n-k))
  rw [← mul_assoc, factorial_choose_normalization_enn (by
    have := Finset.mem_range.mp hk; omega)]
  ac_rfl

theorem weightedSpectrum_cutoff_split_of_ignores {K : GreavesQuadratic.Kernel} {b : ℝ} (hb : 0 ≤ b)
    (hM : ∀ n, Measurable (K n)) (hIgnore : ignoresLargeAE K b)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    weightedSpectrum positiveAxis w (GreavesQuadratic.ennKernel K) =
      weightedSpectrum (cutoffAxis b) w (GreavesQuadratic.ennKernel K) *
      weightedSpectrum (largeAxis b) w (fun _ _ => 1) := by
  let f (n : ℕ) := weightedOrder (cutoffAxis b) w n (GreavesQuadratic.ennKernel K n)
  let g (n : ℕ) := weightedOrder (largeAxis b) w n (fun _ => 1)
  unfold weightedSpectrum
  simp_rw [weightedOrder_cutoff_split_of_ignores hb hM hIgnore hw]
  change (∑' n : ℕ, ∑ k ∈ Finset.range (n+1), f k * g (n-k)) = (∑' k, f k) * (∑' j, g j)
  calc
    _ = ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2 := by
      simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun i j => f i * g j]
    _ = ∑' p : Σ n, (↥(Finset.antidiagonal n)), f p.2.val.1 * g p.2.val.2 := by
      rw [ENNReal.tsum_sigma (fun (n : ℕ) (p : ↥(Finset.antidiagonal n)) => f p.val.1 * g p.val.2)]
      congr with n
      rw [← Finset.sum_finset_coe,← tsum_fintype (L := .unconditional _)]; rfl
    _ = ∑' p : ℕ × ℕ, f p.1 * g p.2 :=
      (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq (fun p : ℕ × ℕ =>
        f p.1 * g p.2))
    _ = _ := by
      rw [ENNReal.tsum_prod (f := fun i j => f i * g j)]
      simp_rw [ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_mul_right]

theorem allLaplace_eq_cutoff_exp_of_ignores {K : GreavesQuadratic.Kernel} {b s : ℝ}
    (hb : 0 < b) (hs : 0 < s) (hm : ∀ n, Measurable (K n))
    (hIgnore : ignoresLargeAE K b) :
    allLaplace s K = ENNReal.ofReal (Real.exp (largeAtomIntegral b s)) * cutoffLaplace b s K := by
  unfold allLaplace cutoffLaplace
  rw [weightedSpectrum_cutoff_split_of_ignores hb.le hm hIgnore (measurable_laplaceWeight s),mul_comm]
  unfold weightedSpectrum weightedOrder
  simp only [one_mul]
  simp_rw [lintegral_tupleDensity_const (largeAxis b) (measurable_laplaceWeight s),largeAtom_ofReal hb hs]
  rw [poisson_enn_eq_exp (largeAtom_nonneg hb)]

theorem locally_finite_of_cutoffCost_and_ignores {K : GreavesQuadratic.Kernel} {b : ℝ} (hb : 0 < b)
    (hm : ∀ n, Measurable (K n)) (hIgnore : ignoresLargeAE K b)
    (hCost : cutoffCost b K < ∞) (L : ℝ) :
    allBandMass (Icc 0 L) (GreavesQuadratic.ennKernel K) undampedWeight < ∞ := by
  refine lt_of_le_of_lt (allBandMass_le_exponential_laplace (s := 1) zero_le_one K hm) ?_
  rw [allLaplace_eq_cutoff_exp_of_ignores hb zero_lt_one hm hIgnore]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((cutoffLaplace_le_cost zero_le_one K).trans_lt hCost))

#print axioms ignoresLargeAE_of_level
#print axioms weighted_lintegral_piece_of_ignores
#print axioms weightedOrder_cutoff_split_of_ignores
#print axioms weightedSpectrum_cutoff_split_of_ignores
#print axioms allLaplace_eq_cutoff_exp_of_ignores
#print axioms locally_finite_of_cutoffCost_and_ignores

end
end GreavesMarkedBudget
