import GreavesPalmLocalFinite
import GreavesDampedSpectrumBridge
import GreavesPacketPartition

open MeasureTheory Set Filter GreavesSecondOrder
open scoped BigOperators ENNReal
namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 850000
local instance (n : ℕ) : SigmaFinite (positiveBox n) := by unfold positiveBox; infer_instance

def smallLabels {n : ℕ} (b : ℝ) (z : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => z i ≤ b)

theorem level_ignores_large_coordinates {K : GreavesQuadratic.Kernel} {b : ℝ}
    (hLevel : GreavesQuadratic.positiveLevel K b) (n : ℕ) :
    ∀ᵐ z ∂positiveBox n, K n z = kernelOnPacket K z (smallLabels b z) := by
  classical
  have hAll : ∀ᵐ z ∂positiveBox n, ∀ S : Finset (Fin n),
      b < ∑ i ∈ S, z i → packetMobius (kernelOnPacket K z) S = 0 := by
    rw [ae_all_iff]
    intro S
    have h := (sortedPacket_quasiMeasurePreserving_measure positiveAxis S).ae (hLevel S.card)
    filter_upwards [h] with z hz
    intro hsum
    rw [kernelMobius_sortedPacket]
    exact hz (by unfold total; rwa [sortedPacket_sum])
  filter_upwards [hAll,positiveBox_ae n] with z hZ hPos
  rw [← kernelOnPacket_univ K z,packetMobius_inversion (kernelOnPacket K z) Finset.univ,
    packetMobius_inversion (kernelOnPacket K z) (smallLabels b z)]
  symm
  apply Finset.sum_subset (Finset.powerset_mono.mpr (Finset.subset_univ _))
  intro S _ hS
  apply hZ
  have hn : ¬ S ⊆ smallLabels b z := fun h => hS (Finset.mem_powerset.mpr h)
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hn
  have hl : b < z i := lt_of_not_ge (fun h => hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  exact hl.trans_le (Finset.single_le_sum (fun j _ => (hPos j).le) hi)

def cutoffAxis (b : ℝ) : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 b)
def largeAxis (b : ℝ) : Measure ℝ := (volume : Measure ℝ).restrict (Ioi b)

local instance (b : ℝ) : SigmaFinite (cutoffAxis b) := by unfold cutoffAxis; infer_instance
local instance (b : ℝ) : SigmaFinite (largeAxis b) := by unfold largeAxis; infer_instance

def weightedOrder (μ : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (n : ℕ) (C : (Fin n → ℝ) → ℝ≥0∞) :=
  (n.factorial : ℝ≥0∞)⁻¹ * ∫⁻ z, C z * tupleDensity n w z ∂GreavesSupport.tupleMeasure μ n

def weightedSpectrum (μ : Measure ℝ) (w : ℝ → ℝ≥0∞)
    (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) :=
  ∑' n, weightedOrder μ w n (C n)

def cutoffTuple (b : ℝ) (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Iic b)

def largeTuple (b : ℝ) (n : ℕ) : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Ioi b)

lemma measurableSet_cutoffTuple (b : ℝ) (n : ℕ) :
    MeasurableSet (cutoffTuple b n) := by
  change MeasurableSet (Set.univ.pi (fun _ : Fin n => Iic b))
  exact .univ_pi (fun _ => measurableSet_Iic)

lemma measurableSet_largeTuple (b : ℝ) (n : ℕ) :
    MeasurableSet (largeTuple b n) := by
  change MeasurableSet (Set.univ.pi (fun _ : Fin n => Ioi b))
  exact .univ_pi (fun _ => measurableSet_Ioi)

lemma restrict_cutoffTuple (b : ℝ) (n : ℕ) :
    (positiveBox n).restrict (cutoffTuple b n) = GreavesSupport.tupleMeasure (cutoffAxis b) n := by
  change (Measure.pi (fun _ : Fin n => positiveAxis)).restrict
    (Set.univ.pi (fun _ : Fin n => Iic b)) = _
  rw [Measure.restrict_pi_pi]
  congr 1
  funext i
  unfold positiveAxis cutoffAxis
  rw [Measure.restrict_restrict measurableSet_Iic]
  congr 1
  ext z
  simp only [mem_inter_iff,mem_Iic,mem_Ioi,mem_Ioc]
  exact and_comm

lemma restrict_largeTuple {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    (positiveBox n).restrict (largeTuple b n) = GreavesSupport.tupleMeasure (largeAxis b) n := by
  change (Measure.pi (fun _ : Fin n => positiveAxis)).restrict
    (Set.univ.pi (fun _ : Fin n => Ioi b)) = _
  rw [Measure.restrict_pi_pi]
  congr 1
  funext i
  exact Measure.restrict_restrict_of_subset (show Ioi b ⊆ Ioi 0 from fun z hz => lt_of_le_of_lt hb hz)

lemma smallLabels_eq_iff_partition {n : ℕ} (b : ℝ) (S : Finset (Fin n)) (z : Fin n → ℝ) :
    smallLabels b z = S ↔
      (GreavesSupport.packetPartition S z).1 ∈ cutoffTuple b S.card ∧
        (GreavesSupport.packetPartition S z).2 ∈ largeTuple b Sᶜ.card := by
  simp only [cutoffTuple,largeTuple,Set.mem_univ_pi,Set.mem_Iic,Set.mem_Ioi]
  simp_rw [GreavesSupport.packetPartition_first,GreavesSupport.packetPartition_second]
  constructor
  · intro hs
    constructor
    · intro i
      have hi : (GreavesSupport.selectionOrder S i).val ∈ S :=
        (GreavesSupport.selectionOrder S i).property
      have hi' : (GreavesSupport.selectionOrder S i).val ∈ smallLabels b z := by rw [hs]; exact hi
      exact (Finset.mem_filter.mp hi').2
    · intro i
      have hi : (GreavesSupport.complementOrder S i).val ∉ S :=
        (GreavesSupport.complementOrder S i).property
      apply lt_of_not_ge
      intro h
      have hi' : (GreavesSupport.complementOrder S i).val ∈ smallLabels b z :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
      exact hi (by simpa only [hs] using hi')
  · rintro ⟨hs,hl⟩
    ext i
    simp only [smallLabels,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hi
      by_contra hn
      let j := (GreavesSupport.complementOrder S).symm ⟨i,hn⟩
      have hj := hl j
      simp [j] at hj
      exact (not_lt_of_ge hi) hj
    · intro hi
      let j := (GreavesSupport.selectionOrder S).symm ⟨i,hi⟩
      simpa [j] using hs j

lemma tupleDensity_partition {n : ℕ} (S : Finset (Fin n)) (z : Fin n → ℝ) (w : ℝ → ℝ≥0∞) :
    tupleDensity n w z =
      tupleDensity S.card w (GreavesSupport.packetPartition S z).1 *
      tupleDensity Sᶜ.card w (GreavesSupport.packetPartition S z).2 := by
  unfold tupleDensity
  simp_rw [GreavesSupport.packetPartition_first,GreavesSupport.packetPartition_second]
  rw [(GreavesSupport.selectionOrder S).prod_comp (fun j => w (z j)),
    (GreavesSupport.complementOrder S).prod_comp (fun j => w (z j))]
  have hinst : Subtype.fintype (fun i => i ∈ S) = Finset.Subtype.fintype S := Subsingleton.elim _ _
  have h := Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ S) (fun i => w (z i))
  rw [hinst] at h
  exact h.symm

lemma weighted_lintegral_piece {K : GreavesQuadratic.Kernel} {b : ℝ} (hb : 0 ≤ b)
    (hM : ∀ n, Measurable (K n)) (hLevel : GreavesQuadratic.positiveLevel K b)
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
  filter_upwards [level_ignores_large_coordinates hLevel n] with z hz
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

lemma measurableSet_labelPiece {n : ℕ} (b : ℝ) (S : Finset (Fin n)) :
    MeasurableSet {z : Fin n → ℝ | smallLabels b z = S} := by
  have heq : {z : Fin n → ℝ | smallLabels b z = S} =
      GreavesSupport.packetPartition S ⁻¹'
        ((cutoffTuple b S.card) ×ˢ (largeTuple b Sᶜ.card)) := by
    ext z; exact smallLabels_eq_iff_partition b S z
  rw [heq]
  exact (GreavesSupport.packetPartition S).measurable
    ((measurableSet_cutoffTuple b _).prod (measurableSet_largeTuple b _))

lemma lintegral_split_labelPieces {n : ℕ} (b : ℝ) {F : (Fin n → ℝ) → ℝ≥0∞}
    (hF : Measurable F) :
    (∫⁻ z, F z ∂positiveBox n) =
      ∑ S : Finset (Fin n), ∫⁻ z in {z | smallLabels b z = S}, F z ∂positiveBox n := by
  classical
  have heq (z : Fin n → ℝ) : F z =
      ∑ S : Finset (Fin n), {z | smallLabels b z = S}.indicator F z := by
    rw [Finset.sum_eq_single (smallLabels b z)]
    · rw [Set.indicator_of_mem]; rfl
    · intro S _ hS
      rw [Set.indicator_of_notMem (fun h => hS h.symm)]
    · exact fun h => (h (Finset.mem_univ _)).elim
  calc
    _ = ∫⁻ z, ∑ S : Finset (Fin n), {z | smallLabels b z = S}.indicator F z ∂positiveBox n :=
      lintegral_congr heq
    _ = _ := by
      rw [lintegral_finsetSum Finset.univ (fun S _ => hF.indicator (measurableSet_labelPiece b S))]
      simp_rw [lintegral_indicator (measurableSet_labelPiece b _)]

lemma sum_powerset_group_card_enn (n : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑ S : Finset (Fin n), f S.card) =
      ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ≥0∞) * f k := by
  classical
  let s : Finset (Fin n) := Finset.univ
  rw [show (Finset.univ : Finset (Finset (Fin n))) = s.powerset by simp [s]]
  have hm : ∀ A ∈ s.powerset, A.card ∈ Finset.range (n+1) := by
    intro A _
    have hle := Finset.card_le_univ A
    exact Finset.mem_range.mpr (by simpa using Nat.lt_succ_of_le hle)
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun A => f A.card)]
  apply Finset.sum_congr rfl
  intro k _
  simp only [← Finset.powersetCard_eq_filter]
  have hh (A : Finset (Fin n)) (hA : A ∈ s.powersetCard k) : f A.card = f k :=
    congrArg f (Finset.mem_powersetCard.mp hA).2
  rw [Finset.sum_congr rfl hh,Finset.sum_const, nsmul_eq_mul]
  simp [s]

lemma factorial_choose_normalization_enn {n k : ℕ} (hk : k ≤ n) :
    (n.factorial : ℝ≥0∞)⁻¹ * (n.choose k : ℝ≥0∞) =
      (k.factorial : ℝ≥0∞)⁻¹ * ((n-k).factorial : ℝ≥0∞)⁻¹ := by
  have h₀ : (↑(n.choose k) : ℝ≥0∞) * ↑(k.factorial) * ↑((n-k).factorial) = ↑(n.factorial) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hnf : (↑(n.factorial) : ℝ≥0∞)⁻¹ * ↑(n.factorial) = 1 :=
    ENNReal.inv_mul_cancel (by simp [Nat.factorial_ne_zero]) (by simp)
  have hkf : (↑(k.factorial) : ℝ≥0∞) * (↑(k.factorial) : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp [Nat.factorial_ne_zero]) (by simp)
  have hrf : (↑((n-k).factorial) : ℝ≥0∞) * (↑((n-k).factorial) : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp [Nat.factorial_ne_zero]) (by simp)
  calc
    _ = ((↑(n.factorial) : ℝ≥0∞)⁻¹ * ((↑(n.choose k) : ℝ≥0∞) * ↑(k.factorial) *
          ↑((n-k).factorial))) * (↑(k.factorial) : ℝ≥0∞)⁻¹ * (↑((n-k).factorial) : ℝ≥0∞)⁻¹ := by
      rw [← mul_one ((↑(n.factorial) : ℝ≥0∞)⁻¹ * ↑(n.choose k)), ← hkf, ← mul_one (((↑(n.factorial) : ℝ≥0∞)⁻¹ * ↑(n.choose k)) * _), ← hrf]
      ac_rfl
    _ = _ := by rw [h₀,hnf,one_mul]

theorem weightedOrder_cutoff_split {K : GreavesQuadratic.Kernel} {b : ℝ} (hb : 0 ≤ b)
    (hM : ∀ n, Measurable (K n)) (hLevel : GreavesQuadratic.positiveLevel K b)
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
  simp_rw [weighted_lintegral_piece hb hM hLevel hw]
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

theorem weightedSpectrum_cutoff_split {K : GreavesQuadratic.Kernel} {b : ℝ} (hb : 0 ≤ b)
    (hM : ∀ n, Measurable (K n)) (hLevel : GreavesQuadratic.positiveLevel K b)
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) :
    weightedSpectrum positiveAxis w (GreavesQuadratic.ennKernel K) =
      weightedSpectrum (cutoffAxis b) w (GreavesQuadratic.ennKernel K) *
      weightedSpectrum (largeAxis b) w (fun _ _ => 1) := by
  let f (n : ℕ) := weightedOrder (cutoffAxis b) w n (GreavesQuadratic.ennKernel K n)
  let g (n : ℕ) := weightedOrder (largeAxis b) w n (fun _ => 1)
  unfold weightedSpectrum
  simp_rw [weightedOrder_cutoff_split hb hM hLevel hw]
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

#print axioms weightedOrder_cutoff_split
#print axioms weightedSpectrum_cutoff_split

#print axioms level_ignores_large_coordinates
#print axioms restrict_cutoffTuple
#print axioms restrict_largeTuple
#print axioms smallLabels_eq_iff_partition
#print axioms tupleDensity_partition
#print axioms weighted_lintegral_piece

end
end GreavesMarkedBudget
