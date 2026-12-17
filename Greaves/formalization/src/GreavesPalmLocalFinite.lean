import GreavesPalmGlobal
import GreavesPalmLevel

open MeasureTheory Set Filter
open scoped BigOperators ENNReal
namespace GreavesMarkedBudget
noncomputable section

lemma bandOrder_mono_set {I J : Set ℝ} (hIJ : I ⊆ J) (n : ℕ)
    (C W : (Fin n → ℝ) → ℝ≥0∞) : bandOrder I n C W ≤ bandOrder J n C W := by
  unfold bandOrder
  apply mul_le_mul_right
  apply lintegral_mono
  intro z
  have hIndicator : I.indicator (fun _ => (1:ℝ≥0∞)) (total z) ≤
      J.indicator (fun _ => (1:ℝ≥0∞)) (total z) := by
    by_cases hz : total z ∈ I
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem (hIJ hz)]
    · rw [Set.indicator_of_notMem hz]; exact zero_le
  exact mul_le_mul_left (mul_le_mul_left hIndicator _) _

lemma allBandMass_mono_set {I J : Set ℝ} (hIJ : I ⊆ J)
    (C W : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) : allBandMass I C W ≤ allBandMass J C W :=
  ENNReal.tsum_le_tsum (fun n => bandOrder_mono_set hIJ n (C n) (W n))

lemma measurable_allBandMass_withHead {K : GreavesQuadratic.Kernel} (L : ℝ)
    (hm : ∀ n, Measurable (K n)) :
    Measurable (fun x => allBandMass (Icc 0 L)
      (GreavesQuadratic.ennKernel (GreavesQuadratic.withHead K x)) undampedWeight) := by
  change Measurable (fun x => ∑' n : ℕ, globalPalmBandOrder L (GreavesQuadratic.ennKernel K n.succ) x)
  exact Measurable.ennreal_tsum (fun n : ℕ =>
    measurable_globalPalmBandOrder L (hm n.succ).ennreal_ofReal)

theorem palm_locally_finite_ae {K : GreavesQuadratic.Kernel}
    (hm : ∀ n, Measurable (K n))
    (hSym : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z)
    (hFinite : ∀ L : ℝ, allBandMass (Icc 0 L) (GreavesQuadratic.ennKernel K) undampedWeight < ∞) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict palmWindow), ∀ L : ℝ,
      allBandMass (Icc 0 L) (GreavesQuadratic.ennKernel (GreavesQuadratic.withHead K x))
        undampedWeight < ∞ := by
  have hNat : ∀ᵐ x ∂((volume : Measure ℝ).restrict palmWindow), ∀ N : ℕ,
      allBandMass (Icc 0 (N:ℝ)) (GreavesQuadratic.ennKernel (GreavesQuadratic.withHead K x))
        undampedWeight < ∞ := by
    rw [ae_all_iff]
    intro N
    apply ae_lt_top (measurable_allBandMass_withHead _ hm)
    exact ((palm_global_budget (N:ℝ) hm hSym).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hFinite _))).ne
  filter_upwards [hNat] with x hx L
  obtain ⟨N,hN⟩ := exists_nat_ge L
  exact (allBandMass_mono_set (Icc_subset_Icc_right hN) _ _).trans_lt (hx N)

theorem palm_increment_locally_finite_ae {K : GreavesQuadratic.Kernel}
    (hm : ∀ n, Measurable (K n))
    (hSym : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z)
    (hn : GreavesQuadratic.positiveNonneg K)
    (hFinite : ∀ L : ℝ, allBandMass (Icc 0 L) (GreavesQuadratic.ennKernel K) undampedWeight < ∞) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict palmWindow), ∀ L : ℝ,
      allBandMass (Icc 0 L) (GreavesQuadratic.ennKernel (GreavesQuadratic.increment K x))
        undampedWeight < ∞ := by
  filter_upwards [palm_locally_finite_ae hm hSym hFinite] with x hx L
  refine lt_of_le_of_lt ?_ (hx L)
  apply ENNReal.tsum_le_tsum
  intro n
  unfold bandOrder
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [hn n] with z hz
  exact mul_le_mul_left (mul_le_mul_right (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal (sub_le_self _ hz)) _) _) _

theorem weightedBoxIntegrable_of_locally_finite {K : GreavesQuadratic.Kernel}
    (hm : ∀ n, Measurable (K n)) (hn : GreavesQuadratic.positiveNonneg K)
    (hFinite : ∀ L : ℝ, allBandMass (Icc 0 L) (GreavesQuadratic.ennKernel K) undampedWeight < ∞) :
    GreavesQuadratic.weightedBoxIntegrable K 2 := by
  intro n
  let W : (Fin n → ℝ) → ℝ := fun z => K n z / ∏ i, z i
  let I : Set ℝ := Icc 0 (2*(n:ℝ))
  let F : (Fin n → ℝ) → ℝ≥0∞ := fun z =>
    I.indicator (fun _ => (1:ℝ≥0∞)) (total z) *
      (GreavesQuadratic.ennKernel K n z * ∏ i, ENNReal.ofReal (z i)⁻¹)
  have hMeas : Measurable W := by unfold W; have := hm n; fun_prop
  change Integrable W (box n)
  refine ⟨hMeas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hF : (∫⁻ z, F z ∂positiveBox n) < ∞ := by
    have hB : bandOrder I n (GreavesQuadratic.ennKernel K n) (undampedWeight n) < ∞ :=
      lt_of_le_of_lt (ENNReal.le_tsum (f := fun j => bandOrder I j
        (GreavesQuadratic.ennKernel K j) (undampedWeight j)) n) (hFinite (2*(n:ℝ)))
    change ((n.factorial : ℝ≥0∞)⁻¹) * ∫⁻ z, F z * undampedWeight n z ∂positiveBox n < ∞ at hB
    simp only [undampedWeight,mul_one] at hB
    by_contra hn'
    have hInf : (∫⁻ z, F z ∂positiveBox n) = ∞ := top_le_iff.mp (le_of_not_gt hn')
    rw [hInf, ENNReal.mul_top (by simp)] at hB
    exact lt_irrefl _ hB
  have hEq : (∫⁻ z, ‖W z‖ₑ ∂box n) = ∫⁻ z, F z ∂box n := by
    apply lintegral_congr_ae
    filter_upwards [box_ae_mem n,ae_mono (box_le_positiveBox n) (hn n)] with z hz hK
    have hZn : 0 ≤ ∏ i, z i := Finset.prod_nonneg (fun i _ => (hz i).1.le)
    have hTot₀ : 0 ≤ total z := Finset.sum_nonneg (fun i _ => (hz i).1.le)
    have hTot₂ : total z ≤ 2*(n:ℝ) := calc
      _ ≤ ∑ _i : Fin n, (2:ℝ) := Finset.sum_le_sum (fun i _ => (hz i).2.le)
      _ = _ := by simp [mul_comm]
    have hzI : total z ∈ I := ⟨hTot₀,hTot₂⟩
    unfold F GreavesQuadratic.ennKernel W
    rw [Set.indicator_of_mem hzI, one_mul,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => inv_nonneg.mpr (hz i).1.le),
      ← ENNReal.ofReal_mul hK, Finset.prod_inv_distrib, ← div_eq_mul_inv]
    exact Real.enorm_of_nonneg (div_nonneg hK hZn)
  rw [hEq]
  exact (lintegral_mono' (box_le_positiveBox n) le_rfl).trans_lt hF

#print axioms palm_increment_locally_finite_ae
#print axioms weightedBoxIntegrable_of_locally_finite

#print axioms bandOrder_mono_set
#print axioms allBandMass_mono_set
#print axioms measurable_allBandMass_withHead
#print axioms palm_locally_finite_ae
end
end GreavesMarkedBudget
