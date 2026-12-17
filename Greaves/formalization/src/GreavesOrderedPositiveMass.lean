import GreavesActualOrderedLimits
import GreavesR36References
import GreavesSignedParts
import GreavesJointCorrectionMeasure

open Set Finset Real Filter MeasureTheory GreavesSecondOrder GreavesMarkedBudget GreavesQuadratic
open scoped BigOperators Topology ENNReal NNReal

namespace GreavesMertens
noncomputable section
set_option maxHeartbeats 950000

theorem orderedPacket_one_apply (S : Finset ℕ) (x : ℕ → ℝ) (f : Finset ℕ → ℝ)
    {A : Set (Fin 1 → ℝ)} (hA : MeasurableSet A) :
    (orderedPacketPositiveMeasure S x 1 f : Measure (Fin 1 → ℝ)) A =
      ∑ p ∈ S, A.indicator (fun _ => ((f {p}).toNNReal : ℝ≥0∞)) (fun _ => x p) := by
  let g (T : Finset ℕ) :=
    ∑ p ∈ T, A.indicator (fun _ => ((f T).toNNReal : ℝ≥0∞)) (fun _ => x p)
  have hS : ∑ T ∈ S.powersetCard 1, g T =
      ∑ p ∈ S, A.indicator (fun _ => ((f {p}).toNNReal : ℝ≥0∞)) (fun _ => x p) := by
    rw [Finset.powersetCard_one,Finset.sum_map]
    simp [g]
  rw [← hS,← Finset.sum_attach]
  unfold orderedPacketPositiveMeasure
  rw [FiniteMeasure.toMeasure_sum,Measure.coe_finsetSum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro T _
  rw [finiteAtoms_apply _ _ _ hA]
  have hc := (Finset.mem_powersetCard.mp T.property).2
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hc
  have hP : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {Equiv.refl _} :=
    by
      ext e
      exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr (Subsingleton.elim e _))
  rw [hP,Finset.sum_singleton]
  have hLabel (i : Fin 1) : orderedLabels T.val hc (Equiv.refl _) i = p := by
    have he : orderedLabels T.val hc (Equiv.refl _) i ∈ T.val := by
      exact ((T.val.orderIsoOfFin hc) ((Equiv.refl _) i)).property
    simpa only [hp,Finset.mem_singleton] using he
  simp only [hLabel,g]
  rw [show T.val = {p} from hp,Finset.sum_singleton]

theorem actualSmall_one_apply (D : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ)
    (c : Finset ℕ → ℝ) {A : Set (Fin 1 → ℝ)} (hA : MeasurableSet A) :
    (actualSmallOrdered D S E θ c 1 true : Measure (Fin 1 → ℝ)) A =
      ∑ p ∈ smallPrimes D S E, A.indicator
        (fun _ => ((odds θ p * posPart (coefficientKernel c {p})).toNNReal : ℝ≥0∞))
        (fun _ => primePosition D p) := by
  rw [actualSmallOrdered,orderedPacket_one_apply _ _ _ hA]
  simp [packetWeight,signedWeight]

theorem actual_small_low_order_masses {D h₀ B δ : ℝ} (S E : Finset ℕ) (θ : ℕ → ℝ)
    (c : Finset ℕ → ℝ) (h : PrimeSignData D h₀ B δ S E θ c) :
    ((actualSmallOrdered D S E θ c 0 true).mass : ℝ) +
      ((actualSmallOrdered D S E θ c 1 true).mass : ℝ) =
    emptySingletonPositiveMass (smallPrimes D S E) (odds θ) c := by
  unfold actualSmallOrdered
  rw [orderedPacketPositiveMeasure_mass,orderedPacketPositiveMeasure_mass,
    Finset.powersetCard_zero,Finset.powersetCard_one,Finset.sum_singleton,Finset.sum_map]
  simp only [Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,one_mul,NNReal.coe_sum,
    Function.Embedding.coeFn_mk,packetWeight,Finset.prod_empty,
    Finset.prod_singleton,signedWeight,ite_true,emptySingletonPositiveMass]
  congr 1
  · exact Real.coe_toNNReal _ (le_max_right _ _)
  · apply Finset.sum_congr rfl
    intro p hp
    exact Real.coe_toNNReal _ (mul_nonneg
      (odds_nonneg_retained S E θ h.prob p (Finset.mem_filter.mp hp).1).1 (le_max_right _ _))

def positiveOpenTuple (n : ℕ) : Set (Fin n → ℝ) :=
  Set.univ.pi (fun _ => Set.Ioo (0:ℝ) (1/2))

theorem measureableSet_positiveOpenTuple (n : ℕ) : MeasurableSet (positiveOpenTuple n) :=
  .univ_pi (fun _ => measurableSet_Ioo)

@[simp] theorem positiveOpenTuple_zero : positiveOpenTuple 0 = Set.univ := by
  ext z
  simp [positiveOpenTuple]

theorem actual_small_one_neighborhood_budget {D h₀ B δ : ℝ} (S E : Finset ℕ) (θ : ℕ → ℝ)
    (c : Finset ℕ → ℝ) (h : PrimeSignData D h₀ B δ S E θ c) (u η : ℝ) :
    (actualSmallOrdered D S E θ c 1 true : Measure (Fin 1 → ℝ))
      ({z | z 0 < u} ∪ {z | 1/2-η < z 0}) ≤
        ENNReal.ofReal (singletonPositiveMass D S E θ c u) +
          ENNReal.ofReal (singletonRightPositiveMass D S E θ c η) := by
  let x := primePosition D
  let w := fun p => odds θ p * posPart (coefficientKernel c {p})
  have hw (p : ℕ) (hp : p ∈ smallPrimes D S E) : 0 ≤ w p :=
    mul_nonneg (odds_nonneg_retained S E θ h.prob p (Finset.mem_filter.mp hp).1).1 (le_max_right _ _)
  have hl : MeasurableSet {z : Fin 1 → ℝ | z 0 < u} :=
    (measurable_pi_apply 0) measurableSet_Iio
  have hr : MeasurableSet {z : Fin 1 → ℝ | 1/2-η < z 0} :=
    (measurable_pi_apply 0) measurableSet_Ioi
  refine (measure_union_le _ _).trans ?_
  rw [actualSmall_one_apply D S E θ c hl,actualSmall_one_apply D S E θ c hr]
  have hv (p : ℕ) : (↑(w p).toNNReal : ℝ≥0∞) = ENNReal.ofReal (w p) := rfl
  change (∑ p ∈ smallPrimes D S E,
      Set.indicator {z : Fin 1 → ℝ | z 0 < u} (fun _ => (↑(w p).toNNReal : ℝ≥0∞)) (fun _ => x p)) +
    (∑ p ∈ smallPrimes D S E,
      Set.indicator {z : Fin 1 → ℝ | 1/2-η < z 0} (fun _ => (↑(w p).toNNReal : ℝ≥0∞)) (fun _ => x p)) ≤ _
  simp only [hv,Set.indicator_apply,Set.mem_setOf_eq]
  rw [← Finset.sum_filter,← Finset.sum_filter,← ENNReal.ofReal_sum_of_nonneg,← ENNReal.ofReal_sum_of_nonneg]
  · exact le_rfl
  · exact fun p hp => hw p (Finset.mem_filter.mp hp).1
  · exact fun p hp => hw p (Finset.mem_filter.mp hp).1

theorem actual_small_one_null_of_endpoint_bounds {ι : Type*} {F : Filter ι} [F.NeBot]
    (D h₀ B δ : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ) (c : ι → Finset ℕ → ℝ)
    (hg : ∀ᶠ j in F, PrimeSignData (D j) (h₀ j) (B j) (δ j) (S j) (E j) (θ j) (c j))
    (hL : ∀ ε > 0, ∃ u : ℝ, 0 < u ∧ u ≤ 1/4 ∧ ∀ᶠ j in F,
      singletonPositiveMass (D j) (S j) (E j) (θ j) (c j) u < ε)
    (hR : ∀ ε > 0, ∃ η : ℝ, 0 < η ∧ η ≤ 1/8 ∧ ∀ᶠ j in F,
      singletonRightPositiveMass (D j) (S j) (E j) (θ j) (c j) η < ε)
    {L : FiniteMeasure (Fin 1 → ℝ)}
    (hT : Tendsto (fun j => actualSmallOrdered (D j) (S j) (E j) (θ j) (c j) 1 true) F (𝓝 L)) :
    (L : Measure (Fin 1 → ℝ)) (positiveOpenTuple 1)ᶜ = 0 := by
  refine weak_limit_null_of_neighborhood_budgets hT _ (fun ε hε => ?_)
  have he : (0:ℝ) < (ε:ℝ)/2 := half_pos (NNReal.coe_pos.mpr hε)
  obtain ⟨u,hu,_,hU⟩ := hL ((ε:ℝ)/2) he
  obtain ⟨η,hη,_,hEt⟩ := hR ((ε:ℝ)/2) he
  refine ⟨{z | z 0 < u} ∪ {z | 1/2-η < z 0}, ?_, ?_, ?_⟩
  · exact (isOpen_Iio.preimage (continuous_apply 0)).union
      (isOpen_Ioi.preimage (continuous_apply 0))
  · intro z hz
    have h' : ¬ (0 < z 0 ∧ z 0 < (1/2:ℝ)) := fun h =>
      hz (by
        simp only [positiveOpenTuple,Set.mem_univ_pi,Set.mem_Ioo]
        intro i
        rw [Subsingleton.elim i 0]
        exact h)
    change z 0 < u ∨ 1/2-η < z 0
    by_cases h : 0 < z 0
    · right
      have hh : (1:ℝ)/2 ≤ z 0 := le_of_not_gt (fun hx => h' ⟨h,hx⟩)
      linarith
    · left
      exact (le_of_not_gt h).trans_lt hu
  · filter_upwards [hg,hU,hEt] with j hj huj hηj
    apply (actual_small_one_neighborhood_budget (S j) (E j) (θ j) (c j) hj u η).trans
    calc
      _ ≤ ENNReal.ofReal ((ε:ℝ)/2) + ENNReal.ofReal ((ε:ℝ)/2) :=
        add_le_add (ENNReal.ofReal_le_ofReal huj.le) (ENNReal.ofReal_le_ofReal hηj.le)
      _ = _ := by rw [← ENNReal.ofReal_add he.le he.le]; simp

#print axioms orderedPacket_one_apply
#print axioms actualSmall_one_apply
#print axioms actual_small_low_order_masses
#print axioms actual_small_one_neighborhood_budget
#print axioms actual_small_one_null_of_endpoint_bounds

end
end GreavesMertens
