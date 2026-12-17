import GreavesAxisRadon
import GreavesDiscreteMobiusLift

/-! A finite multisided atomic sign comparison, lifted into actual
products and then passed through weak convergence on an open set. -/
noncomputable section
namespace GreavesMertens
open Finset Set Filter MeasureTheory TopologicalSpace
open scoped BigOperators Topology ENNReal NNReal
set_option maxHeartbeats 2600000

theorem atoms_sum_weights {A I X : Type*} [MeasurableSpace X]
    (s : Finset A) (x : A → X) (n : Finset I) (w : I → A → ℝ≥0) :
    (∑ i ∈ n, finiteAtoms s x (w i)) = finiteAtoms s x (fun a => ∑ i ∈ n, w i a) := by
  apply Subtype.ext
  apply Measure.ext
  intro G hG
  change ((∑ i ∈ n, finiteAtoms s x (w i) : FiniteMeasure X) : Measure X) G =
    (finiteAtoms s x (fun a => ∑ i ∈ n, w i a) : Measure X) G
  rw [FiniteMeasure.toMeasure_sum,Measure.coe_finsetSum,Finset.sum_apply]
  simp_rw [finiteAtoms_apply _ _ _ hG]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro a ha
  by_cases h : x a ∈ G
  · simp only [Set.indicator_of_mem h,ENNReal.ofNNReal_finsetSum]
  · simp only [Set.indicator_of_notMem h,Finset.sum_const_zero]

theorem atoms_add_weights {A X : Type*} [MeasurableSpace X]
    (s : Finset A) (x : A → X) (w v : A → ℝ≥0) :
    finiteAtoms s x w + finiteAtoms s x v = finiteAtoms s x (fun a => w a+v a) := by
  apply Subtype.ext
  apply Measure.ext
  intro G hG
  change ((finiteAtoms s x w + finiteAtoms s x v : FiniteMeasure X) : Measure X) G =
    (finiteAtoms s x (fun a => w a+v a) : Measure X) G
  rw [FiniteMeasure.toMeasure_add,Measure.add_apply]
  simp_rw [finiteAtoms_apply _ _ _ hG,← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  by_cases h : x a ∈ G
  · simp only [Set.indicator_of_mem h,ENNReal.coe_add]
  · simp only [Set.indicator_of_notMem h,zero_add]

def axisInsertion {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    (base : I → FiniteMeasure X) (i : I) (μ : FiniteMeasure X) : FiniteMeasure (I → X) :=
  FiniteMeasure.pi (Function.update base i μ)

theorem axisInsertion_empty_zero {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    (base : I → FiniteMeasure X) (i : I) :
    axisInsertion base i 0 = 0 := by
  apply (FiniteMeasure.mass_zero_iff _).mp
  rw [axisInsertion,FiniteMeasure.mass_pi]
  exact prod_eq_zero (mem_univ i) (by simp)

theorem axisInsertion_tendsto {I X α : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]
    [TopologicalSpace X] [SecondCountableTopology X] [PseudoMetrizableSpace X] [OpensMeasurableSpace X]
    [Nonempty X] {F : Filter α} (base₀ : α → I → FiniteMeasure X) (base : I → FiniteMeasure X)
    (hbase : ∀ j, Tendsto (fun a => base₀ a j) F (𝓝 (base j)))
    (i : I) (μ₀ : α → FiniteMeasure X) (μ : FiniteMeasure X) (hμ : Tendsto μ₀ F (𝓝 μ)) :
    Tendsto (fun a => axisInsertion (base₀ a) i (μ₀ a)) F (𝓝 (axisInsertion base i μ)) := by
  apply finiteMeasure_pi_tendsto_general
  intro j
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using hμ
  · simpa only [Function.update_of_ne h] using hbase j

theorem atomic_axisInsertion {I P X : Type*} [Fintype I] [DecidableEq I] [Fintype P] [MeasurableSpace X]
    (loc : I → P → X) (w : I → P → ℝ≥0) (f : P → ℝ) (i : I) (σ : Bool) :
    axisInsertion (fun j => finiteAtoms univ (loc j) (w j)) i
      (finiteAtoms univ (loc i) (fun p => w i p*(signedWeight σ (f p)).toNNReal)) =
    finiteAtoms (univ : Finset (I → P)) (fun p j => loc j (p j))
      (fun p => (∏ j,w j (p j))*(signedWeight σ (f (p i))).toNNReal) := by
  let w' (j : I) (p : P) := if j=i then w j p*(signedWeight σ (f p)).toNNReal else w j p
  have he : Function.update (fun j => finiteAtoms univ (loc j) (w j)) i
      (finiteAtoms univ (loc i) fun p => w i p * (signedWeight σ (f p)).toNNReal) =
      (fun j => finiteAtoms univ (loc j) (w' j)) := by
    funext j
    by_cases h : j=i <;> simp [w',h]
  unfold axisInsertion
  rw [he,finiteAtoms_indexed_pi]
  congr 1
  funext p
  exact singleton_marked_weight_identity w i f σ p

theorem atomic_axis_cross_order {I P X : Type*} [Fintype I] [DecidableEq I] [Fintype P] [MeasurableSpace X]
    (loc : I → P → X) (w : I → P → ℝ≥0) (f : I → P → ℝ)
    (i : I) (J : Finset I) {G : Set (I → X)} (hG : MeasurableSet G)
    (hpoint : ∀ p : I → P, (fun j => loc j (p j)) ∈ G → 0 < ∏ j,w j (p j) →
      f i (p i) ≤ ∑ j ∈ J,f j (p j)) :
    let base := fun j => finiteAtoms univ (loc j) (w j)
    let A := fun j σ => axisInsertion base j
      (finiteAtoms univ (loc j) (fun p => w j p*(signedWeight σ (f j p)).toNNReal))
    ((A i true + ∑ j ∈ J,A j false : FiniteMeasure (I → X)) : Measure (I → X)).restrict G ≤
      ((A i false + ∑ j ∈ J,A j true : FiniteMeasure (I → X)) : Measure (I → X)).restrict G := by
  dsimp only
  simp_rw [atomic_axisInsertion loc w]
  rw [atoms_sum_weights,atoms_sum_weights,atoms_add_weights,atoms_add_weights]
  apply finiteAtoms_restrict_mono _ _ _ _ hG
  intro p hp hpG
  by_cases hz : (∏ j,w j (p j)) = 0
  · simp [hz]
  · have h := hpoint p hpG (pos_iff_ne_zero.mpr hz)
    have hbare (j : I) := signedWeight_toNNReal_diff (f j (p j))
    have hcross :
        ((signedWeight true (f i (p i))).toNNReal : ℝ) +
          ∑ j ∈ J, ((signedWeight false (f j (p j))).toNNReal : ℝ) ≤
        ((signedWeight false (f i (p i))).toNNReal : ℝ) +
          ∑ j ∈ J, ((signedWeight true (f j (p j))).toNNReal : ℝ) := by
      have he : (∑ j ∈ J, ((signedWeight true (f j (p j))).toNNReal : ℝ)) -
          (∑ j ∈ J, ((signedWeight false (f j (p j))).toNNReal : ℝ)) =
          ∑ j ∈ J, f j (p j) := by rw [← sum_sub_distrib]; exact sum_congr rfl (fun j _ => hbare j)
      linarith only [h,he,hbare i]
    rw [← mul_sum,← mul_sum,← mul_add,← mul_add]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcross) (by positivity)

end GreavesMertens
#print axioms GreavesMertens.atomic_axisInsertion
#print axioms GreavesMertens.atomic_axis_cross_order
