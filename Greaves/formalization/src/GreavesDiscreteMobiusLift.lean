import GreavesOrderedPacketMeasure
import GreavesLocalPacketLift

/-!
Finite local Möbius identities on actual injective labeled tuples.
Terms that collide are not silently deleted; their sum of positive
weights is placed in an explicit symmetric error measure.
-/

open Set Finset Real Filter MeasureTheory
open scoped Topology ENNReal NNReal BigOperators

namespace GreavesMertens

theorem tuple_mobius_coeff_exact {I P : Type*} [Fintype I] [DecidableEq I] [DecidableEq P]
    (labels : I → P) (hinj : Function.Injective labels) (F : Finset P → ℝ) :
    (∑ A : Finset I, (-1 : ℝ)^(Fintype.card I-A.card)*F (A.image labels)) =
      GreavesRealTail.subPacketCoeff F (Finset.univ.image labels) := by
  classical
  unfold GreavesRealTail.subPacketCoeff
  rw [Finset.powerset_image,Finset.sum_image]
  · rw [Finset.powerset_univ]
    apply Finset.sum_congr rfl
    intro A hA
    simp only [Finset.card_image_of_injective _ hinj,Finset.card_univ]
  · intro A hA B hB hAB
    change A.image labels = B.image labels at hAB
    ext i
    constructor
    · intro hi
      have hh : labels i ∈ B.image labels := by rw [← hAB]; exact Finset.mem_image_of_mem _ hi
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hh
      exact (hinj he) ▸ hj
    · intro hi
      have hh : labels i ∈ A.image labels := by rw [hAB]; exact Finset.mem_image_of_mem _ hi
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hh
      exact (hinj he) ▸ hj

theorem actual_tuple_small_mobius_zero {I : Type*} [Fintype I] [DecidableEq I]
    (labels : I → ℕ) (hinj : Function.Injective labels) (c : Finset ℕ → ℝ)
    (x : ℕ → ℝ) (S : Finset ℕ) (hS : ∀ i, labels i ∈ S)
    (hlevel : ∀ A ⊆ S, 1 < packetSize x A → c A = 0)
    (hsize : 1 < ∑ i, x (labels i)) :
    (∑ A : Finset I, (-1 : ℝ)^(Fintype.card I-A.card)*coefficientKernel c (A.image labels)) = 0 := by
  rw [tuple_mobius_coeff_exact labels hinj,coefficientKernel_mobius]
  have hsub : Finset.univ.image labels ⊆ S := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact hS i
  exact hlevel _ hsub (by
    unfold packetSize
    rw [Finset.sum_image (fun i hi j hj he => hinj he)]
    exact hsize)

theorem actual_tuple_correction_mobius_zero {I : Type*} [Fintype I] [DecidableEq I]
    (labels : I → ℕ) (hinj : Function.Injective labels) (c : Finset ℕ → ℝ)
    (x : ℕ → ℝ) (S : Finset ℕ) (q : ℕ) (hq : q ∉ S) (hS : ∀ i, labels i ∈ S)
    (hlevel : ∀ A ⊆ insert q S, 1 < packetSize x A → c A = 0)
    (hsize : 1-x q < ∑ i, x (labels i)) :
    (∑ A : Finset I, (-1 : ℝ)^(Fintype.card I-A.card)*packetCorrection c q (A.image labels)) = 0 := by
  have hsub : Finset.univ.image labels ⊆ S := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact hS i
  have hq' : q ∉ Finset.univ.image labels := fun h => hq (hsub h)
  rw [tuple_mobius_coeff_exact labels hinj,correction_mobius c q _ hq']
  have h := hlevel _ (Finset.insert_subset_insert _ hsub)
  unfold packetSize at h
  rw [Finset.sum_insert hq',Finset.sum_image (fun i hi j hj he => hinj he)] at h
  rw [h (by linarith only [hsize]),neg_zero]

section AtomicError

variable {A I X : Type*} [MeasurableSpace X]

private theorem finiteAtoms_sum_weights (s : Finset A) (x : A → X)
    (I₀ : Finset I) (w : I → A → ℝ≥0) :
    (∑ i ∈ I₀, finiteAtoms s x (w i)) = finiteAtoms s x (fun a => ∑ i ∈ I₀, w i a) := by
  apply Subtype.ext
  apply Measure.ext
  intro G hG
  change ((∑ i ∈ I₀, finiteAtoms s x (w i) : FiniteMeasure X) : Measure X) G =
    (finiteAtoms s x (fun a => ∑ i ∈ I₀, w i a) : Measure X) G
  rw [FiniteMeasure.toMeasure_sum,Measure.coe_finsetSum,Finset.sum_apply]
  simp_rw [finiteAtoms_apply _ _ _ hG]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : x a ∈ G
  · simp only [Set.indicator_of_mem h,ENNReal.ofNNReal_finsetSum]
  · simp only [Set.indicator_of_notMem h,Finset.sum_const_zero]

/-- Pointwise nonnegative weights on a window induce the corresponding
inequality of restricted finite atomic measures. -/
theorem finiteAtoms_restrict_mono (s : Finset A) (x : A → X) (w v : A → ℝ≥0)
    {G : Set X} (hG : MeasurableSet G) (h : ∀ a ∈ s, x a ∈ G → w a ≤ v a) :
    (finiteAtoms s x w : Measure X).restrict G ≤ (finiteAtoms s x v : Measure X).restrict G := by
  apply Measure.le_iff.mpr
  intro B hB
  rw [Measure.restrict_apply hB,Measure.restrict_apply hB,finiteAtoms_apply _ _ _ (hB.inter hG),
    finiteAtoms_apply _ _ _ (hB.inter hG)]
  apply Finset.sum_le_sum
  intro a ha
  by_cases hb : x a ∈ B ∩ G
  · simpa only [Set.indicator_of_mem hb] using ENNReal.coe_le_coe.mpr (h a ha hb.2)
  · simp only [Set.indicator_of_notMem hb,le_refl]

private theorem finiteAtoms_add_weights (s : Finset A) (x : A → X) (w v : A → ℝ≥0) :
    finiteAtoms s x w+finiteAtoms s x v = finiteAtoms s x (fun a => w a+v a) := by
  apply Subtype.ext
  apply Measure.ext
  intro G hG
  change ((finiteAtoms s x w + finiteAtoms s x v : FiniteMeasure X) : Measure X) G =
    (finiteAtoms s x (fun a => w a+v a) : Measure X) G
  rw [FiniteMeasure.toMeasure_add,Measure.add_apply]
  simp_rw [finiteAtoms_apply _ _ _ hG,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases h : x a ∈ G
  · simp only [Set.indicator_of_mem h,ENNReal.coe_add]
  · simp only [Set.indicator_of_notMem h,zero_add]

/-- Package a pointwise equality away from collisions into two
localized measure inequalities, with an explicit common error
measure that charges colliding labels only. -/
theorem atomic_mobius_local_error (s : Finset A) (x : A → X) (T : Finset I)
    (ε : I → Bool) (up down : I → A → ℝ≥0) (Good : A → Prop) [DecidablePred Good]
    {G : Set X} (hG : MeasurableSet G)
    (hident : ∀ a ∈ s, x a ∈ G → Good a →
      (∑ i ∈ T, (if ε i then (1:ℝ) else -1)*((up i a:ℝ)-(down i a:ℝ))) = 0) :
    let P := alternatingPositive T ε (fun i => finiteAtoms s x (up i)) (fun i => finiteAtoms s x (down i))
    let N := alternatingNegative T ε (fun i => finiteAtoms s x (up i)) (fun i => finiteAtoms s x (down i))
    let E := finiteAtoms s x (fun a => if Good a then 0 else ∑ i ∈ T, (up i a+down i a))
    (P : Measure X).restrict G ≤ ((N+E : FiniteMeasure X) : Measure X).restrict G ∧
    (N : Measure X).restrict G ≤ ((P+E : FiniteMeasure X) : Measure X).restrict G := by
  classical
  let p a := ∑ i ∈ T, if ε i then up i a else down i a
  let n a := ∑ i ∈ T, if ε i then down i a else up i a
  let e a := if Good a then 0 else ∑ i ∈ T, (up i a+down i a)
  have hp : alternatingPositive T ε (fun i => finiteAtoms s x (up i)) (fun i => finiteAtoms s x (down i)) =
      finiteAtoms s x p := by
    unfold alternatingPositive
    rw [← finiteAtoms_sum_weights s x T (fun i a => if ε i then up i a else down i a)]
    apply Finset.sum_congr rfl
    intro i hi
    split <;> simp_all
  have hn : alternatingNegative T ε (fun i => finiteAtoms s x (up i)) (fun i => finiteAtoms s x (down i)) =
      finiteAtoms s x n := by
    unfold alternatingNegative
    rw [← finiteAtoms_sum_weights s x T (fun i a => if ε i then down i a else up i a)]
    apply Finset.sum_congr rfl
    intro i hi
    split <;> simp_all
  have hgood a (ha : a ∈ s) (hx : x a ∈ G) (hg : Good a) : p a=n a := by
    have he : (p a:ℝ)-(n a:ℝ) =
        ∑ i ∈ T, (if ε i then (1:ℝ) else -1)*((up i a:ℝ)-(down i a:ℝ)) := by
      unfold p n
      push_cast
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      split_ifs <;> ring
    have hz := hident a ha hx hg
    exact NNReal.eq (by linarith only [he,hz])
  have hbad a (hg : ¬Good a) : p a+n a = e a := by
    unfold p n e
    rw [ite_eq_right hg,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> ring
  simp only [hp,hn]
  change (finiteAtoms s x p : Measure X).restrict G ≤
      ((finiteAtoms s x n+finiteAtoms s x e : FiniteMeasure X) : Measure X).restrict G ∧
    (finiteAtoms s x n : Measure X).restrict G ≤
      ((finiteAtoms s x p+finiteAtoms s x e : FiniteMeasure X) : Measure X).restrict G
  rw [finiteAtoms_add_weights,finiteAtoms_add_weights]
  constructor <;> apply finiteAtoms_restrict_mono s x _ _ hG
  · intro a ha hx
    by_cases hg : Good a
    · rw [hgood a ha hx hg,show e a=0 by simp [e,hg],add_zero]
    · rw [← hbad a hg]
      exact le_add_left (le_add_right le_rfl)
  · intro a ha hx
    by_cases hg : Good a
    · rw [hgood a ha hx hg,show e a=0 by simp [e,hg],add_zero]
    · rw [← hbad a hg]
      exact le_add_left (le_add_left le_rfl)

end AtomicError

#print axioms tuple_mobius_coeff_exact
#print axioms actual_tuple_small_mobius_zero
#print axioms actual_tuple_correction_mobius_zero
#print axioms atomic_mobius_local_error
end GreavesMertens

#print axioms GreavesMertens.finiteAtoms_sum_weights

#print axioms GreavesMertens.finiteAtoms_add_weights
