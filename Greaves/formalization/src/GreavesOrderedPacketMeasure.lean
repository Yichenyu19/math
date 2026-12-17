import GreavesSignRetention
import GreavesPacketCompactExtraction
import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin

/-! Actual ordered coordinates for every positive and negative
packet window. A size-k unordered packet is counted exactly k!
times before the literal 1/k! normalization in continuous kernels. -/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Topology ENNReal NNReal

namespace GreavesMertens

noncomputable def finiteAtom {X : Type*} [MeasurableSpace X] (x : X) : FiniteMeasure X :=
  ⟨Measure.dirac x,inferInstance⟩

noncomputable def finiteAtoms {I X : Type*} [MeasurableSpace X]
    (s : Finset I) (x : I → X) (w : I → ℝ≥0) : FiniteMeasure X :=
  ∑ i ∈ s, w i • finiteAtom (x i)

theorem finiteAtoms_apply {I X : Type*} [MeasurableSpace X]
    (s : Finset I) (x : I → X) (w : I → ℝ≥0) {A : Set X} (hA : MeasurableSet A) :
    (finiteAtoms s x w : Measure X) A = ∑ i ∈ s, A.indicator (fun _ => (w i : ℝ≥0∞)) (x i) := by
  classical
  unfold finiteAtoms
  rw [FiniteMeasure.toMeasure_sum,Measure.coe_finsetSum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [FiniteMeasure.toMeasure_smul,Measure.smul_apply]
  change (w i) • Measure.dirac (x i) A = _
  rw [Measure.dirac_apply' _ hA]
  simp [Set.indicator_apply,ENNReal.smul_def]

theorem finiteAtoms_mass {I X : Type*} [MeasurableSpace X]
    (s : Finset I) (x : I → X) (w : I → ℝ≥0) :
    (finiteAtoms s x w).mass = ∑ i ∈ s, w i := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass,finiteAtoms_apply s x w MeasurableSet.univ]
  simp only [Set.indicator_univ,ENNReal.ofNNReal_finsetSum]

theorem finiteAtoms_supported {I X : Type*} [MeasurableSpace X]
    (s : Finset I) (x : I → X) (w : I → ℝ≥0) {A : Set X} (hA : MeasurableSet A)
    (h : ∀ i ∈ s, x i ∈ A) : finiteAtoms s x w Aᶜ = 0 := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,finiteAtoms_apply s x w hA.compl,ENNReal.coe_zero]
  exact Finset.sum_eq_zero (fun i hi => Set.indicator_of_notMem (show x i ∉ Aᶜ from fun hp => hp (h i hi)) _)

/-- The labels of the k positions of T in an arbitrary permutation.
No repeated small atom can occur. -/
noncomputable def orderedLabels (T : Finset ℕ) {k : ℕ} (h : T.card = k)
    (σ : Equiv.Perm (Fin k)) (i : Fin k) : ℕ :=
  ((T.orderIsoOfFin h) (σ i)).val

theorem orderedLabels_injective (T : Finset ℕ) {k : ℕ} (h : T.card = k)
    (σ : Equiv.Perm (Fin k)) : Function.Injective (orderedLabels T h σ) := by
  intro i j hij
  apply σ.injective
  apply (T.orderIsoOfFin h).injective
  exact Subtype.ext hij

theorem orderedLabels_range (T : Finset ℕ) {k : ℕ} (h : T.card = k)
    (σ : Equiv.Perm (Fin k)) :
    Finset.univ.image (orderedLabels T h σ) = T := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact ((T.orderIsoOfFin h) (σ i)).property
  · intro hp
    let i := σ.symm ((T.orderIsoOfFin h).symm ⟨p,hp⟩)
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
    simp only [orderedLabels,i,Equiv.apply_symm_apply,OrderIso.apply_symm_apply]

/-- Exact distinct ordered-tuple cover of the finite arithmetic
packets, as an equivalence for individual k-element fibers. -/
noncomputable def orderedPacketFiberEquiv (T : Finset ℕ) {k : ℕ} (h : T.card = k) :
    Equiv.Perm (Fin k) ≃
      {f : Fin k → ℕ // Function.Injective f ∧ Finset.univ.image f = T} := by
  classical
  let e := T.orderIsoOfFin h
  let F (z : {f : Fin k → ℕ // Function.Injective f ∧ Finset.univ.image f = T}) (i : Fin k) : T :=
    ⟨z.val i,(congrArg (fun A : Finset ℕ => z.val i ∈ A) z.property.2).mp
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  have hF z : Function.Bijective (F z) := by
    refine ⟨fun i j hij => z.property.1 (congrArg Subtype.val hij),?_⟩
    intro p
    have hp := (congrArg (fun A : Finset ℕ => p.val ∈ A) z.property.2).mpr p.property
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hp
    exact ⟨i,Subtype.ext hi⟩
  refine
    { toFun := fun σ => ⟨orderedLabels T h σ,orderedLabels_injective T h σ,orderedLabels_range T h σ⟩
      invFun := fun z => (Equiv.ofBijective (F z) (hF z)).trans e.symm.toEquiv
      left_inv := ?_
      right_inv := ?_ }
  · intro σ
    apply Equiv.ext
    intro i
    change e.symm (F ⟨orderedLabels T h σ,orderedLabels_injective T h σ,orderedLabels_range T h σ⟩ i) = σ i
    apply e.injective
    simp only [OrderIso.apply_symm_apply]
    exact Subtype.ext rfl
  · intro z
    apply Subtype.ext
    funext i
    change (e (e.symm (F z i))).val = z.val i
    rw [OrderIso.apply_symm_apply]

/-- Sum over k-packets, then over every permutation; the weights
here are one of the positive/negative Jordan-component weights,
not the sign of the limit measure. -/
noncomputable def orderedPacketPositiveMeasure (S : Finset ℕ) (x : ℕ → ℝ) (k : ℕ)
    (f : Finset ℕ → ℝ) : FiniteMeasure (Fin k → ℝ) :=
  ∑ T ∈ (S.powersetCard k).attach,
    finiteAtoms (Finset.univ : Finset (Equiv.Perm (Fin k)))
      (fun σ i => x (orderedLabels T.val (Finset.mem_powersetCard.mp T.property).2 σ i))
      (fun _ => (f T.val).toNNReal)

theorem finiteMeasure_mass_sum {ι Ω : Type*} [MeasurableSpace Ω] (I : Finset ι) (μ : ι → FiniteMeasure Ω) :
    (∑ i ∈ I, μ i).mass = ∑ i ∈ I, (μ i).mass := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass,FiniteMeasure.toMeasure_sum,Measure.coe_finsetSum,Finset.sum_apply,
    ENNReal.ofNNReal_finsetSum]
  exact Finset.sum_congr rfl (fun i _ => FiniteMeasure.ennreal_mass.symm)

theorem orderedPacketPositiveMeasure_mass (S : Finset ℕ) (x : ℕ → ℝ) (k : ℕ)
    (f : Finset ℕ → ℝ) :
    (orderedPacketPositiveMeasure S x k f).mass =
      (k.factorial : ℝ≥0) * ∑ T ∈ S.powersetCard k, (f T).toNNReal := by
  unfold orderedPacketPositiveMeasure
  rw [finiteMeasure_mass_sum]
  simp_rw [finiteAtoms_mass,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  rw [← Finset.mul_sum]
  congr 1
  exact Finset.sum_attach (S.powersetCard k) (fun T => (f T).toNNReal)

theorem orderedPacketPositiveMeasure_supported (S : Finset ℕ) (x : ℕ → ℝ) (k : ℕ)
    (f : Finset ℕ → ℝ) (a b : ℝ) (hx : ∀ p ∈ S, x p ∈ Set.Icc a b) :
    orderedPacketPositiveMeasure S x k f
      (Set.pi Set.univ (fun _ : Fin k => Set.Icc a b))ᶜ = 0 := by
  classical
  let K := Set.pi Set.univ (fun _ : Fin k => Set.Icc a b)
  have hK : MeasurableSet K := MeasurableSet.pi Set.countable_univ (fun _i _ => measurableSet_Icc)
  apply ENNReal.coe_injective
  unfold orderedPacketPositiveMeasure
  rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,FiniteMeasure.toMeasure_sum,
    Measure.coe_finsetSum,Finset.sum_apply,ENNReal.coe_zero]
  apply Finset.sum_eq_zero
  intro T hT
  have hsup := finiteAtoms_supported (Finset.univ : Finset (Equiv.Perm (Fin k)))
    (fun σ i => x (orderedLabels T.val (Finset.mem_powersetCard.mp T.property).2 σ i))
    (fun _ => (f T.val).toNNReal) hK (fun σ hσ i hi => by
      apply hx
      apply (Finset.mem_powersetCard.mp T.property).1
      exact ((T.val.orderIsoOfFin (Finset.mem_powersetCard.mp T.property).2) (σ i)).property)
  rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,hsup,ENNReal.coe_zero]

#print axioms orderedLabels_range
#print axioms orderedPacketFiberEquiv
#print axioms orderedPacketPositiveMeasure_mass
#print axioms orderedPacketPositiveMeasure_supported
end GreavesMertens
