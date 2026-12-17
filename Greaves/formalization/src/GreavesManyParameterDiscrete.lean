import GreavesEmptyManyLimit

/-! On the singleton/marked product, only the freely supplied small
coordinate is truncated; on the open comparison window both formulas
are the same, while the selected singleton law itself is unchanged. -/
noncomputable section
namespace GreavesMertens
open Set Finset Filter MeasureTheory TopologicalSpace
open scoped BigOperators Topology ENNReal NNReal
set_option maxHeartbeats 2600000

def singletonAxis (D : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ)
    (σ : Bool) : FiniteMeasure ℝ :=
  finiteAtoms (smallPrimes D S E) (primePosition D)
    (fun p => (odds θ p).toNNReal*(signedWeight σ (coefficientKernel c {p})).toNNReal)

theorem singletonAxis_eq {D h₀ B δ : ℝ} (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ)
    (h : PrimeSignData D h₀ B δ S E θ c) (σ : Bool) :
    (actualSmallOrdered D S E θ c 1 σ).map (fun z => z 0) = singletonAxis D S E θ c σ := by
  unfold actualSmallOrdered singletonAxis
  have hw (p : ℕ) (hp : p ∈ smallPrimes D S E) : 0 ≤ odds θ p :=
    (odds_nonneg_retained S E θ h.prob p (mem_filter.mp hp).1).1
  rw [ordered_singleton_atoms (smallPrimes D S E) (primePosition D) (odds θ) (coefficientKernel c) σ hw]
  rw [finiteAtoms_map _ _ _ _ (measurable_pi_apply 0)]
  rfl

def manyWindow (k : ℕ) (a ε : ℝ) : Set (Option (Fin k) → ℝ) :=
  {z | a < z none ∧ Function.Injective (fun i => z (some i)) ∧
    (∀ i, z (some i) < z none) ∧ z none+ε < ∑ i,z (some i)}

theorem manyWindow_open (k : ℕ) (a ε : ℝ) : IsOpen (manyWindow k a ε) := by
  have hInj : IsOpen {z : Option (Fin k) → ℝ | Function.Injective (fun i => z (some i))} := by
    change IsOpen ((fun (z : Option (Fin k) → ℝ) (i : Fin k) => z (some i)) ⁻¹'
      {z : Fin k → ℝ | Function.Injective z})
    exact (tuple_injective_open (I := Fin k)).preimage (continuous_pi fun i => continuous_apply (some i))
  have hAbove : IsOpen {z : Option (Fin k) → ℝ | ∀ i,z (some i) < z none} := by
    rw [show {z : Option (Fin k) → ℝ | ∀ i,z (some i) < z none} =
      ⋂ i : Fin k, {z : Option (Fin k) → ℝ | z (some i) < z none} by ext z; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply (some i)) (continuous_apply none)
  exact (isOpen_lt continuous_const (continuous_apply none)).inter (hInj.inter (hAbove.inter
    (isOpen_lt ((continuous_apply none).add continuous_const)
      (continuous_finsetSum _ fun i _ => continuous_apply (some i)))))

def manyAxes (D : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ) (a : ℝ) (k : ℕ) :
    Option (Fin k) → FiniteMeasure ℝ
  | none => actualPrimeAtomWindow D a (1/2) S E θ true
  | some _ => actualMarkAxis D S E θ

theorem finiteAtoms_extend_subtype {X : Type*} [MeasurableSpace X] (A P : Finset ℕ)
    (hAP : A ⊆ P) (loc : ℕ → X) (w : ℕ → ℝ≥0) :
    finiteAtoms A loc w =
      finiteAtoms (univ : Finset ↥P) (fun p => loc p.val) (fun p => if p.val ∈ A then w p.val else 0) := by
  classical
  rw [finiteAtoms_univ_subtype P loc (fun p => if p ∈ A then w p else 0)]
  unfold finiteAtoms
  have he : P.filter (fun p => p ∈ A) = A := by
    ext p
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hAP h,h⟩⟩
  calc
    _ = ∑ p ∈ P.filter (fun p => p ∈ A),w p • finiteAtom (loc p) :=
      congrArg (fun s => ∑ p ∈ s,w p • finiteAtom (loc p)) he.symm
    _ = _ := by
      rw [sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases hp : p ∈ A <;> simp [hp]

theorem atomic_axisInsertion_general {I P X : Type*} [Fintype I] [DecidableEq I] [Fintype P] [MeasurableSpace X]
    (loc : I → P → X) (w : I → P → ℝ≥0) (f : P → ℝ≥0) (i : I) :
    axisInsertion (fun j => finiteAtoms univ (loc j) (w j)) i (finiteAtoms univ (loc i) f) =
    finiteAtoms (univ : Finset (I → P)) (fun p j => loc j (p j))
      (fun p => ∏ j, if j=i then f (p j) else w j (p j)) := by
  let w' (j : I) (p : P) := if j=i then f p else w j p
  have he : Function.update (fun j => finiteAtoms univ (loc j) (w j)) i
      (finiteAtoms univ (loc i) f) = fun j => finiteAtoms univ (loc j) (w' j) := by
    funext j
    by_cases h : j=i <;> simp [w',h]
  unfold axisInsertion
  rw [he,finiteAtoms_indexed_pi]

theorem actual_many_order {D h₀ B δ : ℝ} (hD : 1 < D)
    (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ) (h : PrimeSignData D h₀ B δ S E θ c)
    (k : ℕ) {a ε : ℝ} (ha : 0 < a) (hδ : δ ≤ ε) (hB : (k:ℝ)+1 < B) :
    let base := manyAxes D S E θ a k
    let P := axisInsertion base none (singletonAxis D S E θ c true)
    let Q := ∑ i : Fin k, axisInsertion base (some i) (actualEmptyMarkAxis D S E θ c true)
    (P : Measure _).restrict (manyWindow k a ε) ≤ (Q : Measure _).restrict (manyWindow k a ε) := by
  classical
  let R := retainedPrimes D S E
  let X := smallPrimes D S E
  let Y := largePrimes D S E
  let A := signBox D a (1/2) S E
  let loc (i : Option (Fin k)) (p : ↥R) := i.elim (primePosition D p.val) (fun _ => largeParameter D p.val)
  let w (i : Option (Fin k)) (p : ↥R) := i.elim
    (if p.val ∈ A then (odds θ p.val).toNNReal else 0)
    (fun _ => if p.val ∈ Y then (θ p.val).toNNReal else 0)
  let f (p : ↥R) := if p.val ∈ X then (odds θ p.val).toNNReal*
    (signedWeight true (coefficientKernel c {p.val})).toNNReal else 0
  let g (p : ↥R) := if p.val ∈ Y then (θ p.val).toNNReal*
    (signedWeight true (packetCorrection c p.val ∅)).toNNReal else 0
  have hXR : X ⊆ R := filter_subset _ _
  have hYR : Y ⊆ R := filter_subset _ _
  have hAR : A ⊆ R := fun p hp => ((signBox_mem hD (by norm_num : (1/2:ℝ) ≤ 1) S E p).mp hp).1
  have hBase : manyAxes D S E θ a k = fun i => finiteAtoms univ (loc i) (w i) := by
    funext i
    cases i with
    | none => exact finiteAtoms_extend_subtype A R hAR _ _
    | some i => exact finiteAtoms_extend_subtype Y R hYR _ _
  have hU : singletonAxis D S E θ c true = finiteAtoms univ (loc none) f :=
    finiteAtoms_extend_subtype X R hXR _ _
  have hG (i : Fin k) : actualEmptyMarkAxis D S E θ c true = finiteAtoms univ (loc (some i)) g :=
    finiteAtoms_extend_subtype Y R hYR _ _
  dsimp only
  rw [hBase,hU,atomic_axisInsertion_general]
  have hGGG : (∑ i : Fin k,axisInsertion (fun j => finiteAtoms univ (loc j) (w j))
      (some i) (actualEmptyMarkAxis D S E θ c true)) =
      ∑ i : Fin k, finiteAtoms (univ : Finset (Option (Fin k) → ↥R)) (fun p j => loc j (p j))
        (fun p => ∏ j, if j=some i then g (p j) else w j (p j)) := by
    apply sum_congr rfl
    intro i _
    rw [hG i]
    exact atomic_axisInsertion_general loc w g (some i)
  rw [hGGG,atoms_sum_weights]
  apply finiteAtoms_restrict_mono _ _ _ _ (manyWindow_open k a ε).measurableSet
  intro z hz hzG
  have hFG : w none (z none)*(signedWeight true (coefficientKernel c {(z none).val})).toNNReal = f (z none) := by
    have hp := hzG.1
    change a < primePosition D (z none).val at hp
    have heX : (z none).val ∈ X ↔ (z none).val ∈ A := by
      rw [signBox_mem hD (by norm_num) S E]
      exact ⟨fun h => ⟨(mem_filter.mp h).1,hp,(mem_filter.mp h).2⟩,
        fun h => mem_filter.mpr ⟨h.1,h.2.2⟩⟩
    by_cases hX : (z none).val ∈ X
    · simp [w,f,hX,heX.mp hX]
    · have hA : (z none).val ∉ A := fun h => hX (heX.mpr h)
      simp [w,f,hX,hA]
  have hGG (i : Fin k) : w (some i) (z (some i))*
      (signedWeight true (packetCorrection c (z (some i)).val ∅)).toNNReal = g (z (some i)) := by
    by_cases hY : (z (some i)).val ∈ Y <;> simp [w,g,hY]
  have hL (i : Option (Fin k)) (v : ℝ≥0) :
      (∏ j, if j=i then w j (z j)*v else w j (z j)) = (∏ j,w j (z j))*v := by
    let m (j : Option (Fin k)) := if j=i then v else 1
    have hm : (∏ j, m j) = v := by
      rw [prod_eq_single i]
      · simp [m]
      · intro j hj hji; simp [m,hji]
      · simp
    rw [← hm,← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    by_cases hji : j=i <;> simp [m,hji]
  have hProd0 : ∀ i : Option (Fin k), 0 ≤ w i (z i) := fun _ => zero_le
  have hL' :
      (∏ j, if j = none then f (z j) else w j (z j)) =
        (∏ j,w j (z j))*(signedWeight true (coefficientKernel c {(z none).val})).toNNReal := by
    rw [← hL none (signedWeight true (coefficientKernel c {(z none).val})).toNNReal]
    apply prod_congr rfl
    rintro (_|j) _ <;> simp [hFG]
  have hR' (i : Fin k) :
      (∏ j, if j = some i then g (z j) else w j (z j)) =
        (∏ j,w j (z j))*(signedWeight true (packetCorrection c (z (some i)).val ∅)).toNNReal := by
    rw [← hL (some i) (signedWeight true (packetCorrection c (z (some i)).val ∅)).toNNReal]
    apply prod_congr rfl
    intro j _
    by_cases hj : j=some i <;> simp [hj,hGG]
  rw [hL']
  simp_rw [hR',← mul_sum]
  by_cases hh : ∏ j,w j (z j) = 0
  · simp [hh]
  · have hweights (i : Option (Fin k)) : w i (z i) ≠ 0 := fun h =>
      hh (prod_eq_zero (mem_univ i) h)
    have hx : (z none).val ∈ X := by
      by_contra hn
      have hnA : (z none).val ∉ A := fun hA => hn (mem_filter.mpr
        ⟨hAR hA,((signBox_mem hD (by norm_num) S E _).mp hA).2.2⟩)
      exact hweights none (by simp [w,hnA])
    have hy (i : Fin k) : (z (some i)).val ∈ Y := by
      by_contra hn
      exact hweights (some i) (by simp [w,hn])
    let q : Fin k ↪ ℕ := ⟨fun i => (z (some i)).val,
      fun i j he => hzG.2.1 (congrArg (largeParameter D) he)⟩
    have hh' := ordered_many_singleton_bound hD S E θ c h hx q hy hδ hB hzG.2.2.1 hzG.2.2.2
    have hp := posPart_le_sum_posPart_of _ (fun i => packetCorrection c (q i) ∅) hh'
    have he (r : ℝ) : ((signedWeight true r).toNNReal : ℝ) = posPart r :=
      Real.coe_toNNReal _ (signedWeight_bounds true r).1
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (show ((signedWeight true (coefficientKernel c {(z none).val})).toNNReal : ℝ) ≤
      ∑ i, ((signedWeight true (packetCorrection c (q i) ∅)).toNNReal : ℝ) by
        simpa only [he] using hp)

end GreavesMertens
#print axioms GreavesMertens.singletonAxis_eq
#print axioms GreavesMertens.actual_many_order
