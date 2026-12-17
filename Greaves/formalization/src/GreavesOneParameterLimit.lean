import GreavesAtomicMarks
import GreavesOrderedAtomicComparison
import GreavesDefectLimits

/-! The actual singleton constraint passes on every open strict mark
window and then by countable exhaustion. -/
noncomputable section
namespace GreavesMertens
open Set Finset MeasureTheory Filter
open scoped BigOperators Topology ENNReal NNReal
set_option maxHeartbeats 2800000

def oneParameterWindow (ε : ℝ) : Set (ℝ × (Fin 1 → ℝ)) :=
  {z | z.2 0+ε < z.1}

theorem oneParameterWindow_open (ε : ℝ) : IsOpen (oneParameterWindow ε) :=
  isOpen_lt ((continuous_apply 0 |>.comp continuous_snd).add continuous_const) continuous_fst

theorem actual_correction_one_as_atoms {D h₀ B δ : ℝ} (S E : Finset ℕ) (θ : ℕ → ℝ)
    (c : Finset ℕ → ℝ) (h : PrimeSignData D h₀ B δ S E θ c) (σ : Bool) :
    let X := smallPrimes D S E
    let Y := largePrimes D S E
    actualCorrectionOrdered D S E θ c 1 σ =
      finiteAtoms (Y ×ˢ X)
        (fun z => (largeParameter D z.1,fun _ : Fin 1 => primePosition D z.2))
        (fun z => (θ z.1).toNNReal*((odds θ z.2).toNNReal*
          (signedWeight σ (packetCorrection c z.1 {z.2})).toNNReal)) := by
  classical
  let X := smallPrimes D S E
  let Y := largePrimes D S E
  have hw (p : ℕ) (hp : p ∈ X) : 0 ≤ odds θ p :=
    (odds_nonneg_retained S E θ h.prob p (mem_filter.mp hp).1).1
  apply Subtype.ext
  apply Measure.ext
  intro A hA
  change ((∑ q ∈ Y, (θ q).toNNReal •
    ((orderedPacketPositiveMeasure X (primePosition D) 1
      (fun T => packetWeight (odds θ) T*signedWeight σ (packetCorrection c q T))).map
      (fun z => (1-primePosition D q,z))) : FiniteMeasure _) : Measure _) A = _
  simp_rw [ordered_singleton_atoms X (primePosition D) (odds θ) _ σ hw]
  have hMap (q : ℕ) := finiteAtoms_map X (fun p (_ : Fin 1) => primePosition D p)
    (fun p => (odds θ p).toNNReal * (signedWeight σ (packetCorrection c q {p})).toNNReal)
    (fun z : Fin 1 → ℝ => (1-primePosition D q,z)) (measurable_const.prodMk measurable_id)
  simp_rw [hMap]
  change ((∑ q ∈ Y, (θ q).toNNReal • finiteAtoms X
    (fun p => (largeParameter D q,fun _ : Fin 1 => primePosition D p))
    (fun p => (odds θ p).toNNReal*(signedWeight σ (packetCorrection c q {p})).toNNReal) : FiniteMeasure _) :
      Measure (ℝ × (Fin 1 → ℝ))) A =
    (finiteAtoms (Y ×ˢ X)
        (fun z => (largeParameter D z.1,fun _ : Fin 1 => primePosition D z.2))
        (fun z => (θ z.1).toNNReal*((odds θ z.2).toNNReal*
          (signedWeight σ (packetCorrection c z.1 {z.2})).toNNReal)) : Measure (ℝ × (Fin 1 → ℝ))) A
  rw [FiniteMeasure.toMeasure_sum,Measure.coe_finsetSum,Finset.sum_apply,
    finiteAtoms_apply _ _ _ hA,Finset.sum_product]
  apply sum_congr rfl
  intro q hq
  rw [FiniteMeasure.toMeasure_smul,Measure.smul_apply,finiteAtoms_apply _ _ _ hA]
  simp only [ENNReal.smul_def,smul_eq_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro p hp
  by_cases hk : (1-primePosition D q,fun _ : Fin 1 => primePosition D p) ∈ A
  · simp [hk,largeParameter]
  · simp [hk,largeParameter]

theorem actual_one_parameter_order {D h₀ B δ : ℝ} (hD : 1 < D)
    (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ)
    (h : PrimeSignData D h₀ B δ S E θ c) {ε : ℝ} (hδ : δ ≤ ε) (hB : 2 < B) :
    let P := (actualMarkAxis D S E θ).prod (actualSmallOrdered D S E θ c 1 true)
    let N := (actualMarkAxis D S E θ).prod (actualSmallOrdered D S E θ c 1 false)
    (P : Measure (ℝ × (Fin 1 → ℝ))).restrict (oneParameterWindow ε) ≤
      ((actualCorrectionOrdered D S E θ c 1 true + N : FiniteMeasure _) : Measure _).restrict (oneParameterWindow ε) := by
  let X := smallPrimes D S E
  let Y := largePrimes D S E
  have hw (p : ℕ) (hp : p ∈ X) : 0 ≤ odds θ p :=
    (odds_nonneg_retained S E θ h.prob p (mem_filter.mp hp).1).1
  have hU (σ : Bool) : actualSmallOrdered D S E θ c 1 σ =
      finiteAtoms X (fun p (_ : Fin 1) => primePosition D p)
        (fun p => (odds θ p).toNNReal*(signedWeight σ (coefficientKernel c {p})).toNNReal) :=
    ordered_singleton_atoms X (primePosition D) (odds θ) (coefficientKernel c) σ hw
  dsimp only
  rw [actual_correction_one_as_atoms S E θ c h true,hU true,hU false]
  unfold actualMarkAxis
  rw [finiteAtoms_binary_product,finiteAtoms_binary_product]
  rw [atoms_add_weights]
  apply finiteAtoms_restrict_mono _ _ _ _ (oneParameterWindow_open ε).measurableSet
  intro z hz hzG
  obtain ⟨hq,hp⟩ := mem_product.mp hz
  have hh := ordered_one_singleton_bound hD S E θ c h hp hq hδ hB hzG
  have hDiff := signedWeight_toNNReal_diff (coefficientKernel c {z.2})
  have hRight : packetCorrection c z.1 {z.2} ≤ signedWeight true (packetCorrection c z.1 {z.2}) :=
    le_max_left _ _
  have hRight' := Real.coe_toNNReal (signedWeight true (packetCorrection c z.1 {z.2}))
    (signedWeight_bounds true _).1
  have hW :
      (signedWeight true (coefficientKernel c {z.2})).toNNReal ≤
        (signedWeight true (packetCorrection c z.1 {z.2})).toNNReal +
          (signedWeight false (coefficientKernel c {z.2})).toNNReal := by
    exact_mod_cast (show ((signedWeight true (coefficientKernel c {z.2})).toNNReal : ℝ) ≤
        ((signedWeight true (packetCorrection c z.1 {z.2})).toNNReal : ℝ) +
          ((signedWeight false (coefficientKernel c {z.2})).toNNReal : ℝ) by
      linarith only [hh,hDiff,hRight,hRight'])
  have hm := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ (θ z.1).toNNReal*(odds θ z.2).toNNReal)
  simpa only [mul_add,mul_assoc] using hm

theorem OrderedDefectLimits.one_parameter_slack {s : ActualR36DefectSequence} (L : OrderedDefectLimits s)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ z ∂orderedCorrectionReference 1, z.2 0+ε < z.1 →
      L.d 1 z.2 ≤ L.v true z.1 1 z.2 := by
  let m (j : ℕ) := actualMarkAxis (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j)
  let U (j : ℕ) (σ : Bool) := actualSmallOrdered (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j) (s.coefficients j) 1 σ
  let C (j : ℕ) (σ : Bool) := actualCorrectionOrdered (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j) (s.coefficients j) 1 σ
  let ρ := orderedCorrectionReference 1
  have hM := (actualMarkAxis_tendsto s).mono_left L.refines
  have hP := finite_positive_products_tendsto hM (L.small_tendsto 1 true)
  have hN := finite_positive_products_tendsto hM (L.small_tendsto 1 false)
  have hOr : ∀ᶠ j in (L.V : Filter ℕ), (( (m j).prod (U j true) + 0 : FiniteMeasure _) : Measure _).restrict
      (oneParameterWindow ε) ≤ ((C j true + (m j).prod (U j false) : FiniteMeasure _) : Measure _).restrict
      (oneParameterWindow ε) := by
    apply Filter.Eventually.filter_mono L.refines
    filter_upwards [tendsto_defectVanishing.eventually (gt_mem_nhds hε),
      tendsto_defectCutoff.eventually (eventually_gt_atTop (2:ℝ))] with j hδ hB
    have hj : (1:ℝ) < s.D j := by exact_mod_cast lt_of_lt_of_le (by decide : (1:ℕ) < 2) (s.D_large j)
    simpa only [add_zero] using actual_one_parameter_order hj (s.deleted j) (s.exceptions j) (s.probabilities j)
      (s.coefficients j) (s.normalized j).1 hδ.le hB
  have h := signed_weak_local_density_order (F := (L.V : Filter ℕ)) (oneParameterWindow_open ε)
    (fun j => (m j).prod (U j true)) (fun j => (m j).prod (U j false)) (fun j => C j true)
    (fun _ => 0) (markAxisLimit.prod (L.U 1 true)) (markAxisLimit.prod (L.U 1 false)) (L.C 1 true) 0
    hP hN (L.corr_tendsto 1 true) tendsto_const_nhds hOr ρ
  have hR (σ : Bool) :
      ∀ᵐ z ∂ρ, (markAxisLimit.prod (L.U 1 σ) : Measure _).rnDeriv ρ z =
        (L.U 1 σ : Measure _).rnDeriv (orderedSmallReference 1) z.2 := by
    change ∀ᵐ z ∂markPrimeReference.prod (orderedSmallReference 1),
      ((markAxisLimit : Measure ℝ).prod (L.U 1 σ : Measure _)).rnDeriv
        (markPrimeReference.prod (orderedSmallReference 1)) z =
      (L.U 1 σ : Measure _).rnDeriv (orderedSmallReference 1) z.2
    rw [markAxisLimit_toMeasure]
    haveI : IsFiniteMeasure markPrimeReference := markAxisLimit_toMeasure ▸ markAxisLimit.property
    filter_upwards [packet_product_rnDeriv markPrimeReference markPrimeReference
      (L.U 1 σ : Measure _) (orderedSmallReference 1),
      Measure.quasiMeasurePreserving_fst.ae (Measure.rnDeriv_self markPrimeReference)] with z hz h1
    rw [hz,h1,one_mul]
  filter_upwards [h,hR true,hR false,Measure.rnDeriv_zero ρ] with z hz hp hn hzero hG
  have ht := hz hG
  rw [hp,hn,FiniteMeasure.toMeasure_zero,hzero,Pi.zero_apply,ENNReal.toReal_zero,sub_zero] at ht
  exact ht

theorem OrderedDefectLimits.one_parameter {s : ActualR36DefectSequence} (L : OrderedDefectLimits s) :
    ∀ᵐ z ∂orderedCorrectionReference 1, z.2 0 < z.1 → L.d 1 z.2 ≤ L.v true z.1 1 z.2 := by
  have hAll : ∀ᵐ z ∂orderedCorrectionReference 1,
      ∀ n : ℕ, z.2 0+defectVanishing n < z.1 → L.d 1 z.2 ≤ L.v true z.1 1 z.2 := by
    rw [ae_all_iff]
    exact fun n => L.one_parameter_slack (defectVanishing_bounds n).1
  filter_upwards [hAll] with z hz hLT
  have h := tendsto_defectVanishing.eventually (gt_mem_nhds (show 0 < z.1-z.2 0 by linarith))
  obtain ⟨n,hn⟩ := h.exists
  exact hz n (by linarith)

end GreavesMertens
#print axioms GreavesMertens.actual_one_parameter_order
#print axioms GreavesMertens.OrderedDefectLimits.one_parameter
