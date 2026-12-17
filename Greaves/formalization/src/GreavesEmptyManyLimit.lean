import GreavesEmptyMarkAxis
import GreavesMarkDiagonal

/-! Positive empty-kernel mass versus any fixed number of large marks. -/
noncomputable section
namespace GreavesMertens
open Set Finset Filter MeasureTheory TopologicalSpace
open scoped BigOperators Topology ENNReal NNReal
set_option maxHeartbeats 2800000

theorem tuple_injective_open {I : Type*} [Fintype I] :
    IsOpen {z : I → ℝ | Function.Injective z} := by
  classical
  have he : {z : I → ℝ | Function.Injective z} =
      ⋂ p : {p : I × I // p.1 ≠ p.2}, {z : I → ℝ | z p.val.1 ≠ z p.val.2} := by
    ext z; simp only [Set.mem_setOf_eq,Set.mem_iInter]
    constructor
    · intro h p he; exact p.property (h he)
    · intro h i j he; by_contra hn; exact h ⟨(i,j),hn⟩ he
  rw [he]
  exact isOpen_iInter_of_finite fun p => isOpen_ne_fun (continuous_apply p.val.1) (continuous_apply p.val.2)

def emptyManyWindow (k : ℕ) (ε : ℝ) : Set (Fin k → ℝ) :=
  {z | Function.Injective z ∧ 1+ε < ∑ i,z i}

theorem emptyManyWindow_open (k : ℕ) (ε : ℝ) : IsOpen (emptyManyWindow k ε) := by
  exact tuple_injective_open.inter (isOpen_lt continuous_const (continuous_finset_sum _ fun i _ => continuous_apply i))

theorem finiteAtoms_univ_subtype {X : Type*} [MeasurableSpace X]
    (S : Finset ℕ) (loc : ℕ → X) (w : ℕ → ℝ≥0) :
    finiteAtoms (univ : Finset ↥S) (fun p => loc p.val) (fun p => w p.val) = finiteAtoms S loc w := by
  unfold finiteAtoms
  rw [← sum_attach S]
  rfl

theorem finiteAtoms_smul_weight {A X : Type*} [MeasurableSpace X]
    (S : Finset A) (loc : A → X) (w : A → ℝ≥0) (m : ℝ≥0) :
    m • finiteAtoms S loc w = finiteAtoms S loc (fun a => m*w a) := by
  unfold finiteAtoms
  simp only [smul_sum,mul_smul]

theorem actual_empty_many_order {D h₀ B δ : ℝ} (hD : 1 < D)
    (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ) (h : PrimeSignData D h₀ B δ S E θ c)
    (k : ℕ) {ε : ℝ} (hδ : δ ≤ ε) (hB : (k:ℝ) < B) :
    let m := actualMarkAxis D S E θ
    let g := actualEmptyMarkAxis D S E θ c true
    let ρ := fun _ : Fin k => m
    let P : FiniteMeasure (Fin k → ℝ) :=
      (signedWeight true (coefficientKernel c ∅)).toNNReal • FiniteMeasure.pi ρ
    let Q := ∑ i : Fin k, axisInsertion ρ i g
    (P : Measure _).restrict (emptyManyWindow k ε) ≤ (Q : Measure _).restrict (emptyManyWindow k ε) := by
  classical
  let Y := largePrimes D S E
  let loc (p : ↥Y) := largeParameter D p.val
  let w (p : ↥Y) := (θ p.val).toNNReal
  let g (p : ↥Y) := packetCorrection c p.val ∅
  dsimp only
  have hm : actualMarkAxis D S E θ = finiteAtoms (univ : Finset ↥Y) loc w :=
    (finiteAtoms_univ_subtype Y (largeParameter D) (fun q => (θ q).toNNReal)).symm
  have hg : actualEmptyMarkAxis D S E θ c true =
      finiteAtoms (univ : Finset ↥Y) loc (fun q => w q*(signedWeight true (g q)).toNNReal) :=
    (finiteAtoms_univ_subtype Y (largeParameter D) (fun p =>
      (θ p).toNNReal*(signedWeight true (packetCorrection c p ∅)).toNNReal)).symm
  rw [hm,hg,finiteAtoms_indexed_pi,finiteAtoms_smul_weight]
  simp_rw [atomic_axisInsertion (fun _ => loc) (fun _ => w) g]
  rw [atoms_sum_weights]
  apply finiteAtoms_restrict_mono _ _ _ _ (emptyManyWindow_open k ε).measurableSet
  intro z hz hG
  have hinj : Function.Injective (fun i => (z i).val) := fun a b he => hG.1 (congrArg (largeParameter D) he)
  let q : Fin k ↪ ℕ := ⟨fun i => (z i).val,hinj⟩
  have hC := ordered_empty_correction_bound hD S E θ c h q (fun i => (z i).property) hδ hB hG.2
  have hP := posPart_le_sum_posPart_of _ (fun i => g (z i)) hC
  have he : ∀ r : ℝ, ((signedWeight true r).toNNReal : ℝ) = posPart r :=
    fun r => Real.coe_toNNReal _ (signedWeight_bounds true r).1
  have hW : (signedWeight true (coefficientKernel c ∅)).toNNReal ≤
      ∑ i, (signedWeight true (g (z i))).toNNReal := by
    exact_mod_cast (show ((signedWeight true (coefficientKernel c ∅)).toNNReal : ℝ) ≤
        ∑ i, ((signedWeight true (g (z i))).toNNReal : ℝ) by simpa only [he] using hP)
  rw [← mul_sum,mul_comm]
  exact mul_le_mul_of_nonneg_left hW (by positivity)

theorem finite_axis_sum_rnDeriv {I X : Type*} [MeasurableSpace X] (J : Finset I)
    (P : I → FiniteMeasure X) (ρ : Measure X) [SigmaFinite ρ] :
    ∀ᵐ z ∂ρ, (((∑ i ∈ J,P i : FiniteMeasure X) : Measure X).rnDeriv ρ z).toReal =
      ∑ i ∈ J, ((P i : Measure X).rnDeriv ρ z).toReal := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    filter_upwards [Measure.rnDeriv_zero ρ] with z hz
    simpa only [Finset.sum_empty,FiniteMeasure.toMeasure_zero,hz,Pi.zero_apply,ENNReal.toReal_zero]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi,FiniteMeasure.toMeasure_add]
    filter_upwards [ih,Measure.rnDeriv_add (P i : Measure X) ((∑ j ∈ s,P j : FiniteMeasure X) : Measure X) ρ,
      Measure.rnDeriv_ne_top (P i : Measure X) ρ,
      Measure.rnDeriv_ne_top ((∑ j ∈ s,P j : FiniteMeasure X) : Measure X) ρ] with z hz ha h₁ h₂
    rw [ha,Pi.add_apply,ENNReal.toReal_add h₁ h₂,hz]

theorem OrderedDefectLimits.empty_many_slack {s : ActualR36DefectSequence} (L : OrderedDefectLimits s)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ b ∂Measure.pi (fun _ : Fin k => markPrimeReference), b ∈ emptyManyWindow k ε →
      L.u true 0 Fin.elim0 ≤ ∑ i, L.v true (b i) 0 Fin.elim0 := by
  classical
  let base (j : ℕ) (_ : Fin k) := actualMarkAxis (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j)
  let bg (_ : Fin k) := markAxisLimit
  let A (j : ℕ) := actualEmptyMarkAxis (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j) (s.coefficients j) true
  let a := (L.C 0 true).map zeroMarkCoord
  let m (j : ℕ) := (actualSmallOrdered (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j) (s.coefficients j) 0 true).mass
  let mLim := (L.U 0 true).mass
  let P (j : ℕ) := m j • FiniteMeasure.pi (base j)
  let Q (j : ℕ) := ∑ i, axisInsertion (base j) i (A j)
  let PLim : FiniteMeasure (Fin k → ℝ) := mLim • FiniteMeasure.pi bg
  let QLim : FiniteMeasure (Fin k → ℝ) := ∑ i, axisInsertion bg i a
  let R := Measure.pi (fun _ : Fin k => markPrimeReference)
  let Rf := FiniteMeasure.pi bg
  have hRf : (Rf : Measure _) = R := by simp only [Rf,FiniteMeasure.toMeasure_pi,bg,markAxisLimit_toMeasure,R]
  have hB (i : Fin k) : Tendsto (fun j => base j i) L.V (𝓝 (bg i)) :=
    (actualMarkAxis_tendsto s).mono_left L.refines
  have hA := L.actualEmptyMarkAxis_tendsto true
  have hm := (L.small_tendsto 0 true).mass
  have hP : Tendsto P L.V (𝓝 PLim) := hm.smul (finiteMeasure_pi_tendsto_general hB)
  have hQ : Tendsto Q L.V (𝓝 QLim) :=
    tendsto_finsetSum univ (fun i _ => axisInsertion_tendsto base bg hB i A a hA)
  have hOr : ∀ᶠ j in (L.V : Filter ℕ), ((P j + 0 : FiniteMeasure _) : Measure _).restrict (emptyManyWindow k ε) ≤
      ((Q j + 0 : FiniteMeasure _) : Measure _).restrict (emptyManyWindow k ε) := by
    apply Filter.Eventually.filter_mono L.refines
    filter_upwards [tendsto_defectVanishing.eventually (gt_mem_nhds hε),
      tendsto_defectCutoff.eventually (eventually_gt_atTop (k:ℝ))] with j hd hB'
    have hj : (1:ℝ) < s.D j := by exact_mod_cast lt_of_lt_of_le (by decide : (1:ℕ) < 2) (s.D_large j)
    have hmass : m j = (signedWeight true (coefficientKernel (s.coefficients j) ∅)).toNNReal := by
      unfold m actualSmallOrdered
      rw [zero_tuple_law_mass]
      simp [packetWeight]
    simpa only [add_zero,P,hmass,base,Q,A] using actual_empty_many_order hj (s.deleted j) (s.exceptions j) (s.probabilities j)
      (s.coefficients j) (s.normalized j).1 k hd.le hB'
  have hh := signed_weak_local_density_order (F := (L.V : Filter ℕ)) (emptyManyWindow_open k ε)
    P (fun _ => 0) Q (fun _ => 0) PLim 0 QLim 0 hP tendsto_const_nhds hQ tendsto_const_nhds hOr R
  have hPR : ∀ᵐ z ∂R, (PLim : Measure _).rnDeriv R z = mLim := by
    have hconst : (PLim : Measure _) = 0+R.withDensity (fun _ => (mLim:ℝ≥0∞)) := by
      change (((mLim • Rf : FiniteMeasure (Fin k → ℝ)) : Measure (Fin k → ℝ))) = _
      rw [zero_add,FiniteMeasure.toMeasure_smul,hRf,withDensity_const]
      rfl
    exact (Measure.eq_rnDeriv measurable_const Measure.MutuallySingular.zero_left hconst).symm
  have hAxis (i : Fin k) :
      ∀ᵐ z ∂R, ((axisInsertion bg i a : Measure _).rnDeriv R z).toReal = L.v true (z i) 0 Fin.elim0 := by
    have h1 := finite_axis_rnDeriv bg a i
    have hR : (Measure.pi fun j => (bg j : Measure ℝ)) = R := by simp [bg,R,markAxisLimit_toMeasure]
    rw [hR] at h1
    have h2 := (Measure.quasiMeasurePreserving_eval (fun _ : Fin k => markPrimeReference) i).ae
      (L.emptyMark_axis_density true)
    filter_upwards [h1,h2] with z ha hb
    unfold axisInsertion
    rw [ha]
    change ((a : Measure ℝ).rnDeriv (markAxisLimit : Measure ℝ) (z i)).toReal = _
    rw [markAxisLimit_toMeasure]
    exact hb
  have hAA : ∀ᵐ z ∂R, ∀ i, ((axisInsertion bg i a : Measure _).rnDeriv R z).toReal = L.v true (z i) 0 Fin.elim0 :=
    ae_all_iff.mpr hAxis
  filter_upwards [hh,hPR,finite_axis_sum_rnDeriv univ (fun i => axisInsertion bg i a) R,
    hAA,Measure.rnDeriv_zero R] with b hab hb hsum ha hz hbG
  have ht := hab hbG
  rw [FiniteMeasure.toMeasure_zero,hz,Pi.zero_apply,ENNReal.toReal_zero,sub_zero,sub_zero,hb] at ht
  have hs : ((QLim : Measure _).rnDeriv R b).toReal = ∑ i,L.v true (b i) 0 Fin.elim0 :=
    hsum.trans (sum_congr rfl (fun i _ => ha i))
  rw [hs] at ht
  rw [L.emptySmall_mass_density true]
  exact ht

theorem OrderedDefectLimits.empty_many {s : ActualR36DefectSequence} (L : OrderedDefectLimits s) (k : ℕ) :
    ∀ᵐ b ∂Measure.pi (fun _ : Fin k => markPrimeReference), 1 < ∑ i,b i →
      L.u true 0 Fin.elim0 ≤ ∑ i, L.v true (b i) 0 Fin.elim0 := by
  have hh : ∀ᵐ b ∂Measure.pi (fun _ : Fin k => markPrimeReference),
      ∀ n : ℕ, b ∈ emptyManyWindow k (defectVanishing n) →
        L.u true 0 Fin.elim0 ≤ ∑ i,L.v true (b i) 0 Fin.elim0 :=
    ae_all_iff.mpr (fun n => L.empty_many_slack k (defectVanishing_bounds n).1)
  filter_upwards [hh,nonatomic_pi_injective (I := Fin k) markPrimeReference] with b hb hi hSum
  have h := tendsto_defectVanishing.eventually (gt_mem_nhds (show 0 < (∑ i,b i)-1 by linarith))
  obtain ⟨n,hn⟩ := h.exists
  exact hb n ⟨hi,by linarith⟩

end GreavesMertens
#print axioms GreavesMertens.actual_empty_many_order
#print axioms GreavesMertens.OrderedDefectLimits.empty_many
