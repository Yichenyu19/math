import GreavesOddRightLoss
import GreavesMarkAlgebra

open MeasureTheory Set Filter GreavesSecondOrder
open scoped BigOperators ENNReal
namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 850000
local instance (n : ℕ) : SigmaFinite (positiveBox n) := by unfold positiveBox; infer_instance

abbrev palmWindow : Set ℝ := Ioo (1/2) 1
abbrev palmBand (h : ℝ) : Set ℝ := Ioo 1 (1+h)
abbrev palmBandAt (h x : ℝ) : Set ℝ := Ioo (1-x) (1+h-x)

def palmMass {n : ℕ} (C : (Fin n → ℝ) → ℝ≥0∞) (z : Fin n → ℝ) :=
  C z * ∏ i, ENNReal.ofReal (z i)⁻¹

def palmMark {n : ℕ} (h : ℝ) (C : (Fin n.succ → ℝ) → ℝ≥0∞)
    (z : Fin n.succ → ℝ) (i : Fin n.succ) : ℝ≥0∞ :=
  if z i ∈ palmWindow ∧ total z ∈ palmBand h
    then palmMass C z * ENNReal.ofReal (z i) else 0

def markedHead {n : ℕ} (C : (Fin n.succ → ℝ) → ℝ≥0∞) (x : ℝ) (z : Fin n → ℝ) :=
  C (Fin.cons x z)

def palmIntegrand {n : ℕ} (h : ℝ) (C : (Fin n.succ → ℝ) → ℝ≥0∞)
    (q : ℝ × (Fin n → ℝ)) : ℝ≥0∞ :=
  if total q.2 ∈ palmBandAt h q.1 then palmMass (markedHead C q.1) q.2 else 0

def palmBandOrder {n : ℕ} (h : ℝ) (C : (Fin n.succ → ℝ) → ℝ≥0∞) (x : ℝ) :=
  bandOrder (palmBandAt h x) n (markedHead C x) (undampedWeight n)

def palmOrderCost {n : ℕ} (h : ℝ) (C : (Fin n.succ → ℝ) → ℝ≥0∞) :=
  ∫⁻ x in palmWindow, palmBandOrder h C x ∂(volume : Measure ℝ)

lemma measurable_palmMass {n : ℕ} {C : (Fin n → ℝ) → ℝ≥0∞} (hC : Measurable C) :
    Measurable (palmMass C) := by unfold palmMass; fun_prop

lemma measurable_palmMark {n : ℕ} {C : (Fin n.succ → ℝ) → ℝ≥0∞} (h : ℝ)
    (hC : Measurable C) (i : Fin n.succ) : Measurable (fun z => palmMark h C z i) := by
  unfold palmMark
  exact Measurable.ite ((measurable_pi_apply i measurableSet_Ioo).inter
    (measurable_total measurableSet_Ioo))
      ((measurable_palmMass hC).mul ((measurable_pi_apply i).ennreal_ofReal)) measurable_const

lemma measurable_markedHead_joint {n : ℕ} {C : (Fin n.succ → ℝ) → ℝ≥0∞} (hC : Measurable C) :
    Measurable (fun q : ℝ × (Fin n → ℝ) => markedHead C q.1 q.2) := by
  apply hC.comp
  apply Measurable.of_eval
  intro i
  induction i using Fin.cases with
  | zero => exact measurable_fst
  | succ j => exact (measurable_pi_apply j).comp measurable_snd

lemma measurable_palmIntegrand {n : ℕ} {C : (Fin n.succ → ℝ) → ℝ≥0∞} (h : ℝ)
    (hC : Measurable C) : Measurable (palmIntegrand h C) := by
  unfold palmIntegrand
  apply Measurable.ite
  · change MeasurableSet {q : ℝ × (Fin n → ℝ) | 1-q.1 < total q.2 ∧ total q.2 < 1+h-q.1}
    have hm : Measurable (fun q : ℝ × (Fin n → ℝ) => total q.2) :=
      measurable_total.comp measurable_snd
    exact (measurableSet_lt (measurable_const.sub measurable_fst) hm).inter
      (measurableSet_lt hm (measurable_const.sub measurable_fst))
  · unfold palmMass
    exact (measurable_markedHead_joint hC).mul (by fun_prop)
  · exact measurable_const

lemma palmBandOrder_as_inner {n : ℕ} (h : ℝ) (C : (Fin n.succ → ℝ) → ℝ≥0∞) (x : ℝ) :
    palmBandOrder h C x = (↑(Nat.factorial n) : ℝ≥0∞)⁻¹ *
      ∫⁻ z, palmIntegrand h C (x,z) ∂positiveBox n := by
  unfold palmBandOrder bandOrder
  congr 1
  apply lintegral_congr
  intro z
  unfold palmIntegrand palmMass undampedWeight
  by_cases hz : total z ∈ palmBandAt h x
  · simp only [hz,ite_true,Set.indicator_of_mem hz,one_mul,mul_one]
  · simp only [hz,ite_false,Set.indicator_of_notMem hz,zero_mul]

lemma measurable_palmBandOrder {n : ℕ} {C : (Fin n.succ → ℝ) → ℝ≥0∞} (h : ℝ)
    (hC : Measurable C) : Measurable (palmBandOrder h C) := by
  have heq : palmBandOrder h C = (fun x => (↑(Nat.factorial n) : ℝ≥0∞)⁻¹ *
      ∫⁻ z, palmIntegrand h C (x,z) ∂positiveBox n) :=
    funext (palmBandOrder_as_inner h C)
  rw [heq]
  exact measurable_const.mul ((measurable_palmIntegrand h hC).lintegral_prod_right')

lemma palmBandOrder_zero (h : ℝ) (C : (Fin 1 → ℝ) → ℝ≥0∞) {x : ℝ} (hx : x ∈ palmWindow) :
    palmBandOrder (n := 0) h C x = 0 := by
  rw [palmBandOrder_as_inner]
  have hq (z : Fin 0 → ℝ) : total z ∉ palmBandAt h x := by
    change ¬(1-x < total z ∧ total z < 1+h-x)
    simp only [total,Finset.univ_eq_empty,Finset.sum_empty]
    exact fun ⟨hl,_⟩ => by linarith [hx.2]
  simp [palmIntegrand,hq]

lemma palm_singleMark_split {n : ℕ} (h : ℝ) {C : (Fin n.succ → ℝ) → ℝ≥0∞}
    (hC : Measurable C)
    (hSym : ∀ (e : Equiv.Perm (Fin n.succ)) z, C (z ∘ e) = C z)
    (i : Fin n.succ) :
    (∫⁻ z, palmMark h C z i ∂positiveBox n.succ) =
      ∫⁻ x in palmWindow, (∫⁻ z, palmIntegrand h C (x,z) ∂positiveBox n) ∂(volume : Measure ℝ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin n.succ => ℝ) i
  have hem : MeasurePreserving e.symm (positiveAxis.prod (positiveBox n)) (positiveBox n.succ) :=
    (measurePreserving_piFinSuccAbove (fun _ => positiveAxis) i).symm
  rw [← hem.lintegral_comp_emb e.symm.measurableEmbedding,
    lintegral_prod (fun p => palmMark h C (e.symm p) i)
      (by exact ((measurable_palmMark h hC i).comp e.symm.measurable).aemeasurable)]
  have hRestrict : positiveAxis.restrict palmWindow = (volume : Measure ℝ).restrict palmWindow :=
    Measure.restrict_restrict_of_subset (show palmWindow ⊆ Ioi 0 from
      fun x hx => (by norm_num : (0:ℝ) < 1/2).trans hx.1)
  rw [← hRestrict, ← lintegral_indicator (show MeasurableSet palmWindow from measurableSet_Ioo)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with x hx
  by_cases hw : x ∈ palmWindow
  · rw [Set.indicator_of_mem hw]
    apply lintegral_congr
    intro z
    change palmMark h C (i.insertNth x z) i = palmIntegrand h C (x,z)
    unfold palmMark palmIntegrand palmMass
    rw [Fin.insertNth_apply_same, symmetric_insertNth hSym i x z]
    have ht : total (i.insertNth x z) = x+total z := by
      unfold total
      rw [Fin.sum_univ_succAbove _ i,Fin.insertNth_apply_same]
      simp only [Fin.insertNth_apply_succAbove]
    rw [ht]
    have hiff : x + total z ∈ palmBand h ↔ total z ∈ palmBandAt h x := by
      unfold palmBand palmBandAt; simp only [mem_Ioo]; constructor <;>
        rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith,by linarith⟩
    by_cases hZ : total z ∈ palmBandAt h x
    · have hg : x + total z ∈ palmBand h := hiff.mpr hZ
      simp only [hw,hg,hZ,true_and,ite_true,markedHead]
      rw [Fin.prod_univ_succAbove _ i]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have hInv : ENNReal.ofReal x⁻¹ * ENNReal.ofReal x = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne', ENNReal.ofReal_one]
      calc
        _ = (ENNReal.ofReal x⁻¹ * ENNReal.ofReal x) * (C (Fin.cons x z) *
            ∏ j : Fin n, ENNReal.ofReal (z j)⁻¹) := by ac_rfl
        _ = _ := by rw [hInv,one_mul]
    · have hg : ¬ x + total z ∈ palmBand h := fun hZ' => hZ (hiff.mp hZ')
      simp only [hw,hg,hZ,true_and,ite_false]
  · rw [Set.indicator_of_notMem hw]
    have hh (z : Fin n → ℝ) : palmMark h C (e.symm (x,z)) i = 0 := by
      change palmMark h C (i.insertNth x z) i = 0
      simp [palmMark,hw]
    simp [hh]

lemma sum_palmMark_le_total {n : ℕ} {h : ℝ} (C : (Fin n.succ → ℝ) → ℝ≥0∞)
    {z : Fin n.succ → ℝ} (hz : ∀ i, 0 < z i) :
    (∑ i, palmMark h C z i) ≤ ENNReal.ofReal (1+h) *
        ((palmBand h).indicator (fun _ => (1:ℝ≥0∞)) (total z) * palmMass C z) := by
  by_cases ht : total z ∈ palmBand h
  · simp only [palmMark, ht,and_true,Set.indicator_of_mem ht,one_mul]
    have hle : (∑ i, if z i ∈ palmWindow then palmMass C z * ENNReal.ofReal (z i) else 0) ≤
        ∑ i, palmMass C z * ENNReal.ofReal (z i) :=
      Finset.sum_le_sum (fun i _ => by split_ifs <;> simp)
    refine hle.trans ?_
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hz i).le)]
    rw [mul_comm (ENNReal.ofReal (1+h))]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal ht.2.le) _
  · simp only [palmMark, ht, and_false, ite_false, Finset.sum_const_zero,
      Set.indicator_of_notMem ht, zero_mul,mul_zero,le_refl]

theorem palmOrderCost_le_bandOrder {n : ℕ} (h : ℝ) {C : (Fin n.succ → ℝ) → ℝ≥0∞}
    (hC : Measurable C)
    (hSym : ∀ (e : Equiv.Perm (Fin n.succ)) z, C (z ∘ e) = C z) :
    palmOrderCost h C ≤ ENNReal.ofReal (1+h) *
      bandOrder (palmBand h) n.succ C (undampedWeight n.succ) := by
  unfold palmOrderCost
  simp_rw [palmBandOrder_as_inner, lintegral_const_mul _
    ((measurable_palmIntegrand h hC).lintegral_prod_right')]
  have hInt : (∫⁻ z, ∑ i, palmMark h C z i ∂positiveBox n.succ) ≤
      ENNReal.ofReal (1+h) *
        ∫⁻ z, (palmBand h).indicator (fun _ => (1:ℝ≥0∞)) (total z) *
          palmMass C z ∂positiveBox n.succ := by
    have hsM : Measurable (fun z : Fin n.succ → ℝ =>
        (palmBand h).indicator (fun _ => (1:ℝ≥0∞)) (total z) * palmMass C z) :=
      ((measurable_const.indicator measurableSet_Ioo).comp measurable_total).mul
        (measurable_palmMass hC)
    rw [← lintegral_const_mul _ hsM]
    apply lintegral_mono_ae
    filter_upwards [positiveBox_ae n.succ] with z hz
    exact sum_palmMark_le_total C hz
  rw [lintegral_finsetSum Finset.univ (fun i _ => measurable_palmMark h hC i)] at hInt
  simp_rw [palm_singleMark_split h hC hSym] at hInt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hInt
  have hs := mul_le_mul_right hInt (↑(n.succ.factorial) : ℝ≥0∞)⁻¹
  rw [← mul_assoc] at hs
  have hfac : (↑(n.succ.factorial) : ℝ≥0∞)⁻¹ * ↑n.succ = (↑(n.factorial) : ℝ≥0∞)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]
    rw [mul_right_comm, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  rw [hfac] at hs
  unfold bandOrder undampedWeight
  simp only [mul_one]
  rw [mul_left_comm]
  exact hs

lemma palmOddSingleton_lower {K : GreavesQuadratic.Kernel} {h : ℝ} (hh : 0 < h) (hh' : h < 1)
    (hK : ∀ᵐ t ∂oddMeasure, kernelSingleton K t = 1) :
    ENNReal.ofReal (h/(1+h)) ≤
      bandOrder (palmBand h) 1 (GreavesQuadratic.ennKernel K 1) (undampedWeight 1) := by
  have hS : palmBand h ⊆ oddWindow := Ioo_subset_Ioo_right (by linarith)
  rw [oddSingletonBand_undamped measurableSet_Ioo hS hK]
  have hVol : (volume : Measure ℝ) (palmBand h) = ENNReal.ofReal h := by
    rw [Real.volume_Ioo]
    congr 1; ring
  have hEq : ENNReal.ofReal (h/(1+h)) =
      ∫⁻ _t in palmBand h, ENNReal.ofReal ((1+h)⁻¹) ∂(volume : Measure ℝ) := by
    rw [lintegral_const,Measure.restrict_apply_univ,hVol,← ENNReal.ofReal_mul
      (inv_nonneg.mpr (by linarith : 0 ≤ 1+h))]
    congr 1
    rw [div_eq_mul_inv,mul_comm]
  rw [hEq]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := (1:ℝ)) (b := 1+h))] with t ht
  exact ENNReal.ofReal_le_ofReal (inv_anti₀ (zero_lt_one.trans ht.1) ht.2.le)

lemma palmOtherBand_le {K : GreavesQuadratic.Kernel} {h : ℝ} (hh : 0 < h) (hh' : h < 1)
    (hK : ∀ᵐ t ∂oddMeasure, kernelSingleton K t = 1)
    (hO : oddBandMass (palmBand h) (GreavesQuadratic.ennKernel K) undampedWeight =
      (volume : Measure ℝ) (palmBand h)) :
    oddOtherBandMass (palmBand h) (GreavesQuadratic.ennKernel K) undampedWeight ≤
      ENNReal.ofReal (h-h/(1+h)) := by
  have hVol : (volume : Measure ℝ) (palmBand h) = ENNReal.ofReal h := by
    rw [Real.volume_Ioo]; congr 1; ring
  have hs := palmOddSingleton_lower hh hh' hK
  have hadd := add_le_add_left hs
    (oddOtherBandMass (palmBand h) (GreavesQuadratic.ennKernel K) undampedWeight)
  rw [← oddBandMass_decompose, hO, hVol] at hadd
  have hp : 0 ≤ h/(1+h) := div_nonneg hh.le (by linarith)
  have hz : 0 ≤ h-h/(1+h) := by
    apply sub_nonneg.mpr
    exact div_le_self hh.le (by linarith)
  have hE : ENNReal.ofReal h = ENNReal.ofReal (h/(1+h)) + ENNReal.ofReal (h-h/(1+h)) := by
    rw [← ENNReal.ofReal_add hp hz]
    congr 1; ring
  rw [hE] at hadd
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hadd

theorem palm_even_budget_from_odd_spectrum {K : GreavesQuadratic.Kernel} {h : ℝ}
    (hh : 0 < h) (hh' : h < 1) (h0 : K 0 Fin.elim0 = 1) (hLevel : GreavesQuadratic.boxLevel K 2)
    (hm : ∀ n, Measurable (K n))
    (hSym : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z)
    (hO : oddBandMass (palmBand h) (GreavesQuadratic.ennKernel K) undampedWeight =
      (volume : Measure ℝ) (palmBand h)) :
    (∫⁻ x in palmWindow, evenBandMass (palmBandAt h x)
      (GreavesQuadratic.ennKernel (GreavesQuadratic.withHead K x)) undampedWeight
      ∂(volume : Measure ℝ)) ≤ ENNReal.ofReal (h*h) := by
  let C := GreavesQuadratic.ennKernel K
  have hSymC : ∀ n (e : Equiv.Perm (Fin n)) z, C n (z ∘ e) = C n z :=
    fun n e z => congrArg ENNReal.ofReal (hSym n e z)
  have hMC : ∀ n, Measurable (C n) := fun n => (hm n).ennreal_ofReal
  have hSplit : (∫⁻ x in palmWindow, evenBandMass (palmBandAt h x)
      (GreavesQuadratic.ennKernel (GreavesQuadratic.withHead K x)) undampedWeight
      ∂(volume : Measure ℝ)) =
        ∑' n, if n % 2 = 0 ∧ n ≠ 0 then palmOrderCost h (C n.succ) else 0 := by
    change (∫⁻ x in palmWindow, ∑' n, if n % 2 = 0 then palmBandOrder h (C n.succ) x else 0
      ∂(volume : Measure ℝ)) = _
    rw [lintegral_tsum (fun n => by
      split_ifs with hn
      · exact (measurable_palmBandOrder h (hMC n.succ)).aemeasurable
      · exact aemeasurable_const)]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst n
      simp only [Nat.zero_mod, true_and, ne_eq, not_true_eq_false, ite_false,ite_true]
      have hzero : ∀ᵐ x ∂((volume : Measure ℝ).restrict palmWindow), palmBandOrder h (C 1) x = 0 :=
        (ae_restrict_mem (μ := volume) (show MeasurableSet palmWindow from measurableSet_Ioo)).mono
          (fun x hx => palmBandOrder_zero h (C 1) hx)
      rw [lintegral_congr_ae hzero,lintegral_zero]
    · by_cases hp : n % 2 = 0 <;> simp [hn,hp,palmOrderCost]
  rw [hSplit]
  have hTotal : (∑' n, if n % 2 = 0 ∧ n ≠ 0 then palmOrderCost h (C n.succ) else 0) ≤
      ENNReal.ofReal (1+h) * oddOtherBandMass (palmBand h) C undampedWeight := by
    unfold oddOtherBandMass
    rw [← ENNReal.tsum_mul_left]
    rw [tsum_eq_zero_add' ENNReal.summable (f := fun n : ℕ => ENNReal.ofReal (1+h) *
      (if n % 2 = 1 ∧ n ≠ 1 then bandOrder (palmBand h) n (C n) (undampedWeight n) else 0))]
    simp only [Nat.zero_mod, Nat.zero_ne_one, false_and, ite_false, mul_zero, zero_add]
    apply ENNReal.tsum_le_tsum
    intro n
    have hp : n % 2 = 0 ∧ n ≠ 0 ↔ n.succ % 2 = 1 ∧ n.succ ≠ 1 := by omega
    by_cases hn : n % 2 = 0 ∧ n ≠ 0
    · have hk := hp.mp hn
      rw [ite_eq_left hn, ite_eq_left hk]
      exact palmOrderCost_le_bandOrder h (hMC n.succ) (hSymC n.succ)
    · have hk' : ¬ ((n+1) % 2 = 1 ∧ n+1 ≠ 1) := fun hh => hn (hp.mpr hh)
      simp only [hn,hk',ite_false,mul_zero,le_refl]
  refine hTotal.trans ?_
  have hr := palmOtherBand_le hh hh' (level_one_singleton h0 hLevel) hO
  calc
    _ ≤ ENNReal.ofReal (1+h) * ENNReal.ofReal (h-h/(1+h)) := mul_le_mul_right hr _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 1+h)]
      congr 1
      field_simp
      ring

#print axioms palmOddSingleton_lower
#print axioms palmOtherBand_le
#print axioms palm_even_budget_from_odd_spectrum

#print axioms palmBandOrder_zero
#print axioms palm_singleMark_split
#print axioms sum_palmMark_le_total
#print axioms palmOrderCost_le_bandOrder

end
end GreavesMarkedBudget
