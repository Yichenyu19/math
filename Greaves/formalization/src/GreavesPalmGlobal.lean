import GreavesPalmBudget

open MeasureTheory Set Filter GreavesSecondOrder
open scoped BigOperators ENNReal
namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 850000
local instance (n : ℕ) : SigmaFinite (positiveBox n) := by unfold positiveBox; infer_instance

abbrev globalPalmBand (L : ℝ) : Set ℝ := Icc 0 (L+1)
abbrev globalPalmRemainder (L : ℝ) : Set ℝ := Icc 0 L

def globalPalmMark {n : ℕ} (h : ℝ) (C : (Fin n.succ → ℝ) → ℝ≥0∞)
    (z : Fin n.succ → ℝ) (i : Fin n.succ) : ℝ≥0∞ :=
  if z i ∈ palmWindow ∧ restTotal z i ∈ globalPalmRemainder h
    then palmMass C z * ENNReal.ofReal (z i) else 0

def globalPalmIntegrand {n : ℕ} (h : ℝ) (C : (Fin n.succ → ℝ) → ℝ≥0∞)
    (q : ℝ × (Fin n → ℝ)) : ℝ≥0∞ :=
  if total q.2 ∈ globalPalmRemainder h then palmMass (markedHead C q.1) q.2 else 0

def globalPalmBandOrder {n : ℕ} (h : ℝ) (C : (Fin n.succ → ℝ) → ℝ≥0∞) (x : ℝ) :=
  bandOrder (globalPalmRemainder h) n (markedHead C x) (undampedWeight n)

def globalPalmOrderCost {n : ℕ} (h : ℝ) (C : (Fin n.succ → ℝ) → ℝ≥0∞) :=
  ∫⁻ x in palmWindow, globalPalmBandOrder h C x ∂(volume : Measure ℝ)

lemma measurable_globalPalmMark {n : ℕ} {C : (Fin n.succ → ℝ) → ℝ≥0∞} (h : ℝ)
    (hC : Measurable C) (i : Fin n.succ) : Measurable (fun z => globalPalmMark h C z i) := by
  unfold globalPalmMark
  exact Measurable.ite ((measurable_pi_apply i measurableSet_Ioo).inter
    ((measurable_total.comp (Measurable.of_eval (fun j => measurable_pi_apply (i.succAbove j))))
      measurableSet_Icc))
      ((measurable_palmMass hC).mul ((measurable_pi_apply i).ennreal_ofReal)) measurable_const

lemma measurable_globalPalmIntegrand {n : ℕ} {C : (Fin n.succ → ℝ) → ℝ≥0∞} (h : ℝ)
    (hC : Measurable C) : Measurable (globalPalmIntegrand h C) := by
  unfold globalPalmIntegrand
  apply Measurable.ite
  · exact (measurable_total.comp measurable_snd) measurableSet_Icc
  · unfold palmMass
    exact (measurable_markedHead_joint hC).mul (by fun_prop)
  · exact measurable_const

lemma globalPalmBandOrder_as_inner {n : ℕ} (h : ℝ) (C : (Fin n.succ → ℝ) → ℝ≥0∞) (x : ℝ) :
    globalPalmBandOrder h C x = (↑(Nat.factorial n) : ℝ≥0∞)⁻¹ *
      ∫⁻ z, globalPalmIntegrand h C (x,z) ∂positiveBox n := by
  unfold globalPalmBandOrder bandOrder
  congr 1
  apply lintegral_congr
  intro z
  unfold globalPalmIntegrand palmMass undampedWeight
  by_cases hz : total z ∈ globalPalmRemainder h
  · simp only [hz,ite_true,Set.indicator_of_mem hz,one_mul,mul_one]
  · simp only [hz,ite_false,Set.indicator_of_notMem hz,zero_mul]

lemma measurable_globalPalmBandOrder {n : ℕ} {C : (Fin n.succ → ℝ) → ℝ≥0∞} (h : ℝ)
    (hC : Measurable C) : Measurable (globalPalmBandOrder h C) := by
  have heq : globalPalmBandOrder h C = (fun x => (↑(Nat.factorial n) : ℝ≥0∞)⁻¹ *
      ∫⁻ z, globalPalmIntegrand h C (x,z) ∂positiveBox n) :=
    funext (globalPalmBandOrder_as_inner h C)
  rw [heq]
  exact measurable_const.mul ((measurable_globalPalmIntegrand h hC).lintegral_prod_right')

lemma globalPalm_singleMark_split {n : ℕ} (h : ℝ) {C : (Fin n.succ → ℝ) → ℝ≥0∞}
    (hC : Measurable C)
    (hSym : ∀ (e : Equiv.Perm (Fin n.succ)) z, C (z ∘ e) = C z)
    (i : Fin n.succ) :
    (∫⁻ z, globalPalmMark h C z i ∂positiveBox n.succ) =
      ∫⁻ x in palmWindow, (∫⁻ z, globalPalmIntegrand h C (x,z) ∂positiveBox n) ∂(volume : Measure ℝ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin n.succ => ℝ) i
  have hem : MeasurePreserving e.symm (positiveAxis.prod (positiveBox n)) (positiveBox n.succ) :=
    (measurePreserving_piFinSuccAbove (fun _ => positiveAxis) i).symm
  rw [← hem.lintegral_comp_emb e.symm.measurableEmbedding,
    lintegral_prod (fun p => globalPalmMark h C (e.symm p) i)
      (by exact ((measurable_globalPalmMark h hC i).comp e.symm.measurable).aemeasurable)]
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
    change globalPalmMark h C (i.insertNth x z) i = globalPalmIntegrand h C (x,z)
    unfold globalPalmMark globalPalmIntegrand palmMass
    rw [Fin.insertNth_apply_same, symmetric_insertNth hSym i x z]
    rw [restTotal,Fin.insertNth_comp_succAbove]
    by_cases hZ : total z ∈ globalPalmRemainder h
    · simp only [hw,hZ,true_and,ite_true,markedHead]
      rw [Fin.prod_univ_succAbove _ i]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have hInv : ENNReal.ofReal x⁻¹ * ENNReal.ofReal x = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne', ENNReal.ofReal_one]
      calc
        _ = (ENNReal.ofReal x⁻¹ * ENNReal.ofReal x) * (C (Fin.cons x z) *
            ∏ j : Fin n, ENNReal.ofReal (z j)⁻¹) := by ac_rfl
        _ = _ := by rw [hInv,one_mul]
    · simp only [hw,hZ,true_and,ite_false]
  · rw [Set.indicator_of_notMem hw]
    have hh (z : Fin n → ℝ) : globalPalmMark h C (e.symm (x,z)) i = 0 := by
      change globalPalmMark h C (i.insertNth x z) i = 0
      simp [globalPalmMark,hw]
    simp [hh]

lemma sum_globalPalmMark_le_total {n : ℕ} {h : ℝ} (C : (Fin n.succ → ℝ) → ℝ≥0∞)
    {z : Fin n.succ → ℝ} (hz : ∀ i, 0 < z i) :
    (∑ i, globalPalmMark h C z i) ≤ ENNReal.ofReal (1+h) *
        ((globalPalmBand h).indicator (fun _ => (1:ℝ≥0∞)) (total z) * palmMass C z) := by
  by_cases ht : total z ∈ globalPalmBand h
  · rw [Set.indicator_of_mem ht,one_mul]
    have hle : (∑ i, globalPalmMark h C z i) ≤
        ∑ i, palmMass C z * ENNReal.ofReal (z i) := by
      apply Finset.sum_le_sum
      intro i _
      unfold globalPalmMark
      split_ifs <;> simp
    refine hle.trans ?_
    rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => (hz i).le)]
    rw [mul_comm (ENNReal.ofReal (1+h))]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by simpa only [total,add_comm] using ht.2)) _
  · have hzero (i : Fin n.succ) : globalPalmMark h C z i = 0 := by
      unfold globalPalmMark
      split_ifs with hmark
      · exfalso
        apply ht
        have hs : total z = z i + restTotal z i := Fin.sum_univ_succAbove _ _
        exact ⟨by linarith [hz i,hmark.2.1],by linarith [hmark.1.2,hmark.2.2]⟩
      · rfl
    simp [hzero,Set.indicator_of_notMem ht]

theorem globalPalmOrderCost_le_bandOrder {n : ℕ} (h : ℝ) {C : (Fin n.succ → ℝ) → ℝ≥0∞}
    (hC : Measurable C)
    (hSym : ∀ (e : Equiv.Perm (Fin n.succ)) z, C (z ∘ e) = C z) :
    globalPalmOrderCost h C ≤ ENNReal.ofReal (1+h) *
      bandOrder (globalPalmBand h) n.succ C (undampedWeight n.succ) := by
  unfold globalPalmOrderCost
  simp_rw [globalPalmBandOrder_as_inner, lintegral_const_mul _
    ((measurable_globalPalmIntegrand h hC).lintegral_prod_right')]
  have hInt : (∫⁻ z, ∑ i, globalPalmMark h C z i ∂positiveBox n.succ) ≤
      ENNReal.ofReal (1+h) *
        ∫⁻ z, (globalPalmBand h).indicator (fun _ => (1:ℝ≥0∞)) (total z) *
          palmMass C z ∂positiveBox n.succ := by
    have hsM : Measurable (fun z : Fin n.succ → ℝ =>
        (globalPalmBand h).indicator (fun _ => (1:ℝ≥0∞)) (total z) * palmMass C z) :=
      ((measurable_const.indicator measurableSet_Icc).comp measurable_total).mul
        (measurable_palmMass hC)
    rw [← lintegral_const_mul _ hsM]
    apply lintegral_mono_ae
    filter_upwards [positiveBox_ae n.succ] with z hz
    exact sum_globalPalmMark_le_total C hz
  rw [lintegral_finsetSum Finset.univ (fun i _ => measurable_globalPalmMark h hC i)] at hInt
  simp_rw [globalPalm_singleMark_split h hC hSym] at hInt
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

def allBandMass (I : Set ℝ) (C W : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) :=
  ∑' n, bandOrder I n (C n) (W n)

lemma allBandMass_eq_even_add_odd (I : Set ℝ) (C W : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) :
    allBandMass I C W = evenBandMass I C W + oddBandMass I C W := by
  unfold allBandMass evenBandMass oddBandMass
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  have h : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h with h|h <;> simp [h]

theorem palm_global_budget {K : GreavesQuadratic.Kernel} (L : ℝ)
    (hm : ∀ n, Measurable (K n))
    (hSym : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z) :
    (∫⁻ x in palmWindow, allBandMass (Icc 0 L)
      (GreavesQuadratic.ennKernel (GreavesQuadratic.withHead K x)) undampedWeight
      ∂(volume : Measure ℝ)) ≤ ENNReal.ofReal (L+1) *
      allBandMass (Icc 0 (L+1)) (GreavesQuadratic.ennKernel K) undampedWeight := by
  let C := GreavesQuadratic.ennKernel K
  have hMC : ∀ n, Measurable (C n) := fun n => (hm n).ennreal_ofReal
  have hSC : ∀ n (e : Equiv.Perm (Fin n)) z, C n (z ∘ e) = C n z :=
    fun n e z => congrArg ENNReal.ofReal (hSym n e z)
  change (∫⁻ x in palmWindow, ∑' n : ℕ, globalPalmBandOrder L (C n.succ) x ∂(volume : Measure ℝ)) ≤ _
  rw [lintegral_tsum (fun n => (measurable_globalPalmBandOrder L (hMC n.succ)).aemeasurable)]
  have hle := ENNReal.tsum_le_tsum (fun n : ℕ => globalPalmOrderCost_le_bandOrder L
    (hMC n.succ) (hSC n.succ))
  have H : (∑' n : ℕ, ∫⁻ x in palmWindow, globalPalmBandOrder L (C n.succ) x ∂(volume : Measure ℝ))
       ≤ ∑' n : ℕ, ENNReal.ofReal (1+L) * bandOrder (globalPalmBand L) n.succ (C n.succ)
        (undampedWeight n.succ) := hle
  refine H.trans ?_
  rw [ENNReal.tsum_mul_left, show 1+L = L+1 by ring, allBandMass]
  apply mul_le_mul_right
  conv_rhs => rw [tsum_eq_zero_add' ENNReal.summable]
  exact (le_add_self : (∑' n : ℕ, bandOrder (Icc 0 (L+1)) n.succ (C n.succ) (undampedWeight n.succ)) ≤ _ + _)

theorem palm_global_even_odd_budget {K : GreavesQuadratic.Kernel} (L : ℝ)
    (hm : ∀ n, Measurable (K n))
    (hSym : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z) :
    (∫⁻ x in palmWindow, evenBandMass (Icc 0 L)
      (GreavesQuadratic.ennKernel (GreavesQuadratic.withHead K x)) undampedWeight +
      oddBandMass (Icc 0 L)
      (GreavesQuadratic.ennKernel (GreavesQuadratic.withHead K x)) undampedWeight
      ∂(volume : Measure ℝ)) ≤ ENNReal.ofReal (L+1) *
      (evenBandMass (Icc 0 (L+1)) (GreavesQuadratic.ennKernel K) undampedWeight +
        oddBandMass (Icc 0 (L+1)) (GreavesQuadratic.ennKernel K) undampedWeight) := by
  simp_rw [← allBandMass_eq_even_add_odd]
  exact palm_global_budget L hm hSym

#print axioms allBandMass_eq_even_add_odd
#print axioms palm_global_budget
#print axioms palm_global_even_odd_budget

#print axioms globalPalm_singleMark_split
#print axioms sum_globalPalmMark_le_total
#print axioms globalPalmOrderCost_le_bandOrder

end
end GreavesMarkedBudget
