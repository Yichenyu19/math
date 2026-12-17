import GreavesR36Mark
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace GreavesMarkedBudget

noncomputable section

def window (t : ℝ) : Measure ℝ := volume.restrict (Ioo 0 t)

instance (t : ℝ) : SigmaFinite (window t) := by unfold window; infer_instance

def box (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => window 2)

instance (n : ℕ) : SigmaFinite (box n) := by unfold box; infer_instance

def total {n : ℕ} (z : Fin n → ℝ) := ∑ i, z i

def keep (a y : ℝ) := 1 - Real.exp (-a*y)

def packetMass {n : ℕ} (a : ℝ) (C : (Fin n → ℝ) → ℝ≥0∞) (z : Fin n → ℝ) :=
  ENNReal.ofReal a * C z * ∏ i, ENNReal.ofReal (z i)⁻¹

def lossIntegrand {n : ℕ} (a b ε : ℝ)
    (C : (Fin n → ℝ) → ℝ≥0∞) (z : Fin n → ℝ) : ℝ≥0∞ :=
  if total z ∈ Ioo 1 (1+ε+b)
  then packetMass a C z * ENNReal.ofReal (1 - ∏ i, keep a (z i)) else 0

def orderLoss (a b ε : ℝ) (n : ℕ) (C : (Fin n → ℝ) → ℝ≥0∞) :=
  ((n.factorial : ℝ≥0∞)⁻¹) * ∫⁻ z, lossIntegrand a b ε C z ∂box n

def restTotal {n : ℕ} (z : Fin n.succ → ℝ) (i : Fin n.succ) := total (z ∘ i.succAbove)

def markWeight {n : ℕ} (a b ε : ℝ) (z : Fin n.succ → ℝ) (i : Fin n.succ) : ℝ :=
  if z i < b ∧ restTotal z i ∈ Ioo 1 (1+ε)
  then Real.exp (-a*z i) * ∏ j : Fin n, keep a (z (i.succAbove j)) else 0

def markIntegrand {n : ℕ} (a b ε : ℝ)
    (C : (Fin n.succ → ℝ) → ℝ≥0∞) (z : Fin n.succ → ℝ) (i : Fin n.succ) :=
  packetMass a C z * ENNReal.ofReal (markWeight a b ε z i)

def singleMarkKernel (a x : ℝ) := ENNReal.ofReal (a * Real.exp (-a*x) / x)
def keptKernel (a y : ℝ) := ENNReal.ofReal (keep a y / y)

def depletedKernel {n : ℕ} (a b : ℝ) (C : (Fin n.succ → ℝ) → ℝ≥0∞) (z : Fin n → ℝ) :=
  ∫⁻ x, singleMarkKernel a x * C (Fin.cons x z) ∂window b

def retainedBudget (a b ε : ℝ) (n : ℕ) (C : (Fin n.succ → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ((n.factorial : ℝ≥0∞)⁻¹) * ∫⁻ z,
    (if total z ∈ Ioo 1 (1+ε) then depletedKernel a b C z * ∏ i, keptKernel a (z i)
      else 0) ∂box n

lemma measurable_total {n : ℕ} : Measurable (@total n) := by
  unfold total
  fun_prop

lemma measurable_markWeight {n : ℕ} (a b ε : ℝ) (i : Fin n.succ) :
    Measurable (fun z : Fin n.succ → ℝ => markWeight a b ε z i) := by
  unfold markWeight
  apply Measurable.ite
  · exact (measurableSet_lt (measurable_pi_apply i) measurable_const).inter
      ((measurable_total.comp (Measurable.of_eval (fun j => measurable_pi_apply _)))
        (measurableSet_Ioo (a := 1) (b := 1+ε)))
  · unfold keep; fun_prop
  · exact measurable_const

lemma measurable_packetMass {n : ℕ} (a : ℝ) {C : (Fin n → ℝ) → ℝ≥0∞}
    (hC : Measurable C) : Measurable (packetMass a C) := by
  unfold packetMass
  fun_prop

lemma measurable_markIntegrand {n : ℕ} (a b ε : ℝ) {C : (Fin n.succ → ℝ) → ℝ≥0∞}
    (hC : Measurable C) (i : Fin n.succ) :
      Measurable (fun z => markIntegrand a b ε C z i) :=
  (measurable_packetMass a hC).mul (measurable_markWeight a b ε i).ennreal_ofReal

lemma keep_nonneg {a y : ℝ} (ha : 0 ≤ a) (hy : 0 ≤ y) : 0 ≤ keep a y := by
  unfold keep
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg ha hy]))

lemma keep_le_one (a y : ℝ) : keep a y ≤ 1 := sub_le_self _ (Real.exp_nonneg _)

lemma prod_succAbove_eq_erase {n : ℕ} {M : Type*} [CommMonoid M] (i : Fin n.succ)
    (f : Fin n.succ → M) :
    (∏ j : Fin n, f (i.succAbove j)) = ∏ j ∈ (Finset.univ.erase i), f j := by
  have h : Finset.univ.image i.succAbove = (Finset.univ.erase i) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun ⟨k, hk⟩ => hk ▸ i.succAbove_ne k, fun hj => Fin.exists_succAbove_eq hj⟩
  rw [← h, Finset.prod_image i.succAbove_right_injective.injOn]

theorem sum_markIntegrand_le_loss {n : ℕ} {a b ε : ℝ} (ha : 0 ≤ a)
    (C : (Fin n.succ → ℝ) → ℝ≥0∞) {z : Fin n.succ → ℝ}
    (hz : ∀ i, 0 < z i) :
    (∑ i, markIntegrand a b ε C z i) ≤ lossIntegrand a b ε C z := by
  have hraw (i : Fin n.succ) : 0 ≤ Real.exp (-a*z i) *
       ∏ j ∈ Finset.univ.erase i, keep a (z j) :=
    mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg (fun j _ => keep_nonneg ha (hz j).le))
  simp only [markIntegrand, ← Finset.mul_sum, lossIntegrand]
  split_ifs with htot
  · apply mul_le_mul_right
    have hnn (i : Fin n.succ) : 0 ≤ markWeight a b ε z i := by
      unfold markWeight
      rw [prod_succAbove_eq_erase i (fun j => keep a (z j))]
      split_ifs <;> simp_all
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnn i)]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans (Finset.sum_le_sum (fun i _ => ?_))
      (GreavesR36Mark.microscopic_mark_le_loss Finset.univ z ha (fun i _ => (hz i).le))
    unfold markWeight
    rw [prod_succAbove_eq_erase i (fun j => keep a (z j))]
    split_ifs <;> simp_all [keep]
  · have hzero (i : Fin n.succ) : markWeight a b ε z i = 0 := by
      unfold markWeight
      split_ifs with h
      · exfalso
        apply htot
        have hsum : total z = z i + restTotal z i := Fin.sum_univ_succAbove _ _
        exact ⟨by linarith [h.2.1, hz i], by linarith [h.1, h.2.2]⟩
      · rfl
    simp [hzero]

lemma box_ae_mem (n : ℕ) : ∀ᵐ z : Fin n → ℝ ∂box n, ∀ i, z i ∈ Ioo 0 (2 : ℝ) := by
  rw [ae_all_iff]
  intro i
  exact Measure.tendsto_eval_ae_ae (ae_restrict_mem measurableSet_Ioo)

lemma symmetric_insertNth {n : ℕ} {C : (Fin n.succ → ℝ) → ℝ≥0∞}
    (hSym : ∀ (e : Equiv.Perm (Fin n.succ)) z, C (z ∘ e) = C z)
    (i : Fin n.succ) (x : ℝ) (z : Fin n → ℝ) :
    C (i.insertNth x z) = C (Fin.cons x z) := by
  let e : Equiv.Perm (Fin n.succ) :=
    (finSuccEquiv' i).trans (finSuccEquiv' (0 : Fin n.succ)).symm
  have he : (i.insertNth x z) = Fin.cons x z ∘ e := by
    funext j
    induction j using Fin.succAboveCases i with
    | x => simp [e, Function.comp_def, finSuccEquiv']
    | p k => simp [e, Function.comp_def, finSuccEquiv', Fin.succAbove_zero]
  rw [he, hSym]

theorem mark_integral_split {n : ℕ} {a b ε : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2)
    {C : (Fin n.succ → ℝ) → ℝ≥0∞}
    (hC : Measurable C)
    (hSym : ∀ (e : Equiv.Perm (Fin n.succ)) z, C (z ∘ e) = C z)
    (i : Fin n.succ) :
    (∫⁻ z, markIntegrand a b ε C z i ∂box n.succ) =
      ∫⁻ z, (if total z ∈ Ioo 1 (1+ε) then
        depletedKernel a b C z * ∏ j, keptKernel a (z j) else 0) ∂box n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin n.succ => ℝ) i
  have hem : MeasurePreserving e.symm ((window 2).prod (box n)) (box n.succ) :=
    (measurePreserving_piFinSuccAbove (fun _ => window 2) i).symm
  rw [← hem.lintegral_comp_emb e.symm.measurableEmbedding]
  rw [lintegral_prod_symm' (fun p => markIntegrand a b ε C (e.symm p) i) (by exact (measurable_markIntegrand a b ε hC i).comp e.symm.measurable)]
  apply lintegral_congr_ae
  filter_upwards [box_ae_mem n] with z hz
  have hkeep (j : Fin n) :
      ENNReal.ofReal ((z j)⁻¹) * ENNReal.ofReal (keep a (z j)) = keptKernel a (z j) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hz j).1.le)]
    unfold keptKernel
    rw [div_eq_mul_inv, mul_comm]
  have hfun : Measurable (fun x : ℝ => singleMarkKernel a x * C (Fin.cons x z)) := by
    apply Measurable.mul
    · unfold singleMarkKernel; fun_prop
    · exact hC.comp (Measurable.of_eval (fun j => Fin.cases (by simp only [Fin.cons_zero]; fun_prop) (fun k => by simpa only [Fin.cons_succ] using measurable_const (a := z k)) j))
  have hmove (x : ℝ) :
      markIntegrand a b ε C (e.symm (x,z)) i =
        (if x < b ∧ total z ∈ Ioo 1 (1+ε) then
          (singleMarkKernel a x * C (Fin.cons x z)) * ∏ j, keptKernel a (z j)
          else 0) := by
    by_cases hx : 0 < x
    · change markIntegrand a b ε C (i.insertNth x z) i = _
      unfold markIntegrand packetMass markWeight restTotal
      rw [Fin.insertNth_comp_succAbove, Fin.insertNth_apply_same]
      by_cases hc : x < b ∧ total z ∈ Ioo 1 (1+ε)
      · simp only [hc.1, hc.2, true_and, ite_true, Fin.insertNth_apply_succAbove]
        rw [ENNReal.ofReal_mul (Real.exp_nonneg _),
          ENNReal.ofReal_prod_of_nonneg (fun j _ => keep_nonneg ha (hz j).1.le)]
        rw [Fin.prod_univ_succAbove _ i]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        rw [symmetric_insertNth hSym]
        have hs : singleMarkKernel a x = ENNReal.ofReal a *
            ENNReal.ofReal (Real.exp (-a*x)) * ENNReal.ofReal x⁻¹ := by
          unfold singleMarkKernel
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (mul_nonneg ha (Real.exp_nonneg _)),
            ENNReal.ofReal_mul ha]
        rw [hs]
        rw [← Finset.prod_congr rfl (fun j _ => hkeep j), Finset.prod_mul_distrib]
        ac_rfl
      · simp only [hc, ite_false, ENNReal.ofReal_zero, mul_zero]
    · change markIntegrand a b ε C (i.insertNth x z) i = _
      unfold markIntegrand packetMass
      rw [Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same]
      have hx0 : ENNReal.ofReal x⁻¹ = 0 := ENNReal.ofReal_eq_zero.mpr (inv_nonpos.mpr (le_of_not_gt hx))
      have hs : singleMarkKernel a x = 0 := by
        exact ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonneg_of_nonpos
          (mul_nonneg ha (Real.exp_nonneg _)) (le_of_not_gt hx))
      simp [hx0, hs]
  simp_rw [hmove]
  by_cases hz' : total z ∈ Ioo 1 (1+ε)
  · simp only [hz', and_true, ite_true]
    change (∫⁻ x, (Iio b).indicator (fun x =>
        (singleMarkKernel a x * C (Fin.cons x z)) * ∏ j, keptKernel a (z j)) x ∂window 2) = _
    rw [lintegral_indicator measurableSet_Iio]
    have hrestrict : (window 2).restrict (Iio b) = window b := by
      unfold window
      rw [Measure.restrict_restrict measurableSet_Iio]
      congr 1
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.trans_le hb⟩⟩
    rw [hrestrict, lintegral_mul_const _ hfun]
    rfl
  · simp [hz']

theorem retained_le_orderLoss {n : ℕ} {a b ε : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2)
    {C : (Fin n.succ → ℝ) → ℝ≥0∞} (hC : Measurable C)
    (hSym : ∀ (e : Equiv.Perm (Fin n.succ)) z, C (z ∘ e) = C z) :
    retainedBudget a b ε n C ≤ orderLoss a b ε n.succ C := by
  have hle : (∫⁻ z, ∑ i, markIntegrand a b ε C z i ∂box n.succ) ≤
      ∫⁻ z, lossIntegrand a b ε C z ∂box n.succ := by
    apply lintegral_mono_ae
    filter_upwards [box_ae_mem n.succ] with z hz
    exact sum_markIntegrand_le_loss ha C (fun i => (hz i).1)
  rw [lintegral_finsetSum Finset.univ (fun i _ => measurable_markIntegrand a b ε hC i)]
    at hle
  simp_rw [mark_integral_split ha hb hC hSym] at hle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hs := mul_le_mul_right hle (↑(n.succ.factorial) : ℝ≥0∞)⁻¹
  rw [← mul_assoc] at hs
  have hfac : (↑(n.succ.factorial) : ℝ≥0∞)⁻¹ * ↑n.succ = (↑(n.factorial) : ℝ≥0∞)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]
    rw [mul_right_comm, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  rw [hfac] at hs
  exact hs

def evenOrderLoss (a b ε : ℝ) (n : ℕ) (C : (Fin n → ℝ) → ℝ≥0∞) :=
  if n % 2 = 0 then orderLoss a b ε n C else 0

theorem marked_budget_of_even_loss {a b ε L : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2)
    (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞)
    (hC : ∀ n, Measurable (C n))
    (hSym : ∀ n (e : Equiv.Perm (Fin n)) z, C n (z ∘ e) = C n z)
    (hLoss : (∑' n, evenOrderLoss a b ε n (C n)) ≤ ENNReal.ofReal L) :
    retainedBudget a b ε 1 (C 2) + retainedBudget a b ε 3 (C 4) ≤ ENNReal.ofReal L := by
  have h₂ := retained_le_orderLoss (ε := ε) ha hb (hC 2) (hSym 2)
  have h₄ := retained_le_orderLoss (ε := ε) ha hb (hC 4) (hSym 4)
  refine (add_le_add h₂ h₄).trans (le_trans ?_ hLoss)
  exact calc
    _ = ∑ n ∈ ({2,4} : Finset ℕ), evenOrderLoss a b ε n (C n) := by
      rw [Finset.sum_insert (by simp), Finset.sum_singleton]
      simp [evenOrderLoss]
    _ ≤ _ := ENNReal.sum_le_tsum _

theorem marked_budget_of_total_loss {a b ε L : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2)
    (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞)
    (hC : ∀ n, Measurable (C n))
    (hSym : ∀ n (e : Equiv.Perm (Fin n)) z, C n (z ∘ e) = C n z)
    (hLoss : (∑' n, orderLoss a b ε n (C n)) ≤ ENNReal.ofReal L) :
    retainedBudget a b ε 1 (C 2) + retainedBudget a b ε 3 (C 4) ≤ ENNReal.ofReal L := by
  have h₂ := retained_le_orderLoss (ε := ε) ha hb (hC 2) (hSym 2)
  have h₄ := retained_le_orderLoss (ε := ε) ha hb (hC 4) (hSym 4)
  refine (add_le_add h₂ h₄).trans (le_trans ?_ hLoss)
  exact calc
    _ = ∑ n ∈ ({2,4} : Finset ℕ), orderLoss a b ε n (C n) := by
      rw [Finset.sum_insert (by simp), Finset.sum_singleton]
    _ ≤ _ := ENNReal.sum_le_tsum _

#print axioms symmetric_insertNth
#print axioms mark_integral_split
#print axioms retained_le_orderLoss
#print axioms marked_budget_of_total_loss
#print axioms marked_budget_of_even_loss

#print axioms sum_markIntegrand_le_loss
#print axioms box_ae_mem

end
end GreavesMarkedBudget
