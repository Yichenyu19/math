import GreavesMajorantIgnore
import GreavesSignedComparison

open Filter MeasureTheory GreavesSecondOrder GreavesMarkedBudget GreavesSupport Finset
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

local instance (L : ℝ) : SigmaFinite (cutoffAxis L) := by unfold cutoffAxis; infer_instance

theorem erase_coordinate {n : ℕ} (i : Fin (n+1)) (F : Kernel) (z : Fin (n+1) → ℝ) :
    kernelOnPacket F z (univ.erase i) = F n (z ∘ i.succAbove) := by
  have hk : (univ.erase i).card = n := by simp
  have hm : ∀ j : Fin n, i.succAbove j ∈ univ.erase i :=
    fun j => mem_erase.mpr ⟨i.succAbove_ne j,mem_univ _⟩
  have ha : StrictMono i.succAbove := i.succAboveOrderEmb.strictMono
  have he := Finset.orderEmbOfFin_unique hk hm ha
  rw [packet_card_eq _ _ _ hk]
  apply congrArg (F n)
  funext j
  rw [← he]
  rfl

def markPiece (F : Kernel) (w : ℝ → ℝ) {n : ℕ} (i : Fin (n+1)) (z : Fin (n+1) → ℝ) :=
  ENNReal.ofReal (w (z i)) * ennKernel F n (z ∘ i.succAbove) *
    ∏ j, ENNReal.ofReal (z j)⁻¹

def headMoment (w : ℝ → ℝ) (L : ℝ) :=
  ∫⁻ x, ENNReal.ofReal (w x) * ENNReal.ofReal x⁻¹ ∂cutoffAxis L

def cutIntegral (F : Kernel) (L : ℝ) (n : ℕ) :=
  ∫⁻ z, ennKernel F n z * ∏ i, ENNReal.ofReal (z i)⁻¹ ∂tupleMeasure (cutoffAxis L) n

theorem markPiece_measurable {F : Kernel} {w : ℝ → ℝ} (hm : ∀ n, Measurable (F n))
    (hw : Measurable w) {n : ℕ} (i : Fin (n+1)) : Measurable (markPiece F w i) := by
  have h : Measurable (fun z : Fin (n+1) → ℝ => ennKernel F n (z ∘ i.succAbove)) :=
    (hm n).ennreal_ofReal.comp (Measurable.of_eval fun j => measurable_pi_apply (i.succAbove j))
  exact (((hw.comp (measurable_pi_apply i)).ennreal_ofReal).mul h).mul (by fun_prop)

theorem markPiece_integral {F : Kernel} {w : ℝ → ℝ} (hm : ∀ n, Measurable (F n))
    (hw : Measurable w) {n : ℕ} (i : Fin (n+1)) (L : ℝ) :
    (∫⁻ z, markPiece F w i z ∂tupleMeasure (cutoffAxis L) (n+1)) =
      headMoment w L * cutIntegral F L n := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have hem : MeasurePreserving e.symm
      ((cutoffAxis L).prod (tupleMeasure (cutoffAxis L) n)) (tupleMeasure (cutoffAxis L) (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ => cutoffAxis L) i).symm
  rw [← hem.lintegral_comp (markPiece_measurable hm hw i)]
  have hf : Measurable (fun x => ENNReal.ofReal (w x) * ENNReal.ofReal x⁻¹) :=
    hw.ennreal_ofReal.mul (by fun_prop)
  have hg : Measurable (fun z : Fin n → ℝ => ennKernel F n z * ∏ j, ENNReal.ofReal (z j)⁻¹) :=
    (hm n).ennreal_ofReal.mul (by fun_prop)
  unfold headMoment cutIntegral
  rw [← lintegral_prod_mul hf.aemeasurable hg.aemeasurable]
  apply lintegral_congr
  rintro ⟨x,z⟩
  change markPiece F w i (i.insertNth x z) = _
  unfold markPiece
  rw [Fin.insertNth_apply_same,Fin.insertNth_comp_succAbove,Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  ac_rfl

theorem marker_cutIntegral {F : Kernel} {w : ℝ → ℝ} (hm : ∀ n, Measurable (F n))
    (hw : Measurable w) (hn : positiveNonneg F) (hp : ∀ x, 0 ≤ w x) (n : ℕ) (L : ℝ) :
    cutIntegral (marker F w) L (n+1) = (↑(n+1) : ℝ≥0∞) * (headMoment w L * cutIntegral F L n) := by
  have hsub : ∀ᵐ z ∂positiveBox (n+1), ∀ S : Finset (Fin (n+1)), 0 ≤ kernelOnPacket F z S :=
    ae_all_iff.mpr (fun S => (sortedPacket_quasiMeasurePreserving_measure positiveAxis S).ae
      (hn S.card))
  calc
    _ = (∫⁻ z, ∑ i : Fin (n+1), markPiece F w i z ∂tupleMeasure (cutoffAxis L) (n+1)) := by
      apply lintegral_congr_ae
      filter_upwards [ae_mono (cutoffBox_le_positiveBox L (n+1)) hsub] with z hz
      have hh : ∀ i ∈ univ, 0 ≤ (w ∘ z) i * kernelOnPacket F z (univ.erase i) :=
        fun i _ => mul_nonneg (hp _) (hz _)
      unfold ennKernel marker markedSum
      rw [ENNReal.ofReal_sum_of_nonneg hh,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Function.comp_apply,ENNReal.ofReal_mul (hp _),erase_coordinate]
      rfl
    _ = _ := by
      rw [lintegral_finsetSum _ (fun i _ => markPiece_measurable hm hw i)]
      simp_rw [markPiece_integral hm hw]
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem marker_cost {F : Kernel} {w : ℝ → ℝ} (hm : ∀ n, Measurable (F n))
    (hw : Measurable w) (hn : positiveNonneg F) (hp : ∀ x, 0 ≤ w x) (L : ℝ) :
    cutoffCost L (marker F w) = headMoment w L * cutoffCost L F := by
  have hz : cutIntegral (marker F w) L 0 = 0 := by
    unfold cutIntegral ennKernel marker markedSum
    simp
  rw [cutoffCost_as_packet_integrals,cutoffCost_as_packet_integrals]
  change (∑' n, (↑(n.factorial):ℝ≥0∞)⁻¹ * cutIntegral (marker F w) L n) =
    headMoment w L * (∑' n, (↑(n.factorial):ℝ≥0∞)⁻¹ * cutIntegral F L n)
  conv_lhs => rw [tsum_eq_zero_add' ENNReal.summable]
  rw [hz,mul_zero,zero_add,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [marker_cutIntegral hm hw hn hp,← mul_assoc]
  have hfac : (↑((n+1).factorial) : ℝ≥0∞)⁻¹ * ↑(n+1) = (↑(n.factorial) : ℝ≥0∞)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]
    rw [mul_right_comm, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  rw [hfac,mul_left_comm]

#print axioms erase_coordinate
#print axioms markPiece_measurable
#print axioms markPiece_integral
#print axioms marker_cutIntegral
#print axioms marker_cost
end GreavesQuadratic
