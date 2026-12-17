import GreavesDampedLoss
import GreavesMarkIntegral
import GreavesMarkRealBridge
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

open Filter MeasureTheory Set GreavesSecondOrder
open scoped Topology ENNReal BigOperators

namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 700000

def oddWindow : Set ℝ := Ioo 1 2

def oddMeasure := (volume : Measure ℝ).restrict oddWindow

instance : SigmaFinite oddMeasure := by unfold oddMeasure; infer_instance

def oddBandMass (I : Set ℝ) (C W : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) :=
  ∑' n, if n % 2 = 1 then bandOrder I n (C n) (W n) else 0

def oddOtherBandMass (I : Set ℝ) (C W : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) :=
  ∑' n, if n % 2 = 1 ∧ n ≠ 1 then bandOrder I n (C n) (W n) else 0

lemma measurableSet_oddWindow : MeasurableSet oddWindow := measurableSet_Ioo

lemma oddWindow_restrict {I : Set ℝ} (hI : I ⊆ oddWindow) :
    oddMeasure.restrict I = (volume : Measure ℝ).restrict I :=
  Measure.restrict_restrict_of_subset hI

lemma setIntegral_on_oddWindow {I : Set ℝ} (hI : MeasurableSet I) (f : ℝ → ℝ) :
    (∫ t in I, f t ∂oddMeasure) = ∫ t in I ∩ oddWindow, f t ∂(volume : Measure ℝ) := by
  rw [oddMeasure, Measure.restrict_restrict hI]

lemma coordinate_le_total {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i) (i : Fin n) :
    z i ≤ total z := Finset.single_le_sum (fun j _ => hz j) (Finset.mem_univ i)

lemma positiveBox_restrict_band_eq_box {I : Set ℝ}
    (hI : MeasurableSet I) (hsub : I ⊆ oddWindow) (n : ℕ) :
    (positiveBox n).restrict (total ⁻¹' I) = (box n).restrict (total ⁻¹' I) := by
  let V := Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
  have h₁ : box n = V.restrict (Set.univ.pi (fun _ => Ioo 0 2)) :=
    (Measure.restrict_pi_pi _ _).symm
  have h₂ : positiveBox n = V.restrict (Set.univ.pi (fun _ => Ioi 0)) :=
    (Measure.restrict_pi_pi _ _).symm
  rw [h₁,h₂, Measure.restrict_restrict (measurable_total hI),
    Measure.restrict_restrict (measurable_total hI)]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_univ_pi, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h,fun i => ⟨hn i, (coordinate_le_total (fun j => (hn j).le) i).trans_lt (hsub h).2⟩⟩
  · rintro ⟨h,hn⟩
    exact ⟨h,fun i => (hn i).1⟩

theorem bandOrder_as_box {I : Set ℝ} (hI : MeasurableSet I) (hsub : I ⊆ oddWindow)
    (n : ℕ) (C W : (Fin n → ℝ) → ℝ≥0∞) :
    bandOrder I n C W = (↑(n.factorial) : ℝ≥0∞)⁻¹ *
      ∫⁻ z in total ⁻¹' I, (C z * ∏ i, ENNReal.ofReal (z i)⁻¹) * W z ∂box n := by
  unfold bandOrder
  have hEq (z : Fin n → ℝ) :
      I.indicator (fun _ => (1:ℝ≥0∞)) (total z) * (C z * ∏ i, ENNReal.ofReal (z i)⁻¹) * W z =
        (total ⁻¹' I).indicator (fun z => (C z * ∏ i, ENNReal.ofReal (z i)⁻¹) * W z) z := by
    by_cases hz : total z ∈ I
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ total ⁻¹' I from hz),one_mul]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (show z ∉ total ⁻¹' I from hz),
        zero_mul,zero_mul]
  simp_rw [hEq]
  rw [lintegral_indicator (measurable_total hI), positiveBox_restrict_band_eq_box hI hsub]

lemma level_one_singleton {K : GreavesQuadratic.Kernel} (h0 : K 0 Fin.elim0 = 1)
    (hlevel : GreavesQuadratic.boxLevel K 2) :
    ∀ᵐ t ∂oddMeasure, kernelSingleton K t = 1 := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hem : MeasurePreserving e.symm (window 2) (box 1) :=
    (measurePreserving_piUnique (fun _ : Fin 1 => window 2)).symm
  have hlt := hem.quasiMeasurePreserving.ae (hlevel 1)
  have hsub : oddMeasure ≤ window 2 :=
    Measure.restrict_mono (show oddWindow ⊆ Ioo 0 2 from fun t ht => ⟨zero_lt_one.trans ht.1,ht.2⟩) le_rfl
  filter_upwards [ae_mono hsub hlt, ae_restrict_mem (μ := volume) measurableSet_oddWindow] with t ht hw
  have heq (i : Fin 1) : e.symm t i = t := by fin_cases i; rfl
  have hh := ht (by simpa only [Fin.sum_univ_one, heq] using hw.1)
  have hsing : (Finset.univ : Finset (Fin 1)) = {0} := by decide
  have hExp := packetMobius_insert (kernelOnPacket K (e.symm t)) (a := (0:Fin 1))
      (T := ∅) (by simp)
  rw [hsing] at hh
  have hMobEmpty (F : Finset (Fin 1) → ℝ) : packetMobius F ∅ = F ∅ := by simp [packetMobius]
  rw [show (insert (0:Fin 1) ∅) = ({0} : Finset (Fin 1)) by rfl, hh, hMobEmpty, hMobEmpty] at hExp
  change 0 = kernelOnPacket K (e.symm t) {0} - kernelOnPacket K (e.symm t) ∅ at hExp
  rw [kernelOnPacket_singleton, heq, kernelOnPacket_empty, h0] at hExp
  linarith

lemma singletonBandOrder {I : Set ℝ} (hI : MeasurableSet I) (hsub : I ⊆ oddWindow)
    {K : GreavesQuadratic.Kernel} (hK : ∀ᵐ t ∂oddMeasure, kernelSingleton K t = 1)
    (W : (Fin 1 → ℝ) → ℝ≥0∞) :
    bandOrder I 1 (GreavesQuadratic.ennKernel K 1) W =
      ∫⁻ t in I, ENNReal.ofReal t⁻¹ * W (fun _ => t) ∂(volume : Measure ℝ) := by
  rw [bandOrder_as_box hI hsub]
  norm_num [Nat.factorial]
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hem : MeasurePreserving e.symm (window 2) (box 1) :=
    (measurePreserving_piUnique (fun _ : Fin 1 => window 2)).symm
  rw [← lintegral_indicator (measurable_total hI), ← hem.lintegral_comp_emb e.symm.measurableEmbedding]
  have heq (t : ℝ) : e.symm t = fun _ => t := by funext i; fin_cases i; rfl
  simp only [heq]
  have hf (t : ℝ) : total (fun _ : Fin 1 => t) = t := by simp [total]
  have hInd (t : ℝ) : (total ⁻¹' I).indicator (fun z : Fin 1 → ℝ =>
      GreavesQuadratic.ennKernel K 1 z * ENNReal.ofReal (z 0)⁻¹ * W z) (fun _ => t) =
      I.indicator (fun t => ENNReal.ofReal (kernelSingleton K t) * ENNReal.ofReal t⁻¹ * W (fun _ => t)) t := by
    have hh : (fun _ : Fin 1 => t) ∈ total ⁻¹' I ↔ t ∈ I := by
      change total (fun _ : Fin 1 => t) ∈ I ↔ t ∈ I
      rw [hf]
    by_cases ht : t ∈ I
    · rw [Set.indicator_of_mem (hh.mpr ht), Set.indicator_of_mem ht]; rfl
    · rw [Set.indicator_of_notMem (fun h => ht (hh.mp h)), Set.indicator_of_notMem ht]
  simp_rw [hInd]
  rw [lintegral_indicator hI]
  have hrestrict : (window 2).restrict I = (volume : Measure ℝ).restrict I :=
    Measure.restrict_restrict_of_subset
      (show I ⊆ Ioo 0 2 from fun t ht => ⟨zero_lt_one.trans (hsub ht).1,(hsub ht).2⟩)
  rw [hrestrict]
  apply lintegral_congr_ae
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hK] with t ht
  simp [ht]

lemma oddBandMass_decompose (I : Set ℝ) (C W : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) :
    oddBandMass I C W = bandOrder I 1 (C 1) (W 1) + oddOtherBandMass I C W := by
  unfold oddBandMass oddOtherBandMass
  conv_lhs => rw [ENNReal.tsum_eq_add_tsum_ite 1]
  norm_num only [Nat.reduceMod, ite_true]
  congr 1
  apply tsum_congr
  intro n
  by_cases hn : n = 1 <;> by_cases hp : n % 2 = 1 <;> simp [hn,hp]

lemma oddSingletonBand_undamped {I : Set ℝ} (hI : MeasurableSet I) (hsub : I ⊆ oddWindow)
    {K : GreavesQuadratic.Kernel} (hK : ∀ᵐ t ∂oddMeasure, kernelSingleton K t = 1) :
    bandOrder I 1 (GreavesQuadratic.ennKernel K 1) (undampedWeight 1) =
      ∫⁻ t in I, ENNReal.ofReal t⁻¹ ∂(volume : Measure ℝ) := by
  simp [singletonBandOrder hI hsub hK, undampedWeight]

lemma oddSingletonBand_damped {I : Set ℝ} (hI : MeasurableSet I) (hsub : I ⊆ oddWindow)
    {K : GreavesQuadratic.Kernel} (hK : ∀ᵐ t ∂oddMeasure, kernelSingleton K t = 1)
    {a : ℝ} (ha : 0 ≤ a) :
    bandOrder I 1 (GreavesQuadratic.ennKernel K 1) (dampedWeight a) =
      ∫⁻ t in I, ENNReal.ofReal (oddSingleton a t) ∂(volume : Measure ℝ) := by
  rw [singletonBandOrder hI hsub hK]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) hI] with t ht
  simp only [dampedWeight, Fin.prod_univ_one, oddSingleton, div_eq_mul_inv]
  rw [mul_comm, ← ENNReal.ofReal_mul (keep_nonneg ha (zero_lt_one.trans (hsub ht).1).le)]
  rfl

lemma oddOtherBandMass_damped_le {a : ℝ} (ha : 0 ≤ a) (I : Set ℝ)
    (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) :
    oddOtherBandMass I C (fun _ => dampedWeight a) ≤ oddOtherBandMass I C undampedWeight := by
  unfold oddOtherBandMass
  apply ENNReal.tsum_le_tsum
  intro n
  split_ifs
  · unfold bandOrder
    apply mul_le_mul_right
    apply lintegral_mono_ae
    filter_upwards [positiveBox_ae n] with z hz
    apply mul_le_mul_right
    unfold dampedWeight undampedWeight
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (Finset.prod_le_one₀ (fun i _ => keep_nonneg ha (hz i).le) (fun i _ => keep_le_one _ _))
  · exact le_rfl

lemma bandOrder_three_le_oddOther (I : Set ℝ)
    (C W : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) :
    bandOrder I 3 (C 3) (W 3) ≤ oddOtherBandMass I C W := by
  simpa [oddOtherBandMass] using ENNReal.le_tsum (f := fun n : ℕ => if n % 2 = 1 ∧ n ≠ 1 then bandOrder I n (C n) (W n) else 0) 3

lemma setLIntegral_on_oddWindow {I : Set ℝ} (hI : MeasurableSet I) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in I, f t ∂oddMeasure) = ∫⁻ t in I ∩ oddWindow, f t ∂(volume : Measure ℝ) := by
  rw [oddMeasure, Measure.restrict_restrict hI]

lemma setLIntegral_one_on_oddWindow (I : Set ℝ) :
    (∫⁻ _t in I, (1 : ℝ≥0∞) ∂(volume : Measure ℝ)) = (volume : Measure ℝ) I := by simp

lemma oddSingleton_nonneg_on_window {a : ℝ} (ha : 0 ≤ a) :
    ∀ᵐ t ∂oddMeasure, 0 ≤ oddSingleton a t := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_oddWindow] with t ht
  exact div_nonneg (keep_nonneg ha (zero_lt_one.trans ht.1).le) (zero_lt_one.trans ht.1).le

theorem odd_density_ae_squeeze {K : GreavesQuadratic.Kernel} {a : ℝ} (ha : 0 ≤ a)
    (h0 : K 0 Fin.elim0 = 1) (hLevel : GreavesQuadratic.boxLevel K 2)
    (oa : ℝ → ℝ) (hma : Measurable oa)
    (hn : ∀ᵐ t ∂oddMeasure, 0 ≤ oa t)
    (hO : ∀ I, MeasurableSet I → I ⊆ oddWindow →
      oddBandMass I (GreavesQuadratic.ennKernel K) undampedWeight = (volume : Measure ℝ) I)
    (hOa : ∀ I, MeasurableSet I → I ⊆ oddWindow →
      oddBandMass I (GreavesQuadratic.ennKernel K) (fun _ => dampedWeight a) =
        ∫⁻ t in I, ENNReal.ofReal (oa t) ∂(volume : Measure ℝ)) :
    ∀ᵐ t ∂oddMeasure, 0 ≤ oa t - oddSingleton a t ∧ oa t - oddSingleton a t ≤ 1-1/t := by
  let C := GreavesQuadratic.ennKernel K
  have hK := level_one_singleton h0 hLevel
  have hs (I : Set ℝ) (hI : MeasurableSet I) (hsub : I ⊆ oddWindow) :
      (∫⁻ t in I, ENNReal.ofReal (oddSingleton a t) ∂(volume : Measure ℝ)) ≤
        ∫⁻ t in I, ENNReal.ofReal (oa t) ∂(volume : Measure ℝ) := by
    rw [← oddSingletonBand_damped hI hsub hK ha, ← hOa I hI hsub, oddBandMass_decompose]
    exact le_self_add
  have hu (I : Set ℝ) (hI : MeasurableSet I) (hsub : I ⊆ oddWindow) :
      (∫⁻ t in I, ENNReal.ofReal (oa t) ∂(volume : Measure ℝ)) +
          (∫⁻ t in I, ENNReal.ofReal t⁻¹ ∂(volume : Measure ℝ)) ≤
        (∫⁻ t in I, ENNReal.ofReal (oddSingleton a t) ∂(volume : Measure ℝ)) +
          (volume : Measure ℝ) I := by
    rw [← oddSingletonBand_damped hI hsub hK ha, ← oddSingletonBand_undamped hI hsub hK,
      ← hOa I hI hsub, ← hO I hI hsub, oddBandMass_decompose I C undampedWeight,
      oddBandMass_decompose I C (fun _ => dampedWeight a)]
    rw [add_right_comm (bandOrder I 1 (C 1) (dampedWeight a)), add_assoc]
    have hh := oddOtherBandMass_damped_le ha I C
    exact add_le_add_right (add_le_add_right hh _) _
  have hMS : Measurable (oddSingleton a) := by unfold oddSingleton; fun_prop
  have hLo : (fun t => ENNReal.ofReal (oddSingleton a t)) ≤ᵐ[oddMeasure]
      (fun t => ENNReal.ofReal (oa t)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hMS.ennreal_ofReal
    intro I hI _
    simp_rw [setLIntegral_on_oddWindow hI]
    exact hs (I ∩ oddWindow) (hI.inter measurableSet_oddWindow) inter_subset_right
  have hUp : (fun t => ENNReal.ofReal (oa t) + ENNReal.ofReal t⁻¹) ≤ᵐ[oddMeasure]
      (fun t => ENNReal.ofReal (oddSingleton a t) + 1) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (hma.ennreal_ofReal.add (by fun_prop))
    intro I hI _
    simp_rw [setLIntegral_on_oddWindow hI, Pi.add_apply]
    rw [lintegral_add_left hma.ennreal_ofReal, lintegral_add_left hMS.ennreal_ofReal,
      setLIntegral_one_on_oddWindow]
    exact hu (I ∩ oddWindow) (hI.inter measurableSet_oddWindow) inter_subset_right
  filter_upwards [hLo,hUp,hn,oddSingleton_nonneg_on_window ha,
    ae_restrict_mem (μ := volume) measurableSet_oddWindow] with t hL hU hN hS ht
  have hN₁ := (ENNReal.ofReal_le_ofReal_iff hN).mp hL
  have hN₂ : oa t + t⁻¹ ≤ oddSingleton a t + 1 := by
    rw [← ENNReal.ofReal_add hN (inv_nonneg.mpr (zero_lt_one.trans ht.1).le), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add hS zero_le_one] at hU
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hU
  exact ⟨by linarith,by rw [one_div]; linarith⟩

#print axioms oddSingletonBand_undamped
#print axioms oddSingletonBand_damped
#print axioms oddOtherBandMass_damped_le
#print axioms bandOrder_three_le_oddOther
#print axioms odd_density_ae_squeeze

#print axioms positiveBox_restrict_band_eq_box
#print axioms bandOrder_as_box
#print axioms level_one_singleton
#print axioms singletonBandOrder
#print axioms oddBandMass_decompose

end
end GreavesMarkedBudget
