import GreavesMarkedReal

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace GreavesMarkedBudget
noncomputable section

def positiveAxis : Measure ℝ := volume.restrict (Ioi 0)
instance : SigmaFinite positiveAxis := by unfold positiveAxis; infer_instance

def positiveBox (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => positiveAxis)

def band (b ε : ℝ) := Ioo 1 (1+ε+b)

def undampedWeight (n : ℕ) (_ : Fin n → ℝ) : ℝ≥0∞ := 1

def dampedWeight (a : ℝ) {n : ℕ} (z : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i, keep a (z i))

def removedWeight (a : ℝ) {n : ℕ} (z : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - ∏ i, keep a (z i))

def bandOrder (I : Set ℝ) (n : ℕ) (C W : (Fin n → ℝ) → ℝ≥0∞) :=
  ((n.factorial : ℝ≥0∞)⁻¹) * ∫⁻ z, 
    (I.indicator (fun _ => (1:ℝ≥0∞)) (total z)) *
      (C z * ∏ i, ENNReal.ofReal (z i)⁻¹) * W z ∂positiveBox n

def evenBandMass (I : Set ℝ) (C W : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) :=
  ∑' n, if n % 2 = 0 then bandOrder I n (C n) (W n) else 0

lemma box_le_positiveBox (n : ℕ) : box n ≤ positiveBox n := by
  have h₁ : box n = (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
      (Set.univ.pi (fun _ => Ioo 0 2)) :=
    (Measure.restrict_pi_pi _ _).symm
  have h₂ : positiveBox n = (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict
      (Set.univ.pi (fun _ => Ioi 0)) :=
    (Measure.restrict_pi_pi _ _).symm
  rw [h₁,h₂]
  exact Measure.restrict_mono (Set.pi_mono (fun _ _ => Ioo_subset_Ioi_self)) le_rfl

lemma positiveBox_ae (n : ℕ) : ∀ᵐ z ∂positiveBox n, ∀ i, 0 < z i := by
  rw [ae_all_iff]
  intro i
  exact Measure.tendsto_eval_ae_ae (ae_restrict_mem measurableSet_Ioi)

lemma measurable_bandOrderIntegrand {I : Set ℝ} {n : ℕ} (hI : MeasurableSet I)
    {C W : (Fin n → ℝ) → ℝ≥0∞} (hC : Measurable C) (hW : Measurable W) :
    Measurable (fun z => I.indicator (fun _ => (1:ℝ≥0∞)) (total z) *
      (C z * ∏ i, ENNReal.ofReal (z i)⁻¹) * W z) := by
  have hm : Measurable (fun z : Fin n → ℝ => I.indicator (fun _ => (1:ℝ≥0∞)) (total z)) :=
    (measurable_const.indicator hI).comp measurable_total
  exact (hm.mul (hC.mul (by fun_prop))).mul hW

theorem evenOrderLoss_le_spectrum (a b ε : ℝ)
    (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) (hC : ∀ n, Measurable (C n)) :
    (∑' n, evenOrderLoss a b ε n (C n)) ≤
      ENNReal.ofReal a * evenBandMass (band b ε) C (fun _ => removedWeight a) := by
  unfold evenBandMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  unfold evenOrderLoss
  split_ifs with hn
  · unfold orderLoss bandOrder
    rw [mul_left_comm]
    apply mul_le_mul_right
    apply le_trans (lintegral_mono' (box_le_positiveBox n) le_rfl)
    have hBand : MeasurableSet (band b ε) := measurableSet_Ioo
    have hW : Measurable (removedWeight a : (Fin n → ℝ) → ℝ≥0∞) := by
      unfold removedWeight keep; fun_prop
    rw [← lintegral_const_mul _ (measurable_bandOrderIntegrand hBand (hC n) hW)]
    apply lintegral_mono
    intro z
    unfold lossIntegrand packetMass removedWeight
    by_cases hz : total z ∈ Ioo 1 (1+ε+b)
    · simp only [hz, ite_true, band, Set.indicator_of_mem hz, one_mul]
      apply le_of_eq; ac_rfl
    · simp only [hz, ite_false, band, Set.indicator_of_notMem hz, zero_mul, mul_zero,
        le_refl]
  · simp

theorem evenBandMass_decomposition {a : ℝ} (ha : 0 ≤ a) {I : Set ℝ} (hI : MeasurableSet I)
    (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) (hC : ∀ n, Measurable (C n)) :
    evenBandMass I C undampedWeight =
      evenBandMass I C (fun _ => dampedWeight a) +
        evenBandMass I C (fun _ => removedWeight a) := by
  unfold evenBandMass
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro n
  split_ifs with hn
  · unfold bandOrder
    rw [← mul_add, ← lintegral_add_left
       (measurable_bandOrderIntegrand hI (hC n) (by unfold dampedWeight keep; fun_prop))]
    apply congrArg (fun x : ℝ≥0∞ => ((n.factorial : ℝ≥0∞)⁻¹) * x)
    apply lintegral_congr_ae
    filter_upwards [positiveBox_ae n] with z hz
    rw [← mul_add]
    have h₁ : 0 ≤ ∏ i, keep a (z i) :=
      Finset.prod_nonneg (fun i _ => keep_nonneg ha (hz i).le)
    have h₂ : (∏ i, keep a (z i)) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => keep_nonneg ha (hz i).le) (fun i _ => keep_le_one _ _)
    unfold dampedWeight removedWeight undampedWeight
    rw [← ENNReal.ofReal_add h₁ (sub_nonneg.mpr h₂), add_sub_cancel, ENNReal.ofReal_one]
  · simp

theorem evenOrderLoss_le_damped_difference {a b ε : ℝ} (ha : 0 ≤ a)
    (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) (hC : ∀ n, Measurable (C n))
    (hFinite : evenBandMass (band b ε) C undampedWeight ≠ ∞) :
    (∑' n, evenOrderLoss a b ε n (C n)) ≤
      ENNReal.ofReal a * (evenBandMass (band b ε) C undampedWeight -
        evenBandMass (band b ε) C (fun _ => dampedWeight a)) := by
  have hBand : MeasurableSet (band b ε) := measurableSet_Ioo
  have hd := evenBandMass_decomposition ha hBand C hC
  have hDampFinite : evenBandMass (band b ε) C (fun _ => dampedWeight a) ≠ ∞ := by
    intro he
    simp [hd, he] at hFinite
  rw [hd, ENNReal.add_sub_cancel_left hDampFinite]
  exact evenOrderLoss_le_spectrum a b ε C hC

lemma integral_exp_tail_le {a u : ℝ} (ha : 0 < a) (hu : 1 ≤ u) :
    (∫ t in Ioo 1 u, Real.exp (-a*(t-1)) ∂(volume : Measure ℝ)) ≤ 1/a := by
  have hc : Continuous (fun t : ℝ => Real.exp (-a*(t-1))) := by fun_prop
  have hi := hc.intervalIntegrable (μ := volume) 1 u
  have hderiv (t : ℝ) :
      HasDerivAt (fun t : ℝ => Real.exp (-a * (t-1)) / (-a)) (Real.exp (-a*(t-1))) t := by
    have h := ((((hasDerivAt_id t).sub_const 1).const_mul (-a)).exp).div_const (-a)
    simpa only [id_eq, mul_one, mul_div_cancel_right₀ _ (neg_ne_zero.mpr ha.ne')] using h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hi]
  rw [sub_self, mul_zero, Real.exp_zero]
  calc
    _ = (1-Real.exp (-a*(u-1)))/a := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_nonneg _)) ha.le

theorem even_loss_from_density_envelope {a b ε : ℝ} (ha : 0 < a)
    (hw : 0 ≤ ε+b) (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) (hC : ∀ n, Measurable (C n))
    (ea : ℝ → ℝ) (hi : Integrable ea ((volume : Measure ℝ).restrict (band b ε)))
    (hn : ∀ᵐ t ∂((volume : Measure ℝ).restrict (band b ε)), 0 ≤ ea t)
    (hE : evenBandMass (band b ε) C undampedWeight = (volume : Measure ℝ) (band b ε))
    (hEa : evenBandMass (band b ε) C (fun _ => dampedWeight a) =
      ENNReal.ofReal (∫ t in band b ε, ea t ∂(volume : Measure ℝ)))
    (henv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (band b ε)),
      a * (1-ea t) ≤ 1+Real.exp (-a*(t-1))) :
    (∑' n, evenOrderLoss a b ε n (C n)) ≤ ENNReal.ofReal (ε+b+1/a) := by
  have hVol : (volume : Measure ℝ) (band b ε) = ENNReal.ofReal (ε+b) := by
    unfold band
    rw [Real.volume_Ioo]
    congr 1; ring
  have h := evenOrderLoss_le_damped_difference ha.le C hC (by rw [hE,hVol]; exact ENNReal.ofReal_ne_top)
  rw [hE,hVol,hEa, ← ENNReal.ofReal_sub _ (integral_nonneg_of_ae hn),
    ← ENNReal.ofReal_mul ha.le] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  let V := (volume : Measure ℝ).restrict (band b ε)
  have : IsFiniteMeasure V := ⟨by rw [Measure.restrict_apply_univ, hVol]; exact ENNReal.ofReal_lt_top⟩
  have hOne : (∫ _t, (1:ℝ) ∂V) = ε+b := by
    simp only [integral_const, smul_eq_mul, mul_one, V, measureReal_def, Measure.restrict_apply_univ,
      hVol, ENNReal.toReal_ofReal hw]
  have hExpCont : Continuous (fun t : ℝ => Real.exp (-a*(t-1))) := by fun_prop
  have hExpInt : Integrable (fun t : ℝ => Real.exp (-a*(t-1))) V := by
    rw [show V = volume.restrict (Ioo 1 (1+ε+b)) by rfl]
    exact ((hExpCont.intervalIntegrable (μ := volume) 1 (1+ε+b)).1).mono_set Ioo_subset_Ioc_self
  have hμ := integral_mono_ae (((integrable_const (1:ℝ)).sub hi).const_mul a)
    ((integrable_const (1:ℝ)).add hExpInt) henv
  rw [integral_const_mul] at hμ
  change a * (∫ t, (1-ea t) ∂V) ≤ ∫ t, (1+Real.exp (-a*(t-1))) ∂V at hμ
  rw [integral_sub (integrable_const (1:ℝ)) hi,
    integral_add (integrable_const (1:ℝ)) hExpInt, hOne] at hμ
  have ht := integral_exp_tail_le ha (u := 1+ε+b) (by linarith)
  change (∫ t, Real.exp (-a*(t-1)) ∂V) ≤ 1/a at ht
  linarith

/-- The exact real inequality in R36's marked budget, from the continuous
kernel, its even spectral densities and its depleted one- and three-body kernels. -/
theorem r36_marked_budget_from_spectrum {a b ε d : ℝ}
    (ha : 2 ≤ a) (hb : b ≤ 2) (he : 0 < ε) (he' : ε < 1)
    (hw : 0 ≤ ε+b) (hd : 0 ≤ d)
    (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) (hC : ∀ n, Measurable (C n))
    (hSym : ∀ n (e : Equiv.Perm (Fin n)) z, C n (z ∘ e) = C n z)
    (ea : ℝ → ℝ) (hi : Integrable ea ((volume : Measure ℝ).restrict (band b ε)))
    (hn : ∀ᵐ t ∂((volume : Measure ℝ).restrict (band b ε)), 0 ≤ ea t)
    (hE : evenBandMass (band b ε) C undampedWeight = (volume : Measure ℝ) (band b ε))
    (hEa : evenBandMass (band b ε) C (fun _ => dampedWeight a) =
      ENNReal.ofReal (∫ t in band b ε, ea t ∂(volume : Measure ℝ)))
    (henv : ∀ᵐ t ∂((volume : Measure ℝ).restrict (band b ε)),
      a * (1-ea t) ≤ 1+Real.exp (-a*(t-1)))
    (hD₁ : ∀ᵐ y ∂((volume : Measure ℝ).restrict (Ioo 1 (1+ε))),
      depletedKernel a b (C 2) (fun _ => y) = ENNReal.ofReal d)
    (D₃ : (Fin 3 → ℝ) → ℝ) (hI₃ : Integrable D₃ (box 3))
    (hN₃ : ∀ᵐ z ∂box 3, 0 ≤ D₃ z)
    (hD₃ : ∀ᵐ z ∂box 3, depletedKernel a b (C 4) z = ENNReal.ofReal (D₃ z)) :
    d * keep a 1 * Real.log (1+ε) +
      (1/162 : ℝ) * (∫ t in Ioo 1 (1+ε), rawRealSlice D₃ t ∂(volume : Measure ℝ)) ≤
      ε+b+1/a := by
  have ha' : 0 < a := by linarith
  exact marked_budget_real_of_ae ha hb he he' hd (add_nonneg hw (div_nonneg (by norm_num) ha'.le))
    C hC hSym (even_loss_from_density_envelope ha' hw C hC ea hi hn hE hEa henv)
    hD₁ D₃ hI₃ hN₃ hD₃

#print axioms r36_marked_budget_from_spectrum
#print axioms integral_exp_tail_le
#print axioms even_loss_from_density_envelope

#print axioms box_le_positiveBox
#print axioms positiveBox_ae
#print axioms measurable_bandOrderIntegrand
#print axioms evenOrderLoss_le_spectrum
#print axioms evenBandMass_decomposition
#print axioms evenOrderLoss_le_damped_difference

end
end GreavesMarkedBudget
