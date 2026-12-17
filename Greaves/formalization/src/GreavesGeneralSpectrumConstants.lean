import GreavesOrdinarySpectrumConstants
import GreavesSeedSupportToRenewal

open Filter MeasureTheory Set GreavesMarkedBudget
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

private theorem exp_decay_nat {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)*u)) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp
    ((tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hu)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))).congr
      (fun n => congrArg Real.exp (by change -u * (n : ℝ) = -(n : ℝ)*u; ring))

theorem general_exponential_spectra_ordinary_limit
    (A B : ℕ → ℝ) (L : ℝ) (hA : Tendsto A atTop (𝓝 L)) (hB : ∀ n, |B n| ≤ A n)
    (b : ℝ) (I : Set ℝ) (hI : MeasurableSet I) (hs : I ⊆ Ioi b)
    (hIfin : (volume : Measure ℝ) I ≠ ∞) (s : ℝ) (hsgn : |s| ≤ 1) :
    Tendsto
      (fun n : ℕ => ∫⁻ t in I,
        ENNReal.ofReal ((A n + s * B n * Real.exp (-(n : ℝ)*(t-b)))/2)) atTop
      (𝓝 (ENNReal.ofReal (L/2) * (volume : Measure ℝ) I)) := by
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp
    (Metric.isBounded_range_of_tendsto A hA)
  have hM_A (n : ℕ) : A n ≤ M := by
    have hn := Metric.mem_closedBall.mp (hM (mem_range_self n))
    rw [Real.dist_eq, sub_zero] at hn
    exact (le_abs_self _).trans hn
  have hMp : 0 ≤ M := (abs_nonneg _).trans ((hB 0).trans (hM_A 0))
  have hIae : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, t ∈ Ioi b :=
    (ae_restrict_mem hI).mono fun _ ht => hs ht
  have hdom :
      Tendsto
        (fun n : ℕ => ∫⁻ t in I,
          ENNReal.ofReal ((A n + s * B n * Real.exp (-(n : ℝ)*(t-b)))/2)) atTop
        (𝓝 (∫⁻ _ in I, ENNReal.ofReal (L/2))) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal M)
      (fun n => by fun_prop) ?_ ?_ ?_
    · intro n
      filter_upwards [hIae] with t ht
      have ht' : 0 < t-b := sub_pos.mpr ht
      have hex : Real.exp (-(n : ℝ)*(t-b)) ≤ 1 := by
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr
          (show -(n : ℝ)*(t-b) ≤ (0:ℝ) from
            mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) ht'.le)
      have hab : |s * B n| ≤ M := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hsgn (abs_nonneg _)).trans
          (by simpa only [one_mul] using (hB n).trans (hM_A n))
      have hter : s * B n * Real.exp (-(n : ℝ)*(t-b)) ≤ M := by
        apply (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hab) (Real.exp_nonneg _)).trans
        simpa using mul_le_mul_of_nonneg_left hex hMp
      exact ENNReal.ofReal_le_ofReal (by linarith [hM_A n])
    · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIfin
    · filter_upwards [hIae] with t ht
      have hterm : Tendsto (fun n => s * B n * Real.exp (-(n : ℝ)*(t-b))) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n : ℕ => M * Real.exp (-(n : ℝ)*(t-b))) (fun n => ?_) ?_
        · have hab : |s * B n| ≤ M := by
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right hsgn (abs_nonneg _)).trans
              (by simpa only [one_mul] using (hB n).trans (hM_A n))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_mul_of_nonneg_right hab (Real.exp_nonneg _)
        · simpa using (exp_decay_nat (sub_pos.mpr ht)).const_mul M
      have htend := (hA.add hterm).div_const (2 : ℝ)
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (L/2)).comp
        (by simpa using htend)
  simpa [lintegral_const, Measure.restrict_apply, univ_inter] using hdom

def nearTail (b : ℝ) := Ioc b (b+1)

def baseExp (a b A B s t : ℝ) := (A+s*B*Real.exp (-a*(t-b)))/2

lemma continuous_at_tail_start_nonneg {b : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ᵐ t ∂(volume : Measure ℝ).restrict (nearTail b), 0 ≤ f t) : 0 ≤ f b := by
  have hmn : (fun t => min (f t) 0) =ᵐ[(volume : Measure ℝ).restrict (Ioc b (b+1))]
      (fun _ => 0) := h.mono fun _ ht => min_eq_right ht
  rw [restrict_Ioc_eq_restrict_Icc] at hmn
  have he := Measure.eqOn_Icc_of_ae_eq (μ := (volume : Measure ℝ))
    (show b ≠ b+1 by linarith) hmn
    (hf.min continuous_const).continuousOn continuous_const.continuousOn
    (show b ∈ Icc b (b+1) from ⟨le_refl _,by linarith⟩)
  exact min_eq_right_iff.mp he

lemma baseExp_params_bound (a b A B : ℝ)
    (h : ∀ᵐ t ∂(volume : Measure ℝ).restrict (nearTail b),
      0 ≤ baseExp a b A B 1 t ∧ 0 ≤ baseExp a b A B (-1) t) : |B| ≤ A := by
  have hp := continuous_at_tail_start_nonneg (f := baseExp a b A B 1)
    (by unfold baseExp; fun_prop) (h.mono fun _ hx => hx.1)
  have hm := continuous_at_tail_start_nonneg (f := baseExp a b A B (-1))
    (by unfold baseExp; fun_prop) (h.mono fun _ hx => hx.2)
  simp [baseExp] at hp hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma baseExp_total_mass (a b A B : ℝ)
    (h : ∀ᵐ t ∂(volume : Measure ℝ).restrict (nearTail b),
      0 ≤ baseExp a b A B 1 t ∧ 0 ≤ baseExp a b A B (-1) t) :
    (∫⁻ t in nearTail b, ENNReal.ofReal (baseExp a b A B 1 t)) +
      (∫⁻ t in nearTail b, ENNReal.ofReal (baseExp a b A B (-1) t)) = ENNReal.ofReal A := by
  rw [← lintegral_add_left (by unfold baseExp; fun_prop)]
  calc
    _ = ∫⁻ _ in nearTail b, ENNReal.ofReal A := by
      apply lintegral_congr_ae
      filter_upwards [h] with t ht
      rw [← ENNReal.ofReal_add ht.1 ht.2]
      congr 1
      unfold baseExp
      ring
    _ = _ := by simp [nearTail, Real.volume_Ioc]

/-- For one positive kernel and any level b, a single unit window determines
the limit of the common damped constant. The exponential odd/even defect
vanishes on every other bounded measurable window above b. -/
theorem general_ordinary_spectrum_constants
    (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) (hC : ∀ n, Measurable (C n))
    (b : ℝ) (A B : ℕ → ℝ)
    (hPos : ∀ n : ℕ, ∀ᵐ t ∂(volume : Measure ℝ).restrict (nearTail b),
      0 ≤ baseExp (n : ℝ) b (A n) (B n) 1 t ∧ 0 ≤ baseExp (n : ℝ) b (A n) (B n) (-1) t)
    (hE : ∀ (n : ℕ) I, MeasurableSet I → I ⊆ Ioi b → BddAbove I →
      evenBandMass I C (fun _ => dampedWeight (n : ℝ)) =
        ∫⁻ t in I, ENNReal.ofReal (baseExp (n : ℝ) b (A n) (B n) 1 t))
    (hO : ∀ (n : ℕ) I, MeasurableSet I → I ⊆ Ioi b → BddAbove I →
      oddBandMass I C (fun _ => dampedWeight (n : ℝ)) =
        ∫⁻ t in I, ENNReal.ofReal (baseExp (n : ℝ) b (A n) (B n) (-1) t))
    (hfE : evenBandMass (nearTail b) C undampedWeight ≠ ∞)
    (hfO : oddBandMass (nearTail b) C undampedWeight ≠ ∞) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ I, MeasurableSet I → I ⊆ Ioi b → BddAbove I →
        evenBandMass I C undampedWeight = ENNReal.ofReal c * (volume : Measure ℝ) I ∧
        oddBandMass I C undampedWeight = ENNReal.ofReal c * (volume : Measure ℝ) I := by
  have hB (n : ℕ) : |B n| ≤ A n := baseExp_params_bound n b (A n) (B n) (hPos n)
  have hAn (n : ℕ) : 0 ≤ A n := (abs_nonneg _).trans (hB n)
  let total0 := evenBandMass (nearTail b) C undampedWeight +
    oddBandMass (nearTail b) C undampedWeight
  have hf0 : total0 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hfE,hfO⟩
  let L := total0.toReal
  have hm : MeasurableSet (nearTail b) := measurableSet_Ioc
  have hs : nearTail b ⊆ Ioi b := fun _ ht => ht.1
  have hb : BddAbove (nearTail b) := ⟨b+1, fun _ hx => hx.2⟩
  have hTot (n : ℕ) :
      evenBandMass (nearTail b) C (fun _ => dampedWeight (n : ℝ)) +
        oddBandMass (nearTail b) C (fun _ => dampedWeight (n : ℝ)) =
          ENNReal.ofReal (A n) := by
    rw [hE n _ hm hs hb, hO n _ hm hs hb]
    exact baseExp_total_mass _ _ _ _ (hPos n)
  have hT := (evenBandMass_damped_tendsto (nearTail b) hm _ hC).add
    (oddBandMass_damped_tendsto (nearTail b) hm _ hC)
  have hA : Tendsto A atTop (𝓝 L) := by
    have hlim := (ENNReal.continuousAt_toReal hf0).tendsto.comp hT
    simp only [Function.comp_def, hTot, ENNReal.toReal_ofReal (hAn _)] at hlim
    simpa only [L, total0] using hlim
  refine ⟨L/2, div_nonneg ENNReal.toReal_nonneg (by norm_num), ?_⟩
  intro I hI hIs hIb
  have hIf : (volume : Measure ℝ) I ≠ ∞ := by
    obtain ⟨R,hR⟩ := hIb
    exact ((measure_mono (show I ⊆ Ioc b R from fun t ht => ⟨hIs ht,hR ht⟩)).trans_lt
      (by simp [Real.volume_Ioc])).ne
  constructor
  · apply tendsto_nhds_unique (evenBandMass_damped_tendsto I hI _ hC)
    have h := general_exponential_spectra_ordinary_limit A B L hA hB b I hI hIs hIf 1 (by norm_num)
    exact h.congr fun n => (hE n I hI hIs hIb).symm
  · apply tendsto_nhds_unique (oddBandMass_damped_tendsto I hI _ hC)
    have h := general_exponential_spectra_ordinary_limit A B L hA hB b I hI hIs hIf (-1) (by norm_num)
    exact h.congr fun n => (hO n I hI hIs hIb).symm

lemma sumDiffProfile_shift_left (a b A B t : ℝ) :
    GreavesSupport.sumDiffProfile a A B t =
      baseExp a b A (B*Real.exp (-a*b)) 1 t := by
  unfold GreavesSupport.sumDiffProfile baseExp
  rw [one_mul, mul_assoc B, ← Real.exp_add]
  congr 3
  ring

#print axioms general_ordinary_spectrum_constants
#print axioms sumDiffProfile_shift_left

end GreavesQuadratic

#print axioms GreavesQuadratic.exp_decay_nat
