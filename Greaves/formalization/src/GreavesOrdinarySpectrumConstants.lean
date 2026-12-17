import GreavesSpectrumMonotone
import GreavesTailReduction
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

open Filter MeasureTheory Set GreavesMarkedBudget
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

lemma continuous_at_left_nonneg_of_odd_ae {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ᵐ t ∂oddMeasure, 0 ≤ f t) : 0 ≤ f 1 := by
  have hmn : (fun t => min (f t) 0) =ᵐ[oddMeasure] (fun _ => 0) :=
    h.mono fun _ ht => min_eq_right ht
  change (fun t => min (f t) 0) =ᵐ[(volume : Measure ℝ).restrict (Ioo 1 2)] (fun _ => 0) at hmn
  rw [restrict_Ioo_eq_restrict_Icc] at hmn
  have he := Measure.eqOn_Icc_of_ae_eq (μ := (volume : Measure ℝ))
    (show (1 : ℝ) ≠ 2 by norm_num) hmn
    (hf.min continuous_const).continuousOn continuous_const.continuousOn
    (show (1 : ℝ) ∈ Icc 1 2 by norm_num)
  exact min_eq_right_iff.mp he

lemma damped_exponential_parameters_bound {a A B : ℝ}
    (h : ∀ᵐ t ∂oddMeasure, 0 ≤ evenExp a A B t ∧ 0 ≤ oddExp a A B t) : |B| ≤ A := by
  have h₁ := continuous_at_left_nonneg_of_odd_ae (f := evenExp a A B)
    (by unfold evenExp; fun_prop) (h.mono fun _ ht => ht.1)
  have h₂ := continuous_at_left_nonneg_of_odd_ae (f := oddExp a A B)
    (by unfold oddExp; fun_prop) (h.mono fun _ ht => ht.2)
  simp [evenExp] at h₁
  simp [oddExp] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma damped_exponential_total_mass {a A B : ℝ}
    (h : ∀ᵐ t ∂oddMeasure, 0 ≤ evenExp a A B t ∧ 0 ≤ oddExp a A B t) :
    (∫⁻ t in oddWindow, ENNReal.ofReal (evenExp a A B t)) +
      (∫⁻ t in oddWindow, ENNReal.ofReal (oddExp a A B t)) = ENNReal.ofReal A := by
  rw [← lintegral_add_left (by unfold evenExp; fun_prop)]
  calc
    _ = ∫⁻ _ in oddWindow, ENNReal.ofReal A := by
      apply lintegral_congr_ae
      filter_upwards [h] with t ht
      rw [← ENNReal.ofReal_add ht.1 ht.2]
      congr 1
      unfold evenExp oddExp
      ring
    _ = _ := by norm_num [oddWindow, Real.volume_Ioo, Measure.restrict_apply]

private theorem exp_decay_nat {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n : ℕ => Real.exp (-(n : ℝ)*u)) atTop (𝓝 0) :=
  (Real.tendsto_exp_atBot.comp
    ((tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hu)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))).congr
      (fun n => congrArg Real.exp (by change -u * (n : ℝ) = -(n : ℝ)*u; ring))

theorem exponential_spectra_ordinary_limit
    (A B : ℕ → ℝ) (L : ℝ) (hA : Tendsto A atTop (𝓝 L)) (hB : ∀ n, |B n| ≤ A n)
    (I : Set ℝ) (hI : MeasurableSet I) (hs : I ⊆ oddWindow) (s : ℝ) (hsgn : |s| ≤ 1) :
    Tendsto
      (fun n : ℕ => ∫⁻ t in I,
        ENNReal.ofReal ((A n + s * B n * Real.exp (-(n : ℝ)*(t-1)))/2)) atTop
      (𝓝 (ENNReal.ofReal (L/2) * (volume : Measure ℝ) I)) := by
  obtain ⟨M,hM⟩ := (Metric.isBounded_iff_subset_closedBall (0:ℝ)).mp
    (Metric.isBounded_range_of_tendsto A hA)
  have hM_A (n : ℕ) : A n ≤ M := by
    have hn := Metric.mem_closedBall.mp (hM (mem_range_self n))
    rw [Real.dist_eq, sub_zero] at hn
    exact (le_abs_self _).trans hn
  have hMp : 0 ≤ M := (abs_nonneg _).trans ((hB 0).trans (hM_A 0))
  have hIae : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, t ∈ oddWindow :=
    (ae_restrict_mem hI).mono fun _ ht => hs ht
  have hIfin : (volume : Measure ℝ) I ≠ ∞ :=
    ((measure_mono hs).trans_lt (by simp [oddWindow, Real.volume_Ioo])).ne
  have hdom :
      Tendsto
        (fun n : ℕ => ∫⁻ t in I,
          ENNReal.ofReal ((A n + s * B n * Real.exp (-(n : ℝ)*(t-1)))/2)) atTop
        (𝓝 (∫⁻ _ in I, ENNReal.ofReal (L/2))) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal M)
      (fun n => by fun_prop) ?_ ?_ ?_
    · intro n
      filter_upwards [hIae] with t ht
      have ht' : 0 < t-1 := sub_pos.mpr ht.1
      have hex : Real.exp (-(n : ℝ)*(t-1)) ≤ 1 := by
        simpa only [Real.exp_zero] using Real.exp_le_exp.mpr
          (show -(n : ℝ)*(t-1) ≤ (0:ℝ) from
            mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) ht'.le)
      have hab : |s * B n| ≤ M := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hsgn (abs_nonneg _)).trans
          (by simpa only [one_mul] using (hB n).trans (hM_A n))
      have hter : s * B n * Real.exp (-(n : ℝ)*(t-1)) ≤ M := by
        apply (mul_le_mul_of_nonneg_right ((le_abs_self _).trans hab) (Real.exp_nonneg _)).trans
        simpa using mul_le_mul_of_nonneg_left hex hMp
      exact ENNReal.ofReal_le_ofReal (by linarith [hM_A n])
    · rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIfin
    · filter_upwards [hIae] with t ht
      have hterm : Tendsto (fun n => s * B n * Real.exp (-(n : ℝ)*(t-1))) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n : ℕ => M * Real.exp (-(n : ℝ)*(t-1))) (fun n => ?_) ?_
        · have hab : |s * B n| ≤ M := by
            rw [abs_mul]
            exact (mul_le_mul_of_nonneg_right hsgn (abs_nonneg _)).trans
              (by simpa only [one_mul] using (hB n).trans (hM_A n))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_mul_of_nonneg_right hab (Real.exp_nonneg _)
        · simpa using (exp_decay_nat (sub_pos.mpr ht.1)).const_mul M
      have htend := (hA.add hterm).div_const (2 : ℝ)
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (L/2)).comp
        (by simpa using htend)
  simpa [lintegral_const, Measure.restrict_apply, univ_inter] using hdom

/-- Identification of the actual even and odd undamped spectra from their
damped tail shapes. Positivity bounds the exponential coefficients at the
left endpoint, so no signed total-variation convergence is needed. -/
theorem ordinary_spectrum_constants_of_dampedTails {K : Kernel}
    (hK : ∀ n, Measurable (K n)) (hd : ∀ a : ℕ, dampedTails K (a : ℝ))
    (hfE : evenBandMass oddWindow (ennKernel K) undampedWeight ≠ ∞)
    (hfO : oddBandMass oddWindow (ennKernel K) undampedWeight ≠ ∞) :
    ∃ c : ℝ, 0 ≤ c ∧
      ∀ I, MeasurableSet I → I ⊆ oddWindow →
        evenBandMass I (ennKernel K) undampedWeight = ENNReal.ofReal c * (volume : Measure ℝ) I ∧
        oddBandMass I (ennKernel K) undampedWeight = ENNReal.ofReal c * (volume : Measure ℝ) I := by
  classical
  choose A B hn he ho using hd
  have hC (n : ℕ) : Measurable (ennKernel K n) := ENNReal.measurable_ofReal.comp (hK n)
  have hB (n : ℕ) : |B n| ≤ A n := damped_exponential_parameters_bound (hn n)
  have hAn (n : ℕ) : 0 ≤ A n := (abs_nonneg _).trans (hB n)
  let total0 := evenBandMass oddWindow (ennKernel K) undampedWeight +
    oddBandMass oddWindow (ennKernel K) undampedWeight
  have hf0 : total0 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hfE,hfO⟩
  let L := total0.toReal
  have hTot (n : ℕ) :
      evenBandMass oddWindow (ennKernel K) (fun _ => dampedWeight (n : ℝ)) +
        oddBandMass oddWindow (ennKernel K) (fun _ => dampedWeight (n : ℝ)) =
          ENNReal.ofReal (A n) := by
    rw [he n _ measurableSet_oddWindow Subset.rfl, ho n _ measurableSet_oddWindow Subset.rfl]
    exact damped_exponential_total_mass (hn n)
  have hT := (evenBandMass_damped_tendsto oddWindow measurableSet_oddWindow _ hC).add
    (oddBandMass_damped_tendsto oddWindow measurableSet_oddWindow _ hC)
  have hA : Tendsto A atTop (𝓝 L) := by
    have hlim := (ENNReal.continuousAt_toReal hf0).tendsto.comp hT
    simp only [Function.comp_def, hTot, ENNReal.toReal_ofReal (hAn _)] at hlim
    simpa only [L, total0] using hlim
  refine ⟨L/2, div_nonneg ENNReal.toReal_nonneg (by norm_num), ?_⟩
  intro I hI hs
  constructor
  · apply tendsto_nhds_unique (evenBandMass_damped_tendsto I hI _ hC)
    have h := exponential_spectra_ordinary_limit A B L hA hB I hI hs 1 (by norm_num)
    refine h.congr fun n => ?_
    rw [he n I hI hs]
    simp only [evenExp, one_mul]
  · apply tendsto_nhds_unique (oddBandMass_damped_tendsto I hI _ hC)
    have h := exponential_spectra_ordinary_limit A B L hA hB I hI hs (-1) (by norm_num)
    refine h.congr fun n => ?_
    rw [ho n I hI hs]
    simp only [oddExp, neg_mul, one_mul, sub_eq_add_neg]

#print axioms ordinary_spectrum_constants_of_dampedTails
#print axioms damped_exponential_parameters_bound
#print axioms damped_exponential_total_mass
#print axioms exponential_spectra_ordinary_limit

end GreavesQuadratic

#print axioms GreavesQuadratic.exp_decay_nat
