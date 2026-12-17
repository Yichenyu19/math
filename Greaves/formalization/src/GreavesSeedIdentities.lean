import GreavesSeedTransforms

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators
noncomputable section
namespace GreavesSupport

lemma seedDegree_nonnegative (ν : Measure ℝ) [SigmaFinite ν] (hν : ∀ᵐ t ∂ν, 0 ≤ t)
    (n : ℕ) : ∀ᵐ t ∂seedDegree ν n, 0 ≤ t := by
  let Y (z : Fin n → ℝ) := ∑ i, z i
  have hY : Measurable Y := by unfold Y; fun_prop
  have hYpos : ∀ᵐ z ∂tupleMeasure ν n, 0 ≤ Y z := by
    have hall : ∀ᵐ z ∂tupleMeasure ν n, ∀ i, 0 ≤ z i :=
      ae_all_iff.mpr (fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually hν)
    filter_upwards [hall] with z hz
    exact Finset.sum_nonneg (fun i _ => hz i)
  have hp := (ae_map_iff hY.aemeasurable (p := fun t : ℝ => 0 ≤ t)
    (measurableSet_le measurable_const measurable_id)).mpr hYpos
  exact hp.filter_mono Measure.smul_absolutelyContinuous.ae_le

lemma seedParity_nonnegative (ν : Measure ℝ) [SigmaFinite ν] (hν : ∀ᵐ t ∂ν, 0 ≤ t)
    (r : ℕ) : ∀ᵐ t ∂seedParity ν r, 0 ≤ t := by
  rw [seedParity, Measure.ae_sum_iff]
  intro n
  split_ifs
  · exact seedDegree_nonnegative ν hν n
  · simp

lemma seedFull_nonnegative (ν : Measure ℝ) [SigmaFinite ν] (hν : ∀ᵐ t ∂ν, 0 ≤ t) :
    ∀ᵐ t ∂seedFull ν, 0 ≤ t := by
  rw [seedFull, Measure.ae_sum_iff]
  exact seedDegree_nonnegative ν hν

def expSeedTail (a c : ℝ) : Measure ℝ :=
  ENNReal.ofReal a • (((volume : Measure ℝ).restrict (Ioi 0)).withDensity
    (fun x => ENNReal.ofReal (Real.exp (-c*x))))

lemma expSeedTail_nonnegative (a c : ℝ) : ∀ᵐ t ∂expSeedTail a c, 0 ≤ t := by
  have hpos : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), 0 ≤ t :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun _ ht => ht.le)
  exact (hpos.filter_mono (withDensity_absolutelyContinuous _ _).ae_le).filter_mono
    Measure.smul_absolutelyContinuous.ae_le

lemma laplace_expSeedTail (a c s : ℝ) (ha : 0 ≤ a) (hs : 0 < s+c) :
    laplace (expSeedTail a c) s = ENNReal.ofReal (a/(s+c)) := by
  unfold laplace expSeedTail
  rw [lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hprod : (∫⁻ x, ((fun x => ENNReal.ofReal (Real.exp (-c*x))) *
      (fun x => ENNReal.ofReal (Real.exp (-s*x)))) x ∂μ) =
        ∫⁻ x, ENNReal.ofReal (Real.exp (-(s+c)*x)) ∂μ := by
    apply lintegral_congr
    intro x
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  rw [hprod, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hs) 0) (Eventually.of_forall fun _ => Real.exp_nonneg _),
    integral_exp_mul_Ioi (neg_neg_of_pos hs), mul_zero, Real.exp_zero,
    smul_eq_mul, ← ENNReal.ofReal_mul ha]
  congr 1
  rw [neg_div_neg_eq]
  ring

lemma laplace_add (μ ν : Measure ℝ) (s : ℝ) : laplace (μ+ν) s = laplace μ s + laplace ν s := by
  simp [laplace, lintegral_add_measure]

lemma laplace_dirac_zero (s : ℝ) : laplace (Measure.dirac 0) s = 1 := by
  simp [laplace]

private def paritySeries (x : ℝ) (p : ℕ) : ℝ :=
  ∑' n : ℕ, if n % 2 = p then x^n/(n.factorial : ℝ) else 0

private lemma summable_paritySeries (x : ℝ) (hx : 0 ≤ x) (p : ℕ) :
    Summable (fun n : ℕ => if n % 2 = p then x^n/(n.factorial : ℝ) else 0) :=
  Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
    (fun n => by split_ifs; exact le_rfl; positivity) (Real.summable_pow_div_factorial x)

private lemma paritySeries_nonnegative (x : ℝ) (hx : 0 ≤ x) (p : ℕ) : 0 ≤ paritySeries x p :=
  tsum_nonneg (fun n => by split_ifs <;> positivity)

private lemma coeff_ofReal (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    ((n.factorial : ℝ≥0∞)⁻¹) * (ENNReal.ofReal x)^n =
      ENNReal.ofReal (x^n/(n.factorial : ℝ)) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hx, ENNReal.div_eq_inv_mul]

lemma laplace_seedFull_ofReal (ν : Measure ℝ) [SigmaFinite ν] (s x : ℝ) (hx : 0 ≤ x)
    (hL : laplace ν s = ENNReal.ofReal x) :
    laplace (seedFull ν) s = ENNReal.ofReal (Real.exp x) := by
  rw [laplace_seedFull, hL]
  simp_rw [coeff_ofReal x hx]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_pow_div_factorial x),
    Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma laplace_seedParity_ofReal (ν : Measure ℝ) [SigmaFinite ν] (s x : ℝ) (hx : 0 ≤ x)
    (hL : laplace ν s = ENNReal.ofReal x) (r : ℕ) :
    laplace (seedParity ν r) s = ENNReal.ofReal (paritySeries x r) := by
  rw [laplace_seedParity, hL, paritySeries,
    ENNReal.ofReal_tsum_of_nonneg (fun n => by split_ifs <;> positivity) (summable_paritySeries x hx r)]
  apply tsum_congr
  intro n
  split_ifs
  · exact coeff_ofReal x hx n
  · exact ENNReal.ofReal_zero.symm

private theorem paritySeries_sub (x : ℝ) (hx : 0 ≤ x) :
    paritySeries x 0 - paritySeries x 1 = Real.exp (-x) := by
  unfold paritySeries
  rw [← (summable_paritySeries x hx 0).tsum_sub (summable_paritySeries x hx 1),
    Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  apply tsum_congr
  intro n
  by_cases hn : n % 2 = 0
  · have he : Even n := Nat.even_iff.mpr hn
    have ho : n % 2 ≠ 1 := by omega
    simp [hn, he.neg_pow]
  · have ho : n % 2 = 1 := by omega
    have hodd : Odd n := Nat.odd_iff.mpr ho
    simp [ho, hodd.neg_pow, neg_div]

private lemma dirac_zero_nonnegative : ∀ᵐ t ∂Measure.dirac (0:ℝ), 0 ≤ t := by
  simp [ae_dirac_eq]

/-- The convolution exponential of the true damped seed, pushed forward by
total radial size, is delta_0 plus constant Lebesgue density. -/
theorem actual_damped_seed_positive (a : ℝ) (ha : 0 ≤ a) :
    seedFull (dampedAxis a) = Measure.dirac 0 + expSeedTail a 0 := by
  have hl (s : ℝ) (hs : 0 < s) :
      laplace (seedFull (dampedAxis a)) s = laplace (Measure.dirac 0 + expSeedTail a 0) s := by
    have hr : 0 < (s+a)/s := div_pos (add_pos_of_pos_of_nonneg hs ha) hs
    have hx : 0 ≤ Real.log ((s+a)/s) := Real.log_nonneg ((le_div_iff₀ hs).mpr (by linarith))
    rw [laplace_seedFull_ofReal _ s _ hx (laplace_dampedAxis a s ha hs), Real.exp_log hr,
      laplace_add, laplace_dirac_zero, laplace_expSeedTail a 0 s ha (by simpa using hs), add_zero,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (div_nonneg ha hs.le)]
    congr 1
    field_simp
  have hRf : laplace (Measure.dirac 0 + expSeedTail a 0) 1 ≠ ∞ := by
    rw [laplace_add, laplace_dirac_zero, laplace_expSeedTail a 0 1 ha (by norm_num)]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.ofReal_ne_top⟩
  exact positive_eq_of_laplace_integer _ _ (seedFull_nonnegative _ (dampedAxis_nonnegative _))
    (by rw [ae_add_measure_iff]; exact ⟨dirac_zero_nonnegative,expSeedTail_nonnegative _ _⟩)
    (by simpa only [hl 1 (by norm_num)] using hRf) hRf
    (fun n => hl _ (by positivity))

/-- The negative convolution exponential expressed as an equality of positive
measures, avoiding subtraction of infinite masses. -/
theorem actual_damped_seed_negative (a : ℝ) (ha : 0 ≤ a) :
    seedParity (dampedAxis a) 0 + expSeedTail a a =
      seedParity (dampedAxis a) 1 + Measure.dirac 0 := by
  have hshape (s : ℝ) (hs : 0 < s) (r : ℕ) :=
    laplace_seedParity_ofReal (dampedAxis a) s (Real.log ((s+a)/s))
      (Real.log_nonneg ((le_div_iff₀ hs).mpr (by linarith))) (laplace_dampedAxis a s ha hs) r
  have hl (s : ℝ) (hs : 0 < s) :
      laplace (seedParity (dampedAxis a) 0 + expSeedTail a a) s =
        laplace (seedParity (dampedAxis a) 1 + Measure.dirac 0) s := by
    let x := Real.log ((s+a)/s)
    have hx : 0 ≤ x := Real.log_nonneg ((le_div_iff₀ hs).mpr (by linarith))
    have hs' := add_pos_of_pos_of_nonneg hs ha
    rw [laplace_add, laplace_add, hshape s hs 0, hshape s hs 1,
      laplace_expSeedTail a a s ha hs', laplace_dirac_zero, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_add (paritySeries_nonnegative x hx 0) (div_nonneg ha hs'.le),
      ← ENNReal.ofReal_add (paritySeries_nonnegative x hx 1) (by norm_num)]
    congr 1
    have he := paritySeries_sub x hx
    rw [show Real.exp (-x) = s/(s+a) by
      unfold x
      rw [Real.exp_neg, Real.exp_log (div_pos hs' hs)]
      field_simp] at he
    have he' : s/(s+a) + a/(s+a) = 1 := by field_simp
    linarith
  have hRf : laplace (seedParity (dampedAxis a) 1 + Measure.dirac 0) 1 ≠ ∞ := by
    rw [laplace_add, hshape 1 (by norm_num), laplace_dirac_zero]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.one_ne_top⟩
  exact positive_eq_of_laplace_integer _ _
    (by rw [ae_add_measure_iff]; exact ⟨seedParity_nonnegative _ (dampedAxis_nonnegative _) _,expSeedTail_nonnegative _ _⟩)
    (by rw [ae_add_measure_iff]; exact ⟨seedParity_nonnegative _ (dampedAxis_nonnegative _) _,dirac_zero_nonnegative⟩)
    (by simpa only [hl 1 (by norm_num)] using hRf) hRf
    (fun n => hl _ (by positivity))

#print axioms laplace_expSeedTail
#print axioms actual_damped_seed_positive
#print axioms actual_damped_seed_negative

end GreavesSupport

#print axioms GreavesSupport.summable_paritySeries

#print axioms GreavesSupport.paritySeries_nonnegative

#print axioms GreavesSupport.coeff_ofReal

#print axioms GreavesSupport.paritySeries_sub

#print axioms GreavesSupport.dirac_zero_nonnegative
