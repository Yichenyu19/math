import GreavesCutoffSplit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Exponential

open MeasureTheory Set Filter GreavesSecondOrder
open scoped BigOperators ENNReal
namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 850000
local instance (b : ℝ) : SigmaFinite (largeAxis b) := by unfold largeAxis; infer_instance
local instance (b : ℝ) : SigmaFinite (cutoffAxis b) := by unfold cutoffAxis; infer_instance

def laplaceWeight (s t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-s*t)/t)

def allLaplace (s : ℝ) (K : GreavesQuadratic.Kernel) :=
  weightedSpectrum positiveAxis (laplaceWeight s) (GreavesQuadratic.ennKernel K)

def cutoffLaplace (b s : ℝ) (K : GreavesQuadratic.Kernel) :=
  weightedSpectrum (cutoffAxis b) (laplaceWeight s) (GreavesQuadratic.ennKernel K)

def cutoffCost (b : ℝ) (K : GreavesQuadratic.Kernel) := cutoffLaplace b 0 K

def largeAtomIntegral (b s : ℝ) :=
  ∫ t in Ioi b, Real.exp (-s*t)/t ∂(volume : Measure ℝ)

lemma measurable_laplaceWeight (s : ℝ) : Measurable (laplaceWeight s) := by unfold laplaceWeight; fun_prop

lemma cutoffCost_as_packet_integrals (b : ℝ) (K : GreavesQuadratic.Kernel) :
    cutoffCost b K =
      ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ z, (GreavesQuadratic.ennKernel K n z * ∏ i, ENNReal.ofReal (z i)⁻¹)
          ∂GreavesSupport.tupleMeasure ((volume : Measure ℝ).restrict (Ioc 0 b)) n := by
  unfold cutoffCost cutoffLaplace weightedSpectrum weightedOrder cutoffAxis tupleDensity laplaceWeight
  simp [one_div]

lemma largeAtom_integrable {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-s*t)/t) (Ioi b) := by
  have h := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) b).const_mul (b⁻¹)
  have hm : Measurable (fun t : ℝ => Real.exp (-s*t)/t) := by fun_prop
  apply h.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := b))] with t ht
  have hz := hb.trans ht
  change ‖Real.exp (-s*t)/t‖ ≤ b⁻¹ * Real.exp (-s*t)
  rw [Real.norm_of_nonneg (by positivity),div_eq_mul_inv,mul_comm (b⁻¹)]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hb ht.le) (Real.exp_nonneg _)

lemma largeAtom_ofReal {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    (∫⁻ t, laplaceWeight s t ∂largeAxis b) = ENNReal.ofReal (largeAtomIntegral b s) := by
  exact (ofReal_integral_eq_lintegral_ofReal (largeAtom_integrable hb hs) (by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := b))] with t ht
    exact div_nonneg (Real.exp_nonneg _) (hb.trans ht).le)).symm

lemma largeAtom_nonneg {b s : ℝ} (hb : 0 < b) : 0 ≤ largeAtomIntegral b s := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := b))] with t ht
  exact div_nonneg (Real.exp_nonneg _) (hb.trans ht).le

lemma lintegral_tupleDensity_const (μ : Measure ℝ) [SigmaFinite μ]
    {w : ℝ → ℝ≥0∞} (hw : Measurable w) (n : ℕ) :
    (∫⁻ z, tupleDensity n w z ∂GreavesSupport.tupleMeasure μ n) =
      (∫⁻ t, w t ∂μ)^n := by
  induction n with
  | zero => simp [tupleDensity]
  | succ n ih =>
    have hMp := cons_preserving_const μ n
    rw [← hMp.lintegral_comp (measurable_tupleDensity hw _)]
    change (∫⁻ p : ℝ × (Fin n → ℝ), tupleDensity (n+1) w (Fin.cons p.1 p.2)
      ∂μ.prod (GreavesSupport.tupleMeasure μ n)) = _
    have he (p : ℝ × (Fin n → ℝ)) : tupleDensity (n+1) w (Fin.cons p.1 p.2) =
        w p.1 * tupleDensity n w p.2 := by simp [tupleDensity,Fin.prod_univ_succ]
    simp_rw [he]
    rw [lintegral_prod_mul hw.aemeasurable (measurable_tupleDensity hw n).aemeasurable,ih,pow_succ']
    
lemma poisson_enn_eq_exp {l : ℝ} (hl : 0 ≤ l) :
    (∑' n : ℕ, (↑(n.factorial) : ℝ≥0∞)⁻¹ * (ENNReal.ofReal l)^n) =
      ENNReal.ofReal (Real.exp l) := by
  rw [Real.exp_eq_exp_ℝ]
  have he : NormedSpace.exp l = ∑' n : ℕ, l^n / (n.factorial : ℝ) := congr_fun NormedSpace.exp_eq_tsum_div l
  rw [he, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (Real.summable_pow_div_factorial l)]
  apply tsum_congr
  intro n
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.factorial_pos n),
    ENNReal.ofReal_pow hl,ENNReal.ofReal_natCast,div_eq_mul_inv,mul_comm]

theorem allLaplace_eq_cutoff_exp {K : GreavesQuadratic.Kernel} {b s : ℝ}
    (hb : 0 < b) (hs : 0 < s) (hm : ∀ n, Measurable (K n))
    (hLevel : GreavesQuadratic.positiveLevel K b) :
    allLaplace s K = ENNReal.ofReal (Real.exp (largeAtomIntegral b s)) * cutoffLaplace b s K := by
  unfold allLaplace cutoffLaplace
  rw [weightedSpectrum_cutoff_split hb.le hm hLevel (measurable_laplaceWeight s),mul_comm]
  unfold weightedSpectrum weightedOrder
  simp only [one_mul]
  simp_rw [lintegral_tupleDensity_const (largeAxis b) (measurable_laplaceWeight s),largeAtom_ofReal hb hs]
  rw [poisson_enn_eq_exp (largeAtom_nonneg hb)]

lemma tupleDensity_laplace (s : ℝ) {n : ℕ} (z : Fin n → ℝ) :
    tupleDensity n (laplaceWeight s) z = ENNReal.ofReal (Real.exp (-s*total z)) *
      ∏ i, ENNReal.ofReal (z i)⁻¹ := by
  unfold tupleDensity laplaceWeight total
  simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [Finset.prod_mul_distrib, ← ENNReal.ofReal_prod_of_nonneg (fun i _ => Real.exp_nonneg _),
    ← Real.exp_sum,Finset.mul_sum]

lemma cutoffLaplace_le_cost {b s : ℝ} (hs : 0 ≤ s) (K : GreavesQuadratic.Kernel) :
    cutoffLaplace b s K ≤ cutoffCost b K := by
  unfold cutoffLaplace cutoffCost weightedSpectrum
  apply ENNReal.tsum_le_tsum
  intro n
  unfold weightedOrder
  apply mul_le_mul_right
  apply lintegral_mono_ae
  have hz : ∀ᵐ z ∂GreavesSupport.tupleMeasure (cutoffAxis b) n, ∀ i, 0 < z i := by
    rw [ae_all_iff]
    intro i
    apply Measure.tendsto_eval_ae_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := b))] with t ht
    exact ht.1
  filter_upwards [hz] with z hz
  apply mul_le_mul_right
  rw [tupleDensity_laplace,tupleDensity_laplace]
  simp only [neg_zero,zero_mul,Real.exp_zero,ENNReal.ofReal_one,one_mul]
  have he : ENNReal.ofReal (Real.exp (-s*total z)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs)
      (Finset.sum_nonneg (fun i _ => (hz i).le)))
  simpa only [one_mul] using mul_le_mul_left he (∏ i, ENNReal.ofReal (z i)⁻¹)

theorem allBandMass_le_exponential_laplace {L s : ℝ} (hs : 0 ≤ s) (K : GreavesQuadratic.Kernel)
    (hm : ∀ n, Measurable (K n)) :
    allBandMass (Icc 0 L) (GreavesQuadratic.ennKernel K) undampedWeight ≤
      ENNReal.ofReal (Real.exp (s*L)) * allLaplace s K := by
  unfold allLaplace weightedSpectrum allBandMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  unfold bandOrder weightedOrder undampedWeight
  simp only [mul_one]
  rw [mul_left_comm]
  apply mul_le_mul_right
  have hM : Measurable (fun z : Fin n → ℝ =>
      GreavesQuadratic.ennKernel K n z * tupleDensity n (laplaceWeight s) z) :=
    (hm n).ennreal_ofReal.mul (measurable_tupleDensity (measurable_laplaceWeight s) n)
  rw [← lintegral_const_mul _ hM]
  apply lintegral_mono
  intro z
  change (Icc 0 L).indicator (fun _ => (1:ℝ≥0∞)) (total z) *
    (GreavesQuadratic.ennKernel K n z * ∏ i, ENNReal.ofReal (z i)⁻¹) ≤
    ENNReal.ofReal (Real.exp (s*L)) * (GreavesQuadratic.ennKernel K n z * tupleDensity n (laplaceWeight s) z)
  rw [tupleDensity_laplace]
  by_cases hz : total z ∈ Icc 0 L
  · rw [Set.indicator_of_mem hz,one_mul]
    have he : ENNReal.ofReal (Real.exp (s*L)) * ENNReal.ofReal (Real.exp (-s*total z)) ≥ 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
        (by nlinarith [mul_nonneg hs (sub_nonneg.mpr hz.2)]))
    exact calc
      _ = 1 * (GreavesQuadratic.ennKernel K n z * ∏ i, ENNReal.ofReal (z i)⁻¹) := by rw [one_mul]
      _ ≤ (ENNReal.ofReal (Real.exp (s*L)) * ENNReal.ofReal (Real.exp (-s*total z))) *
            (GreavesQuadratic.ennKernel K n z * ∏ i, ENNReal.ofReal (z i)⁻¹) := mul_le_mul_left he _
      _ = _ := by ac_rfl
  · rw [Set.indicator_of_notMem hz,zero_mul]
    exact zero_le

theorem locally_finite_of_cutoffCost {K : GreavesQuadratic.Kernel} {b : ℝ} (hb : 0 < b)
    (hm : ∀ n, Measurable (K n)) (hLevel : GreavesQuadratic.positiveLevel K b)
    (hCost : cutoffCost b K < ∞) (L : ℝ) :
    allBandMass (Icc 0 L) (GreavesQuadratic.ennKernel K) undampedWeight < ∞ := by
  refine lt_of_le_of_lt (allBandMass_le_exponential_laplace (s := 1) zero_le_one K hm) ?_
  rw [allLaplace_eq_cutoff_exp hb zero_lt_one hm hLevel]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    ((cutoffLaplace_le_cost zero_le_one K).trans_lt hCost))

#print axioms allBandMass_le_exponential_laplace
#print axioms locally_finite_of_cutoffCost
#print axioms cutoffCost_as_packet_integrals
#print axioms largeAtom_integrable
#print axioms largeAtom_ofReal
#print axioms lintegral_tupleDensity_const
#print axioms poisson_enn_eq_exp
#print axioms allLaplace_eq_cutoff_exp
#print axioms tupleDensity_laplace
#print axioms cutoffLaplace_le_cost

end
end GreavesMarkedBudget
