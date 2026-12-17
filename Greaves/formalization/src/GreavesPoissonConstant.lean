import GreavesCutoffLaplace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter MeasureTheory Set GreavesMarkedBudget
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

def expRemainder (t : ℝ) := (Real.exp (-t)-1)/t

def logConstant := (∫ t in Ioc (0:ℝ) 1, expRemainder t) + largeAtomIntegral 1 1

/-- This positive factor cancels between the two uses of the support
rule. Its identification with exp(-EulerGamma) is not needed. -/
def poissonConstant := Real.exp logConstant

theorem poissonConstant_pos : 0 < poissonConstant := Real.exp_pos _

theorem expRemainder_le_one {t : ℝ} (ht : 0 < t) : ‖expRemainder t‖ ≤ 1 := by
  unfold expRemainder
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · exact (le_div_iff₀ ht).mpr (by linarith [Real.add_one_le_exp (-t)])
  · exact (div_le_iff₀ ht).mpr (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le)])

theorem integrable_expRemainder (u : ℝ) : IntegrableOn expRemainder (Ioc 0 u) := by
  have hm : Measurable expRemainder := by unfold expRemainder; fun_prop
  have h : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 u) :=
    integrableOn_const (by simp)
  apply h.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ioc (a := (0:ℝ)) (b := u))] with t ht
  exact expRemainder_le_one ht.1

theorem scale_large_atom {b s : ℝ} (hs : 0 < s) :
    largeAtomIntegral b s = largeAtomIntegral (s*b) 1 := by
  unfold largeAtomIntegral
  rw [← integral_comp_mul_left_Ioi' (fun x => Real.exp (-1*x)/x) b hs,
    smul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [neg_mul,neg_one_mul,← mul_div_assoc]
  rw [mul_div_mul_left _ _ hs.ne']

theorem log_normalization {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    Real.log u + largeAtomIntegral u 1 = logConstant - ∫ t in Ioc 0 u, expRemainder t := by
  have hf := largeAtom_integrable hu zero_lt_one
  have hg : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc u 1) := by
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_Icc
    exact continuousOn_id.inv₀ (fun t ht => (hu.trans_le ht.1).ne')
  have hfi := hf.mono_set (show Ioc u 1 ⊆ Ioi u from Ioc_subset_Ioi_self)
  have h₁ : largeAtomIntegral u 1 = (∫ t in Ioc u 1, Real.exp (-1*t)/t) +
      largeAtomIntegral 1 1 := by
    unfold largeAtomIntegral
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hfi
      (largeAtom_integrable zero_lt_one zero_lt_one), Ioc_union_Ioi_eq_Ioi hu']
  have h₂ : (∫ t in Ioc 0 u, expRemainder t) + (∫ t in Ioc u 1, expRemainder t) =
      (∫ t in Ioc 0 1, expRemainder t) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrable_expRemainder u) ((integrable_expRemainder 1).mono_set
        (Ioc_subset_Ioc_left hu.le)), Ioc_union_Ioc_eq_Ioc hu.le hu']
  have h₃ := integral_inv_of_pos hu zero_lt_one
  rw [intervalIntegral.integral_of_le hu',one_div,Real.log_inv] at h₃
  have h₄ : (∫ t in Ioc u 1, expRemainder t) =
      (∫ t in Ioc u 1, Real.exp (-1*t)/t) - ∫ t in Ioc u 1, t⁻¹ := by
    rw [← integral_sub hfi.integrable hg.integrable]
    apply integral_congr_ae
    filter_upwards with t
    simp only [expRemainder,neg_mul,one_mul,sub_div,one_div]
  unfold logConstant
  linarith only [h₁,h₂,h₃,h₄]

theorem log_normalization_limit :
    Tendsto (fun u : ℝ => Real.log u + largeAtomIntegral u 1)
      (𝓝[>] 0) (𝓝 logConstant) := by
  have hid : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall : Tendsto (fun u : ℝ => ∫ t in Ioc 0 u, expRemainder t) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun u => u) ?_ hid
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hint := norm_setIntegral_le_of_norm_le_const
      (f := expRemainder) (μ := (volume : Measure ℝ)) (s := Ioc 0 u) (C := 1)
      (by simp) (fun _ ht => expRemainder_le_one ht.1)
    simpa only [Measure.real,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (le_of_lt hu),one_mul]
      using hint
  have ht : Tendsto (fun u : ℝ => logConstant - ∫ t in Ioc 0 u, expRemainder t)
      (𝓝[>] 0) (𝓝 logConstant) := by simpa using hsmall.const_sub logConstant
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  exact (log_normalization hu.1 hu.2.le).symm

theorem large_atom_limit {b : ℝ} (hb : 0 < b) :
    Tendsto (fun s : ℝ => s * Real.exp (largeAtomIntegral b s))
      (𝓝[>] 0) (𝓝 (poissonConstant/b)) := by
  have hsb : Tendsto (fun s : ℝ => s*b) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0)).mul_const b
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_pos hu hb
  have ht := ((log_normalization_limit.comp hsb).rexp).div_const b
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  change Real.exp (Real.log (s*b) + largeAtomIntegral (s*b) 1)/b =
    s * Real.exp (largeAtomIntegral b s)
  rw [Real.exp_add,Real.exp_log (mul_pos hs hb),scale_large_atom hs]
  field_simp

#print axioms poissonConstant_pos
#print axioms expRemainder_le_one
#print axioms integrable_expRemainder
#print axioms scale_large_atom
#print axioms log_normalization
#print axioms log_normalization_limit
#print axioms large_atom_limit
end GreavesQuadratic
