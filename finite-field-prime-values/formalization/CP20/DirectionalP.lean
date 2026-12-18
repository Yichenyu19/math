import CP20.DiscResponse
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Actual directional derivatives of the trace functional
-/
noncomputable section
open PowerSeries Filter Topology
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable [CompleteSpace K] [CharP K 2] [IsAlgClosed K]
variable {A E : PowerSeries K} {η : ℝ} {d : ℕ}

theorem Shape.directional (ha : Shape A d η) (hd : 0 < d) (he : 2 ∣ d) (hf : Fades E) :
    HasDerivAt (fun t => discP (A + C t*E) d) (discResponse A E d) (0:K) := by
  obtain ⟨b,hb',hc⟩ := hf.bounded
  have hb := zero_lt_one.trans_le hb'
  rw [hasDerivAt_iff_tendsto,Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (1/b) (ε/b^2),lt_min (div_pos zero_lt_one hb) (div_pos hε (pow_pos hb 2)),?_⟩
  intro t ht
  rw [dist_zero_right,lt_min_iff,lt_div_iff₀ hb,lt_div_iff₀ (pow_pos hb 2)] at ht
  simp only [sub_zero,map_zero,zero_mul,add_zero,smul_eq_mul,Real.dist_eq]
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
  have h := ha.variation hd he (hf.scale t) ((Cap.C t).mul hc) ht.1
  rw [response_scale] at h
  by_cases hz : t = 0
  · rw [hz,norm_zero,inv_zero,zero_mul];exact hε
  apply lt_of_le_of_lt _ ht.2
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hz),← mul_assoc,← sq,← mul_pow]
  exact h

end CP20.Tate
