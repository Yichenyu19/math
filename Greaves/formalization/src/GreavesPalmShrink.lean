import GreavesPalmLevel
import GreavesPalmBudget

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic
local instance (n : ℕ) : SigmaFinite (positiveBox n) := by unfold positiveBox; infer_instance

def shiftedEven (F : ℝ → Kernel) (h x : ℝ) :=
  evenBandMass (palmBandAt h x) (ennKernel (F x)) undampedWeight

theorem measurable_shiftedEven {F : ℝ → Kernel}
    (hF : ∀ n, Measurable (fun q : ℝ × (Fin n → ℝ) => F q.1 n q.2)) (h : ℝ) :
    Measurable (shiftedEven F h) := by
  unfold shiftedEven evenBandMass
  apply Measurable.tsum
  intro n
  by_cases hn : n%2=0
  · simp only [hn,ite_true]
    let C := fun z : Fin (n+1) → ℝ => ENNReal.ofReal (F (z 0) n (z ∘ Fin.succ))
    have hmap : Measurable (fun z : Fin (n+1) → ℝ => (z 0, z ∘ Fin.succ)) :=
      (measurable_pi_apply 0).prodMk (Measurable.of_eval fun i : Fin n => measurable_pi_apply i.succ)
    have hc : Measurable C := (hF n).ennreal_ofReal.comp hmap
    have heq : (fun x => bandOrder (palmBandAt h x) n (ennKernel (F x) n) (undampedWeight n)) =
        palmBandOrder h C := by
      funext x
      unfold palmBandOrder
      have he : markedHead C x = ennKernel (F x) n := by
        funext z
        have hez : (Fin.cons x z : Fin (n+1) → ℝ) ∘ Fin.succ = z := by
          funext i; exact Fin.cons_succ _ _ _
        unfold markedHead C ennKernel
        rw [hez, Fin.cons_zero]
      rw [he]
    rw [heq]
    exact measurable_palmBandOrder h hc
  · simp only [hn,ite_false]
    exact measurable_const

theorem mass_mono_of_ae {F G : Kernel}
    (h : ∀ n, ∀ᵐ ω ∂positiveBox n, F n ω ≤ G n ω) (I : Set ℝ) (n : ℕ) :
    bandOrder I n (ennKernel F n) (undampedWeight n) ≤
      bandOrder I n (ennKernel G n) (undampedWeight n) := by
  unfold bandOrder
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [h n] with z hz
  exact mul_le_mul_left (mul_le_mul_right (mul_le_mul_left
    (ENNReal.ofReal_le_ofReal hz) _) _) _

theorem even_mono_of_ae {F G : Kernel}
    (h : ∀ n, ∀ᵐ ω ∂positiveBox n, F n ω ≤ G n ω) (I : Set ℝ) :
    evenBandMass I (ennKernel F) undampedWeight ≤ evenBandMass I (ennKernel G) undampedWeight := by
  apply ENNReal.tsum_le_tsum
  intro n
  split_ifs
  · exact mass_mono_of_ae h I n
  · exact le_rfl

theorem shift_budget {K : Kernel}
    (hcore : KernelCore K) (hO : oddTailUnit K) {h : ℝ} (hh : 0 < h) (hh' : h < 1) :
    (∫⁻ x, shiftedEven (withHead K) h x ∂largeBase) ≤ ENNReal.ofReal (h*h) := by
  apply palm_even_budget_from_odd_spectrum hh hh' hcore.empty hcore.level hcore.measurable hcore.symm
  exact hO _ measurableSet_Ioo (Ioo_subset_Ioo_right (by linarith))

theorem vanishes_of_linear_estimate {b C : ℝ} {V : ℝ≥0∞} (hb : 0 < b) (hc : 0 ≤ C)
    (h : ∀ r, 0 < r → r < b → ENNReal.ofReal r * V ≤
      ENNReal.ofReal C * ENNReal.ofReal (r*r)) :
    V = 0 := by
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (C*r)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ENNReal.tendsto_ofReal (h0.const_mul C)
  apply le_antisymm _ bot_le
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
  filter_upwards [Ioo_mem_nhdsGT hb] with r hr
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_ne_zero_iff.mpr hr.1)
    ENNReal.ofReal_ne_top).mp ?_
  refine (h r hr.1 hr.2).trans_eq ?_
  rw [ENNReal.ofReal_mul hr.1.le,ENNReal.ofReal_mul hc]
  ac_rfl

def incrementTailProportional (K : Kernel) :=
  ∀ᵐ x ∂largeBase, ∀ h : ℝ, 0 < h → h < 1 →
    ENNReal.ofReal h * shiftedEven (increment K) 4 x =
      ENNReal.ofReal 4 * shiftedEven (increment K) h x

theorem increment_tail_zero {K : Kernel} (hcore : KernelCore K) (hO : oddTailUnit K)
    (hn : positiveNonneg K) (ht : incrementTailProportional K) :
    ∀ᵐ x ∂largeBase, shiftedEven (increment K) 4 x = 0 := by
  apply (lintegral_eq_zero_iff (measurable_shiftedEven
    (measurable_increment_joint hcore.measurable) 4)).mp
  apply vanishes_of_linear_estimate (b := 1) (C := 4) zero_lt_one (by norm_num)
  intro h hh hh'
  refine le_trans ?_ (mul_le_mul_right (shift_budget hcore hO hh hh') (ENNReal.ofReal 4))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ht] with x hx
  rw [hx h hh hh']
  apply mul_le_mul_right
  apply even_mono_of_ae
  intro n
  filter_upwards [hn n] with z hz
  exact sub_le_self _ hz

#print axioms measurable_shiftedEven
#print axioms mass_mono_of_ae
#print axioms even_mono_of_ae
#print axioms shift_budget
#print axioms vanishes_of_linear_estimate
#print axioms increment_tail_zero
end GreavesQuadratic
