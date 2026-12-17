import GreavesPalmIgnore
import GreavesPalmZero
import GreavesPalmLocalFinite

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

/-- Positive-axis inputs for the bounded-window support theorem. The
normalizing empty value, a singleton bound and any budget are absent. -/
structure LocalPositive (K : Kernel) (b : ℝ) : Prop where
  measurable : ∀ n, Measurable (K n)
  nonneg : positiveNonneg K
  level : positiveLevel K b
  finite : ∀ L : ℝ, allBandMass (Icc 0 L) (ennKernel K) undampedWeight < ∞

def commonDensity (K : Kernel) (b c : ℝ) :=
  ∀ I, MeasurableSet I → I ⊆ Ioo b (b+4) →
    evenBandMass I (ennKernel K) undampedWeight = ENNReal.ofReal c * (volume : Measure ℝ) I ∧
    oddBandMass I (ennKernel K) undampedWeight = ENNReal.ofReal c * (volume : Measure ℝ) I

/-- Analytic subgoal, lower level allowed to vary only over (0,1]. -/
def ordinaryTailRule :=
  ∀ F : Kernel, ∀ b : ℝ, 0 < b → b ≤ 1 → LocalPositive F b →
    ∃ c : ℝ, 0 ≤ c ∧ commonDensity F b c

theorem LocalPositive.kernelCore {K : Kernel} (h : LocalPositive K 1)
    (h0 : K 0 Fin.elim0 = 1) (hs : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z)
    (h1 : ∀ᵐ x ∂volume.restrict oneWindow, slope*x ≤ kernelSingleton K x) : KernelCore K :=
  ⟨h0,h.measurable,hs,fun n => ae_mono (positive_box_restrict n) (h.nonneg n),h.level.box_of_le le_rfl,
    weightedBoxIntegrable_of_locally_finite h.measurable h.nonneg h.finite,h1⟩

theorem LocalPositive.increment_ae {K : Kernel} (h : LocalPositive K 1)
    (h0 : K 0 Fin.elim0 = 1) (hs : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z) :
    ∀ᵐ x ∂largeBase, LocalPositive (increment K x) (1-x) := by
  filter_upwards [increment_nonnegative h0 h.measurable h.nonneg h.level,
    increment_level h.level,palm_increment_locally_finite_ae h.measurable hs h.nonneg h.finite]
    with x hn hl hf
  exact ⟨fun n => (measurable_increment_joint h.measurable n).comp
    (measurable_const.prodMk measurable_id),hn,hl,hf⟩

theorem proportional_of_ordinary_tail {K : Kernel} (h : LocalPositive K 1)
    (h0 : K 0 Fin.elim0 = 1) (hs : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z)
    (hRule : ordinaryTailRule) : incrementTailProportional K := by
  filter_upwards [h.increment_ae h0 hs, ae_restrict_mem (μ := volume)
    (show MeasurableSet palmWindow from measurableSet_Ioo)] with x hx hm
  obtain ⟨c,_,hden⟩ := hRule _ _ (by linarith [hm.2] : 0 < 1-x) (by linarith [hm.1]) hx
  have heq (r : ℝ) (hr : r ≤ 4) :
      shiftedEven (increment K) r x = ENNReal.ofReal c * ENNReal.ofReal r := by
    have hsub : palmBandAt r x ⊆ Ioo (1-x) (1-x+4) := Ioo_subset_Ioo_right (by linarith)
    unfold shiftedEven
    rw [(hden _ measurableSet_Ioo hsub).1,Real.volume_Ioo]
    rw [show 1+r-x-(1-x) = r by ring]
  intro r _ hr
  rw [heq 4 le_rfl,heq r (by linarith)]
  ac_rfl

theorem singleton_forces_one {K : Kernel} {c : ℝ}
    (h0 : K 0 Fin.elim0 = 1) (hl : boxLevel K 2) (hc : 0 ≤ c)
    (hd : commonDensity K 1 c) : 1 ≤ c := by
  have h : ∀ᶠ r in 𝓝[>] (0:ℝ), 1 ≤ c * (1+r) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
    have hsub : palmBand r ⊆ Ioo 1 (1+4) := Ioo_subset_Ioo_right (by linarith [hr.2])
    have hi := palmOddSingleton_lower hr.1 hr.2 (level_one_singleton h0 hl)
    have hp := (hd _ measurableSet_Ioo hsub).2
    rw [oddBandMass_decompose,Real.volume_Ioo, show 1+r-1 = r by ring,
      ← ENNReal.ofReal_mul hc] at hp
    have hb := (hi.trans le_self_add).trans_eq hp
    have hh : r/(1+r) ≤ c*r := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hr.1.le)).mp hb
    have h₁ := (div_le_iff₀ (by linarith [hr.1] : 0 < 1+r)).mp hh
    exact le_of_mul_le_mul_left (by linarith only [h₁] : r*1 ≤ r*(c*(1+r))) hr.1
  have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ht' : Tendsto (fun r : ℝ => c*(1+r)) (𝓝[>] 0) (𝓝 c) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add ht).const_mul c
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht' h

/-- No input asserting half-vanishing, a marked budget, wall regularity,
odd cubic bounds, traces, quadratic positivity or a singleton equality.
Compared with the exact-proposition route, the first-order lower bound is
relaxed from x to 9999 x / 10000. The ordinary support theorem, critical
spectral ceiling, and damped shape remain separate analytic obligations. -/
theorem impossible_critical_spectra (hRule : ordinaryTailRule)
    {K : Kernel} (h : LocalPositive K 1) (h0 : K 0 Fin.elim0 = 1)
    (hs : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z)
    (h1 : ∀ᵐ x ∂volume.restrict oneWindow, slope*x ≤ kernelSingleton K x)
    (hceil : ∀ c, 0 ≤ c → commonDensity K 1 c → c ≤ 1)
    (hd : ∀ᶠ a : ℝ in atTop, dampedTails K a) : False := by
  have core := h.kernelCore h0 hs h1
  obtain ⟨c,hc,hden⟩ := hRule _ _ zero_lt_one le_rfl h
  have hc1 := le_antisymm (hceil c hc hden) (singleton_forces_one h0 core.level hc hden)
  subst c
  have hsub : oddWindow ⊆ Ioo (1:ℝ) (1+4) := Ioo_subset_Ioo_right (by norm_num)
  have hE : evenTailUnit K := by
    intro I hI hIs
    simpa using (hden I hI (hIs.trans hsub)).1
  have hO : oddTailUnit K := by
    intro I hI hIs
    simpa using (hden I hI (hIs.trans hsub)).2
  exact impossible_regular_spectra core hE hO hd (palm_ignores_big_pairs core h.nonneg h.level hO
    (proportional_of_ordinary_tail h h0 hs hRule)) (palm_zero_half_pair core h.nonneg h.level hO)

#print axioms LocalPositive.kernelCore
#print axioms LocalPositive.increment_ae
#print axioms proportional_of_ordinary_tail
#print axioms singleton_forces_one
#print axioms impossible_critical_spectra
end GreavesQuadratic
