import GreavesPoissonConstant
import GreavesPalmAssembly
import GreavesRadialLimits

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

def commonTailRule :=
  ∀ F : Kernel, ∀ b : ℝ, 0 < b → b ≤ 1 → LocalPositive F b →
    ∃ c : ℝ, 0 ≤ c ∧ commonTailDensity F b c

def exponentialTailRule :=
  ∀ F : Kernel, LocalPositive F 1 → ∀ᶠ a : ℝ in atTop, dampedTails F a

theorem compact_density {F : Kernel} {b c : ℝ}
    (h : commonTailDensity F b c) : commonDensity F b c := by
  intro I hI hsub
  exact h I (b+4) hI (hsub.trans Ioo_subset_Ioi_self) (fun _ hu => (hsub hu).2.le)

theorem compact_ordinary_tail (ht : commonTailRule) : ordinaryTailRule := by
  intro F b hb hb' hF
  obtain ⟨c,hc,h⟩ := ht F b hb hb' hF
  exact ⟨c,hc,compact_density h⟩

theorem compact_density_unique {F : Kernel} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h1 : commonDensity F 1 c) (h2 : commonDensity F 1 d) : c = d := by
  have hs : Ioo (1:ℝ) 2 ⊆ Ioo 1 (1+4) := Ioo_subset_Ioo_right (by norm_num)
  have he := (h1 _ measurableSet_Ioo hs).1.symm.trans (h2 _ measurableSet_Ioo hs).1
  norm_num [Real.volume_Ioo] at he
  exact (ENNReal.ofReal_eq_ofReal_iff hc hd).mp he

theorem positiveLevel.mono {F : Kernel} {a b : ℝ} (h : positiveLevel F a)
    (hab : a ≤ b) : positiveLevel F b := fun n =>
  (h n).mono fun _ hz ht => hz (hab.trans_lt ht)

/-- Computation of the actual density with an arbitrary truncation L≥b.
The scale factor L is not omitted: it is crucial when L=1/2. -/
theorem common_density_normalization {F : Kernel} {b c L : ℝ}
    (hb : 0 < b) (hbL : b ≤ L) (hm : ∀ n, Measurable (F n))
    (hl : positiveLevel F b) (hf : cutoffCost L F < ∞)
    (hc : 0 ≤ c) (hd : commonTailDensity F b c) :
    ENNReal.ofReal (2*c) = ENNReal.ofReal (poissonConstant/L) * cutoffCost L F := by
  have hL := hb.trans_le hbL
  have hs := allLaplace_scaled_tendsto_common_tail hm hc hd
    (locally_finite_of_cutoffCost hL hm (hl.mono hbL) hf b)
  have he := ENNReal.tendsto_ofReal (large_atom_limit hL)
  have ht := ENNReal.Tendsto.mul he (Or.inr hf.ne)
    (cutoffLaplace_tendsto_cost L hm hf) (Or.inr ENNReal.ofReal_ne_top)
  apply tendsto_nhds_unique hs
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s h
  have hp : 0 < s := h
  simp only [allLaplace_eq_cutoff_exp hL hp hm (hl.mono hbL), ENNReal.ofReal_mul hp.le, mul_assoc]

theorem critical_ceiling {K : Kernel} (h : LocalPositive K 1)
    (hc : cutoffCost 1 K ≤ ENNReal.ofReal (2/poissonConstant))
    (ht : commonTailRule) :
    ∀ c, 0 ≤ c → commonDensity K 1 c → c ≤ 1 := by
  intro c hcp hd
  obtain ⟨d,hdp,hd'⟩ := ht K 1 zero_lt_one le_rfl h
  have hc' := compact_density_unique hcp hdp hd (compact_density hd')
  subst d
  have he := common_density_normalization zero_lt_one le_rfl h.measurable h.level
    (hc.trans_lt ENNReal.ofReal_lt_top) hcp hd'
  have hq : ENNReal.ofReal (2*c) ≤ ENNReal.ofReal 2 := by
    rw [he,div_one]
    apply (mul_le_mul_right hc _).trans_eq
    rw [← ENNReal.ofReal_mul poissonConstant_pos.le,
      mul_div_cancel₀ _ poissonConstant_pos.ne']
  have hl := (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 2)).mp hq
  linarith

/-- Quantitative strengthening of the continuous obstruction, conditional
only on the ordinary and damped support rules. No marked or limiting
budget, normalization, compactness, or upper-density ceiling is supplied. -/
theorem upper_obstruction_of_support (ht : commonTailRule) (he : exponentialTailRule)
    {K : Kernel} (h0 : K 0 Fin.elim0 = 1) (hm : ∀ n, Measurable (K n))
    (hs : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z)
    (hn : positiveNonneg K) (hl : positiveLevel K 1)
    (h1 : ∀ᵐ x ∂volume.restrict oneWindow, slope*x ≤ kernelSingleton K x)
    (hc : cutoffCost 1 K ≤ ENNReal.ofReal (2/poissonConstant)) : False := by
  have hp : LocalPositive K 1 := ⟨hm,hn,hl,
    locally_finite_of_cutoffCost zero_lt_one hm hl (hc.trans_lt ENNReal.ofReal_lt_top)⟩
  exact impossible_critical_spectra (compact_ordinary_tail ht) hp h0 hs h1
    (critical_ceiling hp hc ht) (he K hp)

#print axioms compact_density
#print axioms compact_ordinary_tail
#print axioms compact_density_unique
#print axioms positiveLevel.mono
#print axioms common_density_normalization
#print axioms critical_ceiling
#print axioms upper_obstruction_of_support
end GreavesQuadratic
