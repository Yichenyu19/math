import GreavesRenewalProfiles

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators
noncomputable section
namespace GreavesSupport

instance (ν : Measure ℝ) [SigmaFinite ν] (n : ℕ) : SFinite (seedDegree ν n) := by
  unfold seedDegree
  infer_instance

instance (ν : Measure ℝ) [SigmaFinite ν] (r : ℕ) : SFinite (seedParity ν r) := by
  unfold seedParity
  haveI (n : ℕ) : SFinite (if n % 2 = r then seedDegree ν n else 0) := by split_ifs <;> infer_instance
  infer_instance

instance (ν : Measure ℝ) [SigmaFinite ν] : SFinite (seedFull ν) := by
  unfold seedFull
  infer_instance

theorem locallyFiniteBelow_of_laplace (μ : Measure ℝ) (R : ℝ) (hμ : laplace μ 1 ≠ ∞) :
    locallyFiniteBelow μ R := by
  have hle : ENNReal.ofReal (Real.exp (-R)) * μ (Iic R) ≤ laplace μ 1 := by
    calc
      _ = ∫⁻ _ in Iic R, ENNReal.ofReal (Real.exp (-R)) ∂μ := by simp
      _ ≤ ∫⁻ t in Iic R, ENNReal.ofReal (Real.exp (-1*t)) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_Iic (a := R))] with t ht
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by simp; exact ht))
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  unfold locallyFiniteBelow
  intro hf
  rw [hf, ENNReal.mul_top (by simp [Real.exp_pos])] at hle
  exact hμ (top_le_iff.mp hle)

theorem seedParity_damped_locallyFinite (a R : ℝ) (ha : 0 ≤ a) (r : ℕ) :
    locallyFiniteBelow (seedParity (dampedAxis a) r) R := by
  apply locallyFiniteBelow_of_laplace
  rw [laplace_seedParity_ofReal _ 1 _ (Real.log_nonneg (by norm_num; linarith))
    (laplace_dampedAxis a 1 ha (by norm_num))]
  exact ENNReal.ofReal_ne_top

theorem positive_conv_locallyFiniteBelow (μ ν : Measure ℝ) [SFinite ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ x ∂ν, 0 ≤ x)
    (R : ℝ) (hμf : locallyFiniteBelow μ R) (hνf : locallyFiniteBelow ν R) :
    locallyFiniteBelow (μ ∗ ν) R := by
  unfold locallyFiniteBelow Measure.conv
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hμ' : ∀ᵐ z : ℝ × ℝ ∂μ.prod ν, 0 ≤ z.1 :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hμ
  have hν' : ∀ᵐ z : ℝ × ℝ ∂μ.prod ν, 0 ≤ z.2 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hν
  have hmono : (fun p : ℝ × ℝ => p.1+p.2) ⁻¹' Iic R ≤ᵐ[μ.prod ν] (Iic R ×ˢ Iic R) := by
    filter_upwards [hμ',hν'] with z h₁ h₂ hz
    have hp : z.1+z.2 ≤ R := hz
    exact ⟨(le_add_of_nonneg_right h₂).trans hp, (le_add_of_nonneg_left h₁).trans hp⟩
  have hh := measure_mono_ae hmono
  rw [Measure.prod_prod] at hh
  exact (hh.trans_lt (ENNReal.mul_lt_top hμf.lt_top hνf.lt_top)).ne

/-- The tested positive-seed / negative-seed support equalities imply the
specific renewal equations without subtraction of any infinite measure. -/
theorem plus_renewal_from_seed_support (M : Measure ℝ) [SFinite M]
    (a b R : ℝ) (ha : 0 ≤ a) (hMpos : ∀ᵐ t ∂M, 0 ≤ t)
    (hMfin : locallyFiniteBelow M R)
    (hSupp : (M ∗ seedParity (dampedAxis a) 0).restrict (Ioc b R) =
      (M ∗ seedParity (dampedAxis a) 1).restrict (Ioc b R)) :
    (M ∗ expSeedTail a a).restrict (Ioc b R) = M.restrict (Ioc b R) := by
  let P := seedParity (dampedAxis a) 0
  let Q := seedParity (dampedAxis a) 1
  let D := expSeedTail a a
  have hEq : M∗P + M∗D = M∗Q + M := by
    calc
      _ = M∗(P+D) := (Measure.conv_add M P D).symm
      _ = M∗(Q+Measure.dirac 0) :=
        congrArg (fun ν : Measure ℝ => M∗ν) (actual_damped_seed_negative a ha)
      _ = _ := by rw [Measure.conv_add, Measure.conv_dirac_zero]
  have hfin := positive_conv_locallyFiniteBelow M P hMpos
    (seedParity_nonnegative _ (dampedAxis_nonnegative a) _) R hMfin (seedParity_damped_locallyFinite a R ha 0)
  ext I hI
  rw [Measure.restrict_apply hI, Measure.restrict_apply hI]
  have ht : MeasurableSet (I ∩ Ioc b R) := hI.inter measurableSet_Ioc
  have hn : (M ∗ P) (I ∩ Ioc b R) ≠ ∞ :=
    localBelow_on hfin (fun _ hz => hz.2.2)
  have h := congrArg (fun m : Measure ℝ => m (I ∩ Ioc b R)) hEq
  rw [Measure.add_apply, Measure.add_apply,
    ← restrict_eq_apply_of_subset hSupp ht inter_subset_right] at h
  exact (ENNReal.add_right_inj hn).mp h

theorem minus_renewal_from_seed_support (E O : Measure ℝ) [SFinite E] [SFinite O]
    (a b R : ℝ) (ha : 0 ≤ a)
    (hSupp : (E ∗ seedFull (dampedAxis a)).restrict (Ioc b R) =
      (O ∗ seedFull (dampedAxis a)).restrict (Ioc b R)) :
    (E + E ∗ expSeedTail a 0).restrict (Ioc b R) = (O + O ∗ expSeedTail a 0).restrict (Ioc b R) := by
  simpa only [actual_damped_seed_positive a ha, Measure.conv_add, Measure.conv_dirac_zero] using hSupp

theorem nonnegative_spectra_from_damped_seed_support
    (E O : Measure ℝ) [SFinite E] [SFinite O] (a b R : ℝ) (ha : 0 ≤ a)
    (hEpos : ∀ᵐ t ∂E, 0 ≤ t) (hOpos : ∀ᵐ t ∂O, 0 ≤ t)
    (hEfin : locallyFiniteBelow E R) (hOfin : locallyFiniteBelow O R)
    (hPlus : ((E+O) ∗ seedParity (dampedAxis a) 0).restrict (Ioc b R) =
      ((E+O) ∗ seedParity (dampedAxis a) 1).restrict (Ioc b R))
    (hMinus : (E ∗ seedFull (dampedAxis a)).restrict (Ioc b R) =
      (O ∗ seedFull (dampedAxis a)).restrict (Ioc b R)) :
    let A := plusTailCoeff (E+O) a b
    let B := minusTailCoeff E O a b
    (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc b R),
      0 ≤ sumDiffProfile a A B t ∧ 0 ≤ sumDiffProfile a A (-B) t) ∧
    (∀ I, MeasurableSet I → I ⊆ Ioc b R → E I = ∫⁻ t in I, ENNReal.ofReal (sumDiffProfile a A B t)) ∧
    (∀ I, MeasurableSet I → I ⊆ Ioc b R → O I = ∫⁻ t in I, ENNReal.ofReal (sumDiffProfile a A (-B) t)) :=
  nonnegative_spectra_from_renewals E O a b R ha hEpos hOpos hEfin hOfin
    (plus_renewal_from_seed_support _ a b R ha (ae_add_measure_iff.mpr ⟨hEpos,hOpos⟩)
      (localBelow_add hEfin hOfin) hPlus)
    (minus_renewal_from_seed_support E O a b R ha hMinus)

#print axioms plus_renewal_from_seed_support
#print axioms minus_renewal_from_seed_support
#print axioms nonnegative_spectra_from_damped_seed_support

end GreavesSupport
