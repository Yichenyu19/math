import GreavesTailDifference

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators
noncomputable section
namespace GreavesSupport

lemma localBelow_add {μ ν : Measure ℝ} {R : ℝ}
    (hm : locallyFiniteBelow μ R) (hn : locallyFiniteBelow ν R) :
    locallyFiniteBelow (μ+ν) R := by
  unfold locallyFiniteBelow at *
  rw [Measure.add_apply]
  exact ENNReal.add_ne_top.mpr ⟨hm,hn⟩

lemma localBelow_on {μ : Measure ℝ} {R : ℝ}
    (hm : locallyFiniteBelow μ R) {I : Set ℝ} (hI : I ⊆ Iic R) : μ I ≠ ∞ :=
  ((measure_mono hI).trans_lt hm.lt_top).ne

theorem conv_expSeedTail_resolvent_left (μ : Measure ℝ) [SFinite μ] (a : ℝ) (ha : 0 ≤ a) :
    μ ∗ expSeedTail a 0 =
      μ ∗ expSeedTail a a + (μ ∗ expSeedTail a a) ∗ expSeedTail a 0 := by
  rw [Measure.conv_assoc, ← Measure.conv_add, expSeedTail_inverse a ha]

theorem conv_expSeedTail_resolvent_right (μ : Measure ℝ) [SFinite μ] (a : ℝ) (ha : 0 ≤ a) :
    (μ + μ ∗ expSeedTail a 0) ∗ expSeedTail a a = μ ∗ expSeedTail a 0 := by
  have : SFinite (μ ∗ expSeedTail a 0) := Measure.sfinite_conv_of_sfinite μ _
  rw [Measure.add_conv, Measure.conv_assoc, Measure.conv_comm (expSeedTail a 0) (expSeedTail a a),
    ← Measure.conv_add, expSeedTail_inverse a ha]

lemma restrict_eq_apply_of_subset {μ ν : Measure ℝ} {S I : Set ℝ}
    (h : μ.restrict S = ν.restrict S) (hI : MeasurableSet I) (hs : I ⊆ S) : μ I = ν I := by
  have h' := congrArg (fun m : Measure ℝ => m I) h
  simpa only [Measure.restrict_apply hI, inter_eq_self_of_subset_left hs] using h'

def plusTailCoeff (M : Measure ℝ) (a b : ℝ) : ℝ :=
  a * ((expMomentBelow M b 0).toReal -
    (expMomentBelow (M ∗ expSeedTail a a) b 0).toReal)

def minusTailCoeff (E O : Measure ℝ) (a b : ℝ) : ℝ :=
  a * ((expMomentBelow (O + O ∗ expSeedTail a 0) b a).toReal -
    (expMomentBelow (E + E ∗ expSeedTail a 0) b a).toReal)

lemma expProfileMass_zero (a : ℝ) (ha : 0 ≤ a) (I : Set ℝ) :
    (expProfileMass a 0 I).toReal = a * (volume : Measure ℝ).real I := by
  simp [expProfileMass, lintegral_const, Measure.restrict_apply_univ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, measureReal_def]

lemma expProfileMass_real (a c : ℝ) (ha : 0 ≤ a) {b R : ℝ} (I : Set ℝ) (hs : I ⊆ Ioc b R) :
    (expProfileMass a c I).toReal = a * ∫ t in I, Real.exp (-c*t) := by
  have hi : IntegrableOn (fun t : ℝ => Real.exp (-c*t)) I :=
    ((show Continuous (fun t : ℝ => Real.exp (-c*t)) by fun_prop).integrableOn_Icc).mono_set
      (fun x hx => ⟨(hs hx).1.le,(hs hx).2⟩)
  have hnn : ∀ᵐ t ∂(volume : Measure ℝ).restrict I, 0 ≤ Real.exp (-c*t) :=
    Eventually.of_forall fun _ => Real.exp_nonneg _
  unfold expProfileMass
  simp_rw [ENNReal.ofReal_mul ha]
  rw [lintegral_const_mul _ (by fun_prop), ENNReal.toReal_mul, ENNReal.toReal_ofReal ha,
    ← integral_eq_lintegral_of_nonneg_ae hnn hi.aestronglyMeasurable]

/-- The renewal equation on the high window gives a constant density for
the entire nonnegative radial measure. The coefficient depends only on
the fixed lower cutoff, not on the right endpoint of the window. -/
theorem plus_tail_from_renewal (M : Measure ℝ) [SFinite M] (a b R : ℝ) (ha : 0 ≤ a)
    (hpos : ∀ᵐ t ∂M, 0 ≤ t) (hfin : locallyFiniteBelow M R)
    (hRenew : (M ∗ expSeedTail a a).restrict (Ioc b R) = M.restrict (Ioc b R))
    (I : Set ℝ) (hI : MeasurableSet I) (hs : I ⊆ Ioc b R) :
    M.real I = plusTailCoeff M a b * (volume : Measure ℝ).real I := by
  let V := M ∗ expSeedTail a a
  have : SFinite V := Measure.sfinite_conv_of_sfinite M _
  have hVpos : ∀ᵐ t ∂V, 0 ≤ t := positive_conv_of_positive _ _ hpos (expSeedTail_nonnegative _ _)
  have hV : locallyFiniteBelow V R := conv_expSeedTail_locallyFiniteBelow M hpos a a R ha hfin
  have hVC : locallyFiniteBelow (V ∗ expSeedTail a 0) R :=
    conv_expSeedTail_locallyFiniteBelow V hVpos a 0 R (le_refl 0) hV
  have hDiff := conv_expSeedTail_difference M V a 0 b R ha (le_refl 0)
    hfin hV hRenew.symm I hI hs
  have hAlg := congrArg (fun m : Measure ℝ => m I) (conv_expSeedTail_resolvent_left M a ha)
  change (M ∗ expSeedTail a 0) I = (V + V ∗ expSeedTail a 0) I at hAlg
  rw [Measure.add_apply] at hAlg
  have hTo := congrArg ENNReal.toReal hAlg
  rw [ENNReal.toReal_add (localBelow_on hV (fun _ ht => (hs ht).2))
    (localBelow_on hVC (fun _ ht => (hs ht).2))] at hTo
  have hRI := congrArg ENNReal.toReal (restrict_eq_apply_of_subset hRenew hI hs)
  change (V I).toReal = (M I).toReal at hRI
  change (M I).toReal = _
  calc
    _ = ((M ∗ expSeedTail a 0) I).toReal - ((V ∗ expSeedTail a 0) I).toReal := by linarith
    _ = _ := by
      rw [hDiff, expProfileMass_zero a ha]
      unfold plusTailCoeff
      ring

/-- The second renewal equation gives an exponential for the signed
difference of two positive measures, evaluated only on finite windows. -/
theorem minus_tail_from_renewal (E O : Measure ℝ) [SFinite E] [SFinite O] (a b R : ℝ) (ha : 0 ≤ a)
    (hEpos : ∀ᵐ t ∂E, 0 ≤ t) (hOpos : ∀ᵐ t ∂O, 0 ≤ t)
    (hEfin : locallyFiniteBelow E R) (hOfin : locallyFiniteBelow O R)
    (hRenew : (E + E ∗ expSeedTail a 0).restrict (Ioc b R) =
      (O + O ∗ expSeedTail a 0).restrict (Ioc b R))
    (I : Set ℝ) (hI : MeasurableSet I) (hs : I ⊆ Ioc b R) :
    E.real I - O.real I = minusTailCoeff E O a b * ∫ t in I, Real.exp (-a*t) := by
  let P := E + E ∗ expSeedTail a 0
  let Q := O + O ∗ expSeedTail a 0
  have heSf : SFinite (E ∗ expSeedTail a 0) := Measure.sfinite_conv_of_sfinite E _
  have hoSf : SFinite (O ∗ expSeedTail a 0) := Measure.sfinite_conv_of_sfinite O _
  have hP : SFinite P := by unfold P; infer_instance
  have hQ : SFinite Q := by unfold Q; infer_instance
  have hEC := conv_expSeedTail_locallyFiniteBelow E hEpos a 0 R (le_refl 0) hEfin
  have hOC := conv_expSeedTail_locallyFiniteBelow O hOpos a 0 R (le_refl 0) hOfin
  have hPf : locallyFiniteBelow P R := localBelow_add hEfin hEC
  have hQf : locallyFiniteBelow Q R := localBelow_add hOfin hOC
  have hDiff := conv_expSeedTail_difference Q P a a b R ha ha hQf hPf hRenew.symm I hI hs
  have hQA : Q ∗ expSeedTail a a = O ∗ expSeedTail a 0 := conv_expSeedTail_resolvent_right O a ha
  have hPA : P ∗ expSeedTail a a = E ∗ expSeedTail a 0 := conv_expSeedTail_resolvent_right E a ha
  rw [hQA,hPA,expProfileMass_real a a ha I hs] at hDiff
  have hEq := congrArg ENNReal.toReal (restrict_eq_apply_of_subset hRenew hI hs)
  rw [Measure.add_apply, Measure.add_apply,
    ENNReal.toReal_add (localBelow_on hEfin (fun _ ht => (hs ht).2))
      (localBelow_on hEC (fun _ ht => (hs ht).2)),
    ENNReal.toReal_add (localBelow_on hOfin (fun _ ht => (hs ht).2))
      (localBelow_on hOC (fun _ ht => (hs ht).2))] at hEq
  change (E I).toReal - (O I).toReal = _
  rw [show (E I).toReal - (O I).toReal =
    ((O ∗ expSeedTail a 0) I).toReal - ((E ∗ expSeedTail a 0) I).toReal by linarith,
    hDiff]
  unfold minusTailCoeff
  ring

#print axioms plus_tail_from_renewal
#print axioms minus_tail_from_renewal

end GreavesSupport
