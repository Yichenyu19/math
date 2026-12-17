import GreavesOddCubic

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace GreavesMarkedBudget
noncomputable section

lemma closed_unit_tail_le_of_ae {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 1 2)) (hg : ContinuousOn g (Icc 1 2))
    (h : ∀ᵐ t ∂oddMeasure, f t ≤ g t) :
    ∀ t ∈ Icc 1 2, f t ≤ g t := by
  have hs : Ioo (1 : ℝ) 2 ⊆ Icc 1 2 := Ioo_subset_Icc_self
  have hEq : (fun t => max (f t) (g t)) =ᵐ[oddMeasure] g := by
    filter_upwards [h] with t ht
    exact max_eq_right ht
  have hOpen := Measure.eqOn_open_of_ae_eq hEq isOpen_Ioo ((hf.sup hg).mono hs) (hg.mono hs)
  have hClosure : Icc (1:ℝ) 2 ⊆ closure (Ioo 1 2) := by rw [closure_Ioo (by norm_num)]
  have hClosed := hOpen.of_subset_closure (hf.sup hg) hg hs hClosure
  intro t ht
  exact max_eq_right_iff.mp (hClosed ht)

lemma oddRemainder_local_boundary {A B a : ℝ}
    (h : ∀ᵐ t ∂oddMeasure,
      0 ≤ oddRemainder A B a t ∧ oddRemainder A B a t ≤ 1-1/t) :
    oddRemainder A B a 1 = 0 ∧
      (∀ t ∈ Icc 1 2, 0 ≤ oddRemainder A B a t) := by
  have hc := (oddRemainder_continuous A B a).mono (show Icc (1:ℝ) 2 ⊆ Ici 1 from Icc_subset_Ici_self)
  have hLow := closed_unit_tail_le_of_ae continuousOn_const hc (h.mono (fun _ ht => ht.1))
  have hUp := closed_unit_tail_le_of_ae hc (remainder_upper_continuous.mono Icc_subset_Ici_self)
    (h.mono (fun _ ht => ht.2))
  exact ⟨le_antisymm (by simpa using hUp 1 (by norm_num)) (hLow 1 (by norm_num)), hLow⟩

lemma oddRemainder_local_right_deriv {A B a : ℝ}
    (h : ∀ᵐ t ∂oddMeasure, 0 ≤ oddRemainder A B a t ∧ oddRemainder A B a t ≤ 1-1/t) :
    0 ≤ 1-Real.exp (-a)-a*(2-A)/2 := by
  obtain ⟨hzero,hpos⟩ := oddRemainder_local_boundary h
  have hcoef : B = A-2+2*Real.exp (-a) := by
    unfold oddRemainder oddTail oddSingleton at hzero
    norm_num at hzero
    linarith
  have hd := oddRemainder_hasDerivAt A B a
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (1:ℝ)) (by simp)).mp
    hd.hasDerivWithinAt
  have hderiv : 0 ≤ a*B/2 - (a*Real.exp (-a)-(1-Real.exp (-a))) := by
    apply ge_of_tendsto ht
    have hn : ∀ᶠ t : ℝ in 𝓝[>] 1, t < 2 :=
      (eventually_lt_nhds (show (1 : ℝ) < 2 by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hn] with t ht hu
    rw [slope_def_field, hzero, sub_zero]
    change 1 < t at ht
    exact div_nonneg (hpos t ⟨ht.le,hu.le⟩) (sub_nonneg.mpr ht.le)
  rw [hcoef] at hderiv
  linarith

theorem r36_loss_envelope_from_local_ae_tails {a A B : ℝ} (ha : 0 ≤ a)
    {ea oa : ℝ → ℝ}
    (hT : ∀ᵐ t ∂oddMeasure, ea t + oa t = A ∧ ea t - oa t = B*Real.exp (-a*(t-1)))
    (hOdd : ∀ᵐ t ∂oddMeasure,
      0 ≤ oa t - oddSingleton a t ∧ oa t - oddSingleton a t ≤ 1-1/t) :
    ∀ᵐ t ∂oddMeasure, a*(1-ea t) ≤ 1+Real.exp (-a*(t-1)) := by
  have hr : ∀ᵐ t ∂oddMeasure, 0 ≤ oddRemainder A B a t ∧ oddRemainder A B a t ≤ 1-1/t := by
    filter_upwards [hT,hOdd] with t ht ho
    have hEq : oddTail A B a t = oa t := by unfold oddTail; linarith [ht.1,ht.2]
    simpa only [oddRemainder,hEq] using ho
  obtain ⟨hzero,_⟩ := oddRemainder_local_boundary hr
  have hcoef : B = A-2+2*Real.exp (-a) := by
    unfold oddRemainder oddTail oddSingleton at hzero
    norm_num at hzero
    linarith
  have hDer := oddRemainder_local_right_deriv hr
  have hcoefle : a*((2-A)/2) ≤ 1 := by linarith only [hDer,Real.exp_nonneg (-a)]
  filter_upwards [hT] with t ht
  have hEq : ea t = evenTail A B a t := by unfold evenTail; linarith [ht.1,ht.2]
  have hId : 1-evenTail A B a t =
    ((2-A)/2)*(1+Real.exp (-a*(t-1)))-Real.exp (-a)*Real.exp (-a*(t-1)) := by
    unfold evenTail
    rw [hcoef]; ring
  rw [hEq,hId,mul_sub,← mul_assoc]
  have hMain := mul_le_mul_of_nonneg_right hcoefle
    (by positivity : 0 ≤ 1+Real.exp (-a*(t-1)))
  have hTiny : 0 ≤ a*(Real.exp (-a)*Real.exp (-a*(t-1))) := by positivity
  simpa only [one_mul] using sub_le_self _ hTiny |>.trans hMain

theorem loss_envelope_on_small_band {a A B b ε : ℝ} (ha : 0 ≤ a) (hsmall : ε+b ≤ 1)
    {ea oa : ℝ → ℝ}
    (hT : ∀ᵐ t ∂oddMeasure, ea t + oa t = A ∧ ea t - oa t = B*Real.exp (-a*(t-1)))
    (hOdd : ∀ᵐ t ∂oddMeasure,
      0 ≤ oa t - oddSingleton a t ∧ oa t - oddSingleton a t ≤ 1-1/t) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (band b ε)),
      a*(1-ea t) ≤ 1+Real.exp (-a*(t-1)) := by
  have hsub : band b ε ⊆ oddWindow := Ioo_subset_Ioo_right (by linarith)
  exact ae_mono (Measure.restrict_mono hsub le_rfl) (r36_loss_envelope_from_local_ae_tails ha hT hOdd)

theorem loss_envelope_on_small_band_from_odd_spectrum {K : GreavesQuadratic.Kernel}
    {a A B b ε : ℝ} (ha : 0 ≤ a) (hsmall : ε+b ≤ 1)
    (h0 : K 0 Fin.elim0 = 1) (hLevel : GreavesQuadratic.boxLevel K 2)
    {ea oa : ℝ → ℝ} (hma : Measurable oa)
    (hn : ∀ᵐ t ∂oddMeasure, 0 ≤ oa t)
    (hO : ∀ I, MeasurableSet I → I ⊆ oddWindow →
      oddBandMass I (GreavesQuadratic.ennKernel K) undampedWeight = (volume : Measure ℝ) I)
    (hOa : ∀ I, MeasurableSet I → I ⊆ oddWindow →
      oddBandMass I (GreavesQuadratic.ennKernel K) (fun _ => dampedWeight a) =
        ∫⁻ t in I, ENNReal.ofReal (oa t) ∂(volume : Measure ℝ))
    (hT : ∀ᵐ t ∂oddMeasure, ea t + oa t = A ∧ ea t - oa t = B*Real.exp (-a*(t-1))) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (band b ε)),
      a*(1-ea t) ≤ 1+Real.exp (-a*(t-1)) :=
  loss_envelope_on_small_band ha hsmall hT (odd_density_ae_squeeze ha h0 hLevel oa hma hn hO hOa)

#print axioms loss_envelope_on_small_band_from_odd_spectrum
#print axioms closed_unit_tail_le_of_ae
#print axioms oddRemainder_local_boundary
#print axioms oddRemainder_local_right_deriv
#print axioms r36_loss_envelope_from_local_ae_tails
#print axioms loss_envelope_on_small_band

end
end GreavesMarkedBudget
