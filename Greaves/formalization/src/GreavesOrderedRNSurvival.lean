import GreavesOrderedPositiveAC
import GreavesDefectLimits

open Set Finset Real Filter MeasureTheory GreavesSecondOrder GreavesMarkedBudget GreavesQuadratic
open scoped BigOperators Topology ENNReal NNReal

namespace GreavesMertens
noncomputable section
set_option maxHeartbeats 1150000

local instance (c : ℝ) : SigmaFinite (openWindowBase c) := by unfold openWindowBase; infer_instance

def singletonCoverRadius (n : ℕ) : ℝ := (1:ℝ)/((n:ℝ)+5)

theorem singletonCoverRadius_pos (n : ℕ) : 0 < singletonCoverRadius n := by
  unfold singletonCoverRadius; positivity

theorem singletonCoverRadius_lt (n : ℕ) : singletonCoverRadius n < 1/4 := by
  have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  unfold singletonCoverRadius
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

theorem singletonOpenWindow_iUnion :
    (⋃ n : ℕ, singletonOpenWindow (singletonCoverRadius n) (1/2-singletonCoverRadius n)) =
      positiveOpenTuple 1 := by
  ext z
  simp only [Set.mem_iUnion,positiveOpenTuple,Set.mem_univ_pi]
  constructor
  · rintro ⟨n,hn⟩ i
    have hh : singletonCoverRadius n < z 0 ∧ z 0 < 1/2-singletonCoverRadius n := hn
    rw [Subsingleton.elim i 0]
    exact ⟨(singletonCoverRadius_pos n).trans hh.1,
      hh.2.trans (by linarith [singletonCoverRadius_pos n])⟩
  · intro hz
    have h := hz 0
    let x := min (z 0) (1/2-z 0)
    have hx : 0 < x := lt_min h.1 (sub_pos.mpr h.2)
    obtain ⟨n,hn⟩ := exists_nat_gt x⁻¹
    have hν : singletonCoverRadius n < x := by
      unfold singletonCoverRadius
      apply (div_lt_iff₀ (by positivity)).mpr
      have h0 := (mul_lt_mul_of_pos_left hn hx)
      rw [mul_inv_cancel₀ hx.ne'] at h0
      nlinarith only [h0,hx]
    exact ⟨n,lt_of_lt_of_le hν (min_le_left _ _),by linarith [lt_of_lt_of_le hν (min_le_right _ _)]⟩

theorem ordered_positive_one_ac_of_local {L : FiniteMeasure (Fin 1 → ℝ)}
    (hNull : (L : Measure (Fin 1 → ℝ)) (positiveOpenTuple 1)ᶜ = 0)
    (h : ∀ a b : ℝ, 0 < a → a < b → b < 1/2 →
      (L : Measure (Fin 1 → ℝ)).restrict (singletonOpenWindow a b) ≪ orderedSmallReference 1) :
    (L : Measure (Fin 1 → ℝ)) ≪ orderedSmallReference 1 := by
  apply Measure.AbsolutelyContinuous.mk
  intro A hA hAz
  have he : (L : Measure (Fin 1 → ℝ)).restrict (positiveOpenTuple 1) = L :=
    Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hNull)
  rw [← he,Measure.restrict_apply hA,← singletonOpenWindow_iUnion,Set.inter_iUnion]
  apply measure_iUnion_null
  intro n
  have hh := h (singletonCoverRadius n) (1/2-singletonCoverRadius n) (singletonCoverRadius_pos n)
    (by linarith [singletonCoverRadius_lt n]) (by linarith [singletonCoverRadius_pos n]) hAz
  rwa [Measure.restrict_apply hA] at hh

theorem ordered_zero_ac (M : FiniteMeasure (Fin 0 → ℝ)) :
    (M : Measure (Fin 0 → ℝ)) ≪ orderedSmallReference 0 := by
  have hz : orderedSmallReference 0 Set.univ = 1 := by
    unfold orderedSmallReference
    simp
  apply Measure.AbsolutelyContinuous.mk
  intro A _ hA
  by_cases h : Fin.elim0 ∈ A
  · have he : A = Set.univ := Set.eq_univ_of_forall fun z =>
      (Subsingleton.elim Fin.elim0 z) ▸ h
    rw [he,hz] at hA
    exact (one_ne_zero hA).elim
  · have he : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz =>
      h ((Subsingleton.elim z Fin.elim0) ▸ hz)
    simp [he]

theorem orderedSmallReference_withDensity (n : ℕ) :
    orderedSmallReference n = (correctionTuple n).withDensity
      (tupleDensity n correctionAtomWeight) := by
  have h : smallPrimeReference = correctionWeightedAtom := by
    unfold smallPrimeReference correctionWeightedAtom correctionAtomWeight
    simp [correctionBase,openWindowBase,one_div]
  unfold orderedSmallReference
  rw [h]
  change GreavesSupport.tupleMeasure (correctionBase.withDensity correctionAtomWeight) n = _
  haveI : SigmaFinite (correctionBase.withDensity correctionAtomWeight) :=
    show SigmaFinite correctionWeightedAtom from inferInstance
  exact tupleMeasure_withDensity_const correctionBase correctionAtomWeight measurable_correctionAtomWeight n

theorem rn_small_mass_integral {n : ℕ} (M : FiniteMeasure (Fin n → ℝ))
    (hAc : (M : Measure (Fin n → ℝ)) ≪ orderedSmallReference n) :
    (∫⁻ z, ENNReal.ofReal (((M : Measure (Fin n → ℝ)).rnDeriv (orderedSmallReference n) z).toReal) *
      ∏ i, ENNReal.ofReal (z i)⁻¹ ∂correctionTuple n) = (M : Measure (Fin n → ℝ)) Set.univ := by
  let ρ := orderedSmallReference n
  let f := (M : Measure (Fin n → ℝ)).rnDeriv ρ
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hf' : Measurable (fun z => ENNReal.ofReal (f z).toReal) := hf.ennreal_toReal.ennreal_ofReal
  have he : (M : Measure (Fin n → ℝ)) = ρ.withDensity f := by
    have hh := Measure.singularPart_add_rnDeriv (M : Measure (Fin n → ℝ)) ρ
    rw [Measure.singularPart_eq_zero_of_ac hAc,zero_add] at hh
    exact hh.symm
  have hl : (∫⁻ z, ENNReal.ofReal (f z).toReal ∂ρ) = ∫⁻ z, f z ∂ρ := by
    apply lintegral_congr_ae
    filter_upwards [Measure.rnDeriv_ne_top (M : Measure (Fin n → ℝ)) ρ] with z hz
    exact ENNReal.ofReal_toReal hz
  have hw : Measurable (tupleDensity n correctionAtomWeight) :=
    measurable_tupleDensity measurable_correctionAtomWeight n
  conv_rhs => rw [he]
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,← hl]
  unfold ρ
  conv_rhs => rw [orderedSmallReference_withDensity,lintegral_withDensity_eq_lintegral_mul _ hw hf']
  apply lintegral_congr
  intro z
  change ENNReal.ofReal (f z).toReal * (∏ i, ENNReal.ofReal (z i)⁻¹) =
    (∏ i, ENNReal.ofReal (z i)⁻¹) * ENNReal.ofReal (f z).toReal
  exact mul_comm _ _

variable {s : ActualR36DefectSequence}

theorem OrderedDefectLimits.positive_one_ac (L : OrderedDefectLimits s) :
    (L.U 1 true : Measure (Fin 1 → ℝ)) ≪ orderedSmallReference 1 := by
  let D (j : ℕ) : ℝ := s.D j
  let θ := s.probabilities
  let E := s.exceptions
  let F : Filter ℕ := L.V
  haveI : F.NeBot := inferInstanceAs ((L.V : Filter ℕ).NeBot)
  have hD : Tendsto D F atTop := s.D_tendsto.mono_left L.refines
  have hz : Tendsto defectVanishing F (𝓝 0) := tendsto_defectVanishing.mono_left L.refines
  have hB : Tendsto defectCutoff F atTop := tendsto_defectCutoff.mono_left L.refines
  have hg : ∀ᶠ j in F, PrimeSignData (D j) (defectVanishing j) (defectCutoff j)
      (defectVanishing j) (s.deleted j) (E j) (θ j) (s.coefficients j) :=
    Eventually.of_forall (fun j => (s.normalized j).1)
  obtain ⟨_,hLeft,hRight,hDom⟩ := greaves_sign_and_singleton_retention D defectVanishing defectCutoff
    defectVanishing defectVanishing s.deleted E θ s.coefficients hD hz hB hz
    (Eventually.of_forall (fun j => (defectVanishing_bounds j).1)) hz hg
    (Eventually.of_forall (fun j => (s.normalized j).2.1))
    (Eventually.of_forall (fun j => (s.normalized j).2.2))
  apply ordered_positive_one_ac_of_local
  · exact actual_small_one_null_of_endpoint_bounds D defectVanishing defectCutoff defectVanishing
      s.deleted E θ s.coefficients hg hLeft hRight (L.small_tendsto 1 true)
  · intro a b ha hab hb
    exact actual_small_one_window_limit_ac D defectVanishing defectCutoff defectVanishing
      s.deleted E θ s.coefficients hD hz hg ha hab hb (hDom a ha (hab.le.trans hb.le))
      (L.small_tendsto 1 true)

theorem OrderedDefectLimits.low_order_positive_mass (L : OrderedDefectLimits s) :
    (1/2 : ℝ≥0∞) ≤ (L.U 0 true : Measure (Fin 0 → ℝ)) Set.univ +
      (L.U 1 true : Measure (Fin 1 → ℝ)) Set.univ := by
  let A (j : ℕ) (k : ℕ) := actualSmallOrdered (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j) (s.coefficients j) k true
  have hT (k : ℕ) : Tendsto (fun j => ((A j k).mass : ℝ)) L.V (𝓝 ((L.U k true).mass : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp ((L.small_tendsto k true).mass)
  have hTv := (hT 0).add (hT 1)
  have hReal : (1/2:ℝ) ≤ ((L.U 0 true).mass : ℝ) + ((L.U 1 true).mass : ℝ) := by
    by_contra! hn
    let ε := ((1/2:ℝ)-(((L.U 0 true).mass : ℝ) + ((L.U 1 true).mass : ℝ)))/2
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hEvt := (s.singleton_nontrivial ε hε).filter_mono L.refines
    have he (j : ℕ) := actual_small_low_order_masses (s.deleted j) (s.exceptions j) (s.probabilities j)
      (s.coefficients j) (s.normalized j).1
    have hConst : Tendsto (fun _ : ℕ => (1/2:ℝ)-ε) (L.V : Filter ℕ) (𝓝 ((1/2:ℝ)-ε)) :=
      tendsto_const_nhds
    have h := le_of_tendsto_of_tendsto hConst hTv (hEvt.mono fun j hj => hj.trans_eq (he j).symm)
    dsimp [ε] at h
    linarith
  apply ENNReal.ofReal_le_ofReal at hReal
  rwa [ENNReal.ofReal_add (NNReal.coe_nonneg _) (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_coe_nnreal,
    FiniteMeasure.ennreal_mass,FiniteMeasure.ennreal_mass,
    show ENNReal.ofReal (1/2:ℝ) = (1/2:ℝ≥0∞) by
      rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2)]
      norm_num [one_div]] at hReal

theorem OrderedDefectLimits.low_order_positive_rn (L : OrderedDefectLimits s) :
    (1/2 : ℝ≥0∞) ≤ ENNReal.ofReal (L.u true 0 Fin.elim0) +
      ∫⁻ x, ENNReal.ofReal (kernelSingleton (L.u true) x) * ENNReal.ofReal x⁻¹
        ∂openWindowBase (1/2) := by
  have h₀ := rn_small_mass_integral (L.U 0 true) (ordered_zero_ac (L.U 0 true))
  have h₁ := rn_small_mass_integral (L.U 1 true) L.positive_one_ac
  have h0 : (L.U 0 true : Measure (Fin 0 → ℝ)) Set.univ = ENNReal.ofReal (L.u true 0 Fin.elim0) := by
    rw [← h₀]
    have h : (fun z : Fin 0 → ℝ => ENNReal.ofReal (L.u true 0 z) * ∏ i, ENNReal.ofReal (z i)⁻¹) =
        fun _ => ENNReal.ofReal (L.u true 0 Fin.elim0) := by
      funext z
      rw [Subsingleton.elim z Fin.elim0]
      simp
    change (∫⁻ z, (fun z : Fin 0 → ℝ => ENNReal.ofReal (L.u true 0 z) *
        ∏ i, ENNReal.ofReal (z i)⁻¹) z ∂correctionTuple 0) = _
    rw [h,lintegral_const]
    change ENNReal.ofReal (L.u true 0 Fin.elim0) * Measure.pi (fun _ : Fin 0 => correctionBase) Set.univ = _
    simp
  have h1 : (L.U 1 true : Measure (Fin 1 → ℝ)) Set.univ =
      ∫⁻ x, ENNReal.ofReal (kernelSingleton (L.u true) x) * ENNReal.ofReal x⁻¹
        ∂openWindowBase (1/2) := by
    rw [← h₁]
    have hM : Measurable (fun z : Fin 1 → ℝ => ENNReal.ofReal (L.u true 1 z) *
        ∏ i, ENNReal.ofReal (z i)⁻¹) :=
      (L.u_measurable true 1).ennreal_ofReal.mul (measurable_tupleDensity measurable_correctionAtomWeight 1)
    exact ((singletonEmbed_preserving correctionBase).lintegral_comp hM).symm.trans (by
      simp only [singletonEmbed,kernelSingleton,Fin.prod_univ_one]
      rfl)
  exact h0 ▸ h1 ▸ L.low_order_positive_mass

theorem OrderedDefectLimits.positive_smallPacketMass (L : OrderedDefectLimits s) :
    (1/2 : ℝ≥0∞) ≤ smallPacketMass (L.u true) := by
  let A (n : ℕ) := (n.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ z, ENNReal.ofReal (L.u true n z) * ∏ i, ENNReal.ofReal (z i)⁻¹ ∂correctionTuple n
  refine L.low_order_positive_rn.trans ?_
  have hsum := ENNReal.sum_le_tsum (f := A) ({0,1} : Finset ℕ)
  rw [Finset.sum_pair (by decide : (0:ℕ) ≠ 1)] at hsum
  have ha : A 0 = ENNReal.ofReal (L.u true 0 Fin.elim0) := by
    unfold A
    have h (z : Fin 0 → ℝ) : z = Fin.elim0 := Subsingleton.elim _ _
    simp only [Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,Finset.univ_eq_empty,Finset.prod_empty,mul_one,h]
    rw [lintegral_const]
    change ENNReal.ofReal (L.u true 0 Fin.elim0) * Measure.pi (fun _ : Fin 0 => correctionBase) Set.univ = _
    simp
  have hb : A 1 = ∫⁻ x, ENNReal.ofReal (kernelSingleton (L.u true) x) * ENNReal.ofReal x⁻¹
      ∂openWindowBase (1/2) := by
    unfold A
    simp only [Nat.factorial_one,Nat.cast_one,inv_one,one_mul]
    have hM : Measurable (fun z : Fin 1 → ℝ => ENNReal.ofReal (L.u true 1 z) *
        ∏ i, ENNReal.ofReal (z i)⁻¹) :=
      (L.u_measurable true 1).ennreal_ofReal.mul (measurable_tupleDensity measurable_correctionAtomWeight 1)
    exact ((singletonEmbed_preserving correctionBase).lintegral_comp hM).symm.trans (by
      simp only [singletonEmbed,kernelSingleton,Fin.prod_univ_one]
      rfl)
  rwa [ha,hb] at hsum

#print axioms singletonOpenWindow_iUnion
#print axioms ordered_positive_one_ac_of_local
#print axioms ordered_zero_ac
#print axioms orderedSmallReference_withDensity
#print axioms rn_small_mass_integral
#print axioms OrderedDefectLimits.positive_one_ac
#print axioms OrderedDefectLimits.low_order_positive_mass
#print axioms OrderedDefectLimits.low_order_positive_rn
#print axioms OrderedDefectLimits.positive_smallPacketMass

end
end GreavesMertens
