import GreavesOrderedPositiveMass
import GreavesPrimeAtomWindow
import GreavesLocalSignedOrder

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Topology ENNReal NNReal

namespace GreavesMertens
noncomputable section
set_option maxHeartbeats 1000000

theorem localized_weak_domination_ac {ι X : Type*} [MeasurableSpace X]
    [PseudoMetricSpace X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X]
    {F : Filter ι} [F.NeBot] {μs νs : ι → FiniteMeasure X} {μ ν : FiniteMeasure X}
    {ρ : Measure X} {G : Set X} (hG : IsOpen G)
    (hμ : Tendsto μs F (𝓝 μ)) (hν : Tendsto νs F (𝓝 ν))
    (ho : ∀ᶠ j in F, (μs j : Measure X).restrict G ≤ (νs j : Measure X).restrict G)
    (hac : (ν : Measure X) ≪ ρ) :
    (μ : Measure X).restrict G ≪ ρ := by
  obtain ⟨χ,hpos,hzero⟩ := open_has_window_cutoff hG
  have hl : (windowLocalize χ μ : Measure X) ≪ ρ :=
    weakly_dominated_positive_measure_ac (windowLocalize_tendsto χ hμ)
      (windowLocalize_tendsto χ hν)
      ((withDensity_absolutelyContinuous _ _).trans hac)
      (ho.mono fun _ h => windowLocalize_order_of_restrict_order χ hG.measurableSet hzero h)
  let w (x : X) : ℝ≥0∞ := (χ.weight x : ℝ≥0∞)
  have hm : Measurable w := ENNReal.continuous_coe.measurable.comp χ.weight.continuous.measurable
  have hw : ∀ᵐ x ∂(μ : Measure X).restrict G, w x ≠ 0 := by
    filter_upwards [ae_restrict_mem (μ := (μ : Measure X)) hG.measurableSet] with x hx
    exact ENNReal.coe_ne_zero.mpr (hpos x hx).ne'
  have he : w = G.indicator w := by
    funext x
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx]
      change (χ.weight x : ℝ≥0∞) = 0
      rw [hzero x hx,ENNReal.coe_zero]
  have hh := withDensity_absolutelyContinuous' hm.aemeasurable hw
  refine hh.trans ?_
  change (windowLocalize χ μ : Measure X) ≪ ρ at hl
  change ((μ : Measure X).restrict G).withDensity w ≪ ρ
  rw [← withDensity_indicator hG.measurableSet,← he]
  exact hl

theorem finiteMeasure_const_scale_tendsto {ι X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [BorelSpace X] {F : Filter ι}
    {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (hμ : Tendsto μs F (𝓝 μ)) (r : ℝ≥0) :
    Tendsto (fun j => r • μs j) F (𝓝 (r • μ)) := by
  rw [FiniteMeasure.tendsto_iff_forall_lintegral_tendsto] at hμ ⊢
  intro g
  simp only [FiniteMeasure.toMeasure_smul,lintegral_smul_measure,ENNReal.smul_def]
  exact ENNReal.Tendsto.const_mul (hμ g) (Or.inr ENNReal.coe_ne_top)

def singletonEmbed (x : ℝ) : Fin 1 → ℝ := fun _ => x

theorem singletonEmbed_continuous : Continuous singletonEmbed := by
  unfold singletonEmbed
  exact continuous_pi (fun _ => continuous_id)

theorem singletonEmbed_preserving (ρ : Measure ℝ) [SigmaFinite ρ] :
    MeasurePreserving singletonEmbed ρ (Measure.pi (fun _ : Fin 1 => ρ)) := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have h : MeasurePreserving e.symm ρ (Measure.pi (fun _ : Fin 1 => ρ)) :=
    (measurePreserving_piUnique (fun _ : Fin 1 => ρ)).symm
  have he : (e.symm : ℝ → (Fin 1 → ℝ)) = singletonEmbed := by
    funext x i
    fin_cases i
    rfl
  exact he ▸ h

def singletonOpenWindow (a b : ℝ) : Set (Fin 1 → ℝ) :=
  (fun z => z 0) ⁻¹' Ioo a b

theorem singletonOpenWindow_open (a b : ℝ) : IsOpen (singletonOpenWindow a b) :=
  isOpen_Ioo.preimage (continuous_apply 0)

theorem actual_small_one_window_domination {D h₀ B δ a b : ℝ} (hD : 1 < D)
    (ha : 0 < a) (hb : b < 1/2) (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ)
    (h : PrimeSignData D h₀ B δ S E θ c)
    (hDom : ∀ p ∈ smallPrimes D S E, a ≤ primePosition D p →
      max (coefficientKernel c {p}) 0 ≤ 56/a) :
    (actualSmallOrdered D S E θ c 1 true : Measure (Fin 1 → ℝ)).restrict (singletonOpenWindow a b) ≤
      (((56/a).toNNReal • (actualPrimeAtomWindow D a b S E θ true).map singletonEmbed :
        FiniteMeasure (Fin 1 → ℝ)) : Measure (Fin 1 → ℝ)).restrict (singletonOpenWindow a b) := by
  classical
  let G := singletonOpenWindow a b
  let I := signBox D a b S E
  let U := smallPrimes D S E
  let x := primePosition D
  let r := (56/a : ℝ).toNNReal
  have hG : MeasurableSet G := (singletonOpenWindow_open a b).measurableSet
  have hEmbed := singletonEmbed_continuous.measurable
  have hb₁ : b ≤ 1 := hb.le.trans (by norm_num)
  have hI : I = primeBand (D ^ a) (D ^ b) \ (S ∪ E) := rfl
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA,
    actualSmall_one_apply D S E θ c (hA.inter hG),FiniteMeasure.toMeasure_smul,
    Measure.smul_apply,FiniteMeasure.map_apply' _ hEmbed.aemeasurable (hA.inter hG),
    actualPrimeAtomWindow,← hI,finiteAtoms_apply _ _ _ (hEmbed (hA.inter hG))]
  change (∑ p ∈ U, (A ∩ G).indicator
      (fun _ => ((odds θ p * posPart (coefficientKernel c {p})).toNNReal : ℝ≥0∞))
      (singletonEmbed (x p))) ≤
    (r : ℝ≥0∞) * ∑ p ∈ I, (singletonEmbed ⁻¹' (A ∩ G)).indicator
      (fun _ => ((odds θ p).toNNReal : ℝ≥0∞)) (x p)
  rw [Finset.mul_sum]
  have hF : U.filter (fun p => singletonEmbed (x p) ∈ A ∩ G) =
      I.filter (fun p => singletonEmbed (x p) ∈ A ∩ G) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp,hAG⟩
      have hh : a < x p ∧ x p < b := hAG.2
      refine ⟨(signBox_mem hD hb₁ S E p).mpr ⟨(Finset.mem_filter.mp hp).1,hh.1,hh.2.le⟩, hAG⟩
    · rintro ⟨hp,hAG⟩
      have hh := (signBox_mem hD hb₁ S E p).mp hp
      exact ⟨Finset.mem_filter.mpr ⟨hh.1,hh.2.2.trans hb.le⟩,hAG⟩
  simp only [Set.indicator_apply,Set.mem_preimage]
  rw [← Finset.sum_filter]
  simp_rw [mul_ite,mul_zero]
  rw [← Finset.sum_filter,hF]
  apply Finset.sum_le_sum
  intro p hp
  have hp' := (signBox_mem hD hb₁ S E p).mp (Finset.mem_filter.mp hp).1
  have hU : p ∈ U := Finset.mem_filter.mpr ⟨hp'.1,hp'.2.2.trans hb.le⟩
  have hw := (odds_nonneg_retained S E θ h.prob p hp'.1).1
  simp only [← ENNReal.coe_mul]
  apply ENNReal.coe_le_coe.mpr
  apply NNReal.coe_le_coe.mp
  simp only [posPart,NNReal.coe_mul,Real.coe_toNNReal _ hw,Real.coe_toNNReal _ (by positivity : 0 ≤ 56/a),
    Real.coe_toNNReal _ (mul_nonneg hw (le_max_right _ _)),r]
  rw [mul_comm (56/a)]
  exact mul_le_mul_of_nonneg_left (hDom p hU hp'.2.1.le) hw

theorem actual_small_one_window_limit_ac {ι : Type*} {F : Filter ι} [F.NeBot]
    (D h₀ B δ : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ) (c : ι → Finset ℕ → ℝ)
    (hD : Tendsto D F atTop) (hh₀ : Tendsto h₀ F (𝓝 0))
    (hg : ∀ᶠ j in F, PrimeSignData (D j) (h₀ j) (B j) (δ j) (S j) (E j) (θ j) (c j))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1/2)
    (hdom : ∀ᶠ j in F, ∀ p ∈ smallPrimes (D j) (S j) (E j), a ≤ primePosition (D j) p →
      max (coefficientKernel (c j) {p}) 0 ≤ 56/a)
    {L : FiniteMeasure (Fin 1 → ℝ)}
    (hT : Tendsto (fun j => actualSmallOrdered (D j) (S j) (E j) (θ j) (c j) 1 true) F (𝓝 L)) :
    (L : Measure (Fin 1 → ℝ)).restrict (singletonOpenWindow a b) ≪ orderedSmallReference 1 := by
  let ν := (56/a : ℝ).toNNReal • (primeReferenceWindow a b ha).map singletonEmbed
  have hS : Tendsto (fun j => (56/a : ℝ).toNNReal •
      (actualPrimeAtomWindow (D j) a b (S j) (E j) (θ j) true).map singletonEmbed) F (𝓝 ν) :=
    finiteMeasure_const_scale_tendsto
      ((FiniteMeasure.continuous_map singletonEmbed_continuous).continuousAt.tendsto.comp
        (actualPrimeAtomWindow_weak D h₀ B δ S E θ c hD ha hab.le
          (hb.le.trans (by norm_num)) hh₀ hg true)) _
  have hN : (ν : Measure (Fin 1 → ℝ)) ≪ orderedSmallReference 1 := by
    unfold ν
    rw [FiniteMeasure.toMeasure_smul,FiniteMeasure.map]
    have href : (primeReferenceWindow a b ha : Measure ℝ) ≤ smallPrimeReference := by
      rw [← smallPrimeReference_restrict_eq ha hb]
      exact Measure.restrict_le_self
    apply Measure.AbsolutelyContinuous.smul_left
    apply Measure.absolutelyContinuous_of_le
    change (primeReferenceWindow a b ha : Measure ℝ).map singletonEmbed ≤
      Measure.pi (fun _ : Fin 1 => smallPrimeReference)
    rw [← (singletonEmbed_preserving smallPrimeReference).map_eq]
    exact Measure.map_mono href singletonEmbed_continuous.measurable
  refine localized_weak_domination_ac (singletonOpenWindow_open a b) hT hS ?_ hN
  filter_upwards [hg,hdom,hD.eventually (eventually_gt_atTop (1:ℝ))] with j hj hj' hDj
  exact actual_small_one_window_domination hDj ha hb _ _ _ _ hj hj'

#print axioms localized_weak_domination_ac
#print axioms finiteMeasure_const_scale_tendsto
#print axioms singletonEmbed_preserving
#print axioms actual_small_one_window_domination
#print axioms actual_small_one_window_limit_ac

end
end GreavesMertens
