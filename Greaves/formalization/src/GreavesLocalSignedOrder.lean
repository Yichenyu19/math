import GreavesWeakPositiveDomination
import GreavesPacketDensityProjection
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
A signed packet inequality is passed through weak convergence only
after multiplying both positive cross-sums by a window cutoff.
The cutoff vanishes outside the open region and is strictly positive
inside. The a.c. projection is taken after the measure comparison.
-/

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal NNReal BoundedContinuousFunction

namespace GreavesMertens

structure WindowCutoff (X : Type*) [TopologicalSpace X] where
  weight : X →ᵇ ℝ≥0
  bounded : ∀ x, weight x ≤ 1

theorem open_has_window_cutoff {X : Type*} [PseudoMetricSpace X] {G : Set X} (hG : IsOpen G) :
    ∃ χ : WindowCutoff X, (∀ x ∈ G, 0 < χ.weight x) ∧ (∀ x ∉ G, χ.weight x = 0) := by
  classical
  by_cases hu : G = Set.univ
  · subst G
    exact ⟨⟨1,fun x => le_rfl⟩,by simp,by simp⟩
  have hGne : Gᶜ.Nonempty := Set.nonempty_compl.mpr hu
  let f (x : X) := min (1:ℝ) (infDist x Gᶜ)
  have hnon x : 0 ≤ f x := le_min (by norm_num) infDist_nonneg
  have hone x : f x ≤ 1 := min_le_left ..
  let fb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨f,continuous_const.min (continuous_infDist_pt Gᶜ)⟩ 1 (by
      intro x y
      change dist (f x) (f y) ≤ 1
      rw [Real.dist_eq,abs_le]
      constructor <;> linarith only [hnon x,hnon y,hone x,hone y])
  let χ := fb.nnrealPart
  have hχ (x : X) : χ x = (f x).toNNReal := rfl
  refine ⟨⟨χ,?_⟩,?_,?_⟩
  · intro x
    rw [hχ]
    simpa only [Real.toNNReal_one] using Real.toNNReal_le_toNNReal (hone x)
  · intro x hx
    rw [hχ,Real.toNNReal_pos]
    have hin : x ∉ closure Gᶜ := by
      rw [hG.isClosed_compl.closure_eq]
      exact fun h => h hx
    exact lt_min (by norm_num) ((infDist_pos_iff_notMem_closure hGne).mp hin)
  · intro x hx
    rw [hχ,show f x = 0 by
      dsimp [f]
      rw [infDist_zero_of_mem hx]
      norm_num,Real.toNNReal_zero]

section Localization

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private theorem local_weight_measurable (χ : WindowCutoff X) :
    Measurable (fun x => (χ.weight x : ℝ≥0∞)) :=
  ENNReal.continuous_coe.measurable.comp χ.weight.continuous.measurable

private theorem cutoff_measure_le (χ : WindowCutoff X) (μ : Measure X) :
    μ.withDensity (fun x => (χ.weight x : ℝ≥0∞)) ≤ μ := by
  calc
    _ ≤ μ.withDensity (1 : X → ℝ≥0∞) := withDensity_mono (Filter.Eventually.of_forall fun x => by
      change (χ.weight x : ℝ≥0∞) ≤ 1
      exact_mod_cast χ.bounded x)
    _ = _ := withDensity_one

/-- Multiplication by a bounded nonnegative window function. -/
noncomputable def windowLocalize (χ : WindowCutoff X) (μ : FiniteMeasure X) : FiniteMeasure X :=
  ⟨(μ : Measure X).withDensity (fun x => (χ.weight x : ℝ≥0∞)),
    isFiniteMeasure_of_le (μ : Measure X) (cutoff_measure_le χ μ)⟩

theorem windowLocalize_tendsto {ι : Type*} {F : Filter ι}
    (χ : WindowCutoff X) {μs : ι → FiniteMeasure X} {μ : FiniteMeasure X}
    (hμ : Tendsto μs F (𝓝 μ)) :
    Tendsto (fun j => windowLocalize χ (μs j)) F (𝓝 (windowLocalize χ μ)) := by
  rw [FiniteMeasure.tendsto_iff_forall_lintegral_tendsto] at hμ ⊢
  intro g
  have hχ := local_weight_measurable χ
  have hg : Measurable (fun x => (g x : ℝ≥0∞)) :=
    ENNReal.continuous_coe.measurable.comp g.continuous.measurable
  simp only [windowLocalize]
  change Tendsto (fun i => ∫⁻ x, (g x : ℝ≥0∞) ∂((μs i : Measure X).withDensity fun x => (χ.weight x : ℝ≥0∞)))
    F (𝓝 (∫⁻ x, (g x : ℝ≥0∞) ∂((μ : Measure X).withDensity fun x => (χ.weight x : ℝ≥0∞))))
  simp_rw [lintegral_withDensity_eq_lintegral_mul _ hχ hg]
  simpa only [BoundedContinuousFunction.mul_apply,ENNReal.coe_mul,Pi.mul_apply] using hμ (χ.weight*g)

theorem windowLocalize_order_of_restrict_order
    (χ : WindowCutoff X) {μ ν : FiniteMeasure X} {G : Set X} (hG : MeasurableSet G)
    (hχ : ∀ x ∉ G, χ.weight x = 0)
    (h : (μ : Measure X).restrict G ≤ (ν : Measure X).restrict G) :
    (windowLocalize χ μ : Measure X) ≤ (windowLocalize χ ν : Measure X) := by
  have heq : (fun x => (χ.weight x : ℝ≥0∞)) = G.indicator (fun x => (χ.weight x : ℝ≥0∞)) := by
    funext x
    by_cases hx : x ∈ G
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx,hχ x hx,ENNReal.coe_zero]
  change (μ : Measure X).withDensity _ ≤ (ν : Measure X).withDensity _
  rw [heq,withDensity_indicator hG,withDensity_indicator hG]
  apply Measure.le_iff.mpr
  intro A hA
  rw [withDensity_apply _ hA,withDensity_apply _ hA]
  exact lintegral_mono' (Measure.restrict_mono Set.Subset.rfl h) le_rfl

theorem windowLocalize_projection (χ : WindowCutoff X) (μ : FiniteMeasure X) (ρ : Measure X)
    [SigmaFinite ρ] :
    (windowLocalize χ μ : Measure X).rnDeriv ρ =ᵐ[ρ]
      fun x => (χ.weight x : ℝ≥0∞) * (μ : Measure X).rnDeriv ρ x := by
  let p := (μ : Measure X).rnDeriv ρ
  let s := (μ : Measure X).singularPart ρ
  let q (x : X) := (χ.weight x : ℝ≥0∞)
  have hq : Measurable q := local_weight_measurable χ
  have hs₀ : s.withDensity q ≤ s := cutoff_measure_le χ s
  have hs : s.withDensity q ⟂ₘ ρ := (Measure.mutuallySingular_singularPart μ ρ).mono_ac
    (Measure.absolutelyContinuous_of_le hs₀) .rfl
  have hm : (windowLocalize χ μ : Measure X) =
      s.withDensity q + ρ.withDensity (fun x => q x*p x) := by
    change (μ : Measure X).withDensity q = _
    conv_lhs => rw [← Measure.singularPart_add_rnDeriv (μ : Measure X) ρ]
    rw [MeasureTheory.withDensity_add_measure,← MeasureTheory.withDensity_mul _ (Measure.measurable_rnDeriv _ _) hq]
    congr 1
    apply congrArg (ρ.withDensity)
    funext x
    exact mul_comm _ _
  exact (Measure.eq_rnDeriv (hq.mul (Measure.measurable_rnDeriv _ _)) hs hm).symm

end Localization

/-- The precise local signed-limit interface: compare the cross-adds
before and after the limit, and only then subtract their densities.
It neither commutes positive part with a weak limit nor uses a sharp
restriction as though it were weakly continuous. -/
theorem signed_weak_local_density_order {X ι : Type*} [PseudoMetricSpace X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : Filter ι} [F.NeBot] {G : Set X} (hG : IsOpen G)
    (P₀ N₀ Q₀ M₀ : ι → FiniteMeasure X) (P N Q M : FiniteMeasure X)
    (hP : Tendsto P₀ F (𝓝 P)) (hN : Tendsto N₀ F (𝓝 N))
    (hQ : Tendsto Q₀ F (𝓝 Q)) (hM : Tendsto M₀ F (𝓝 M))
    (horder : ∀ᶠ j in F, ((P₀ j + M₀ j : FiniteMeasure X) : Measure X).restrict G ≤
      ((Q₀ j + N₀ j : FiniteMeasure X) : Measure X).restrict G)
    (ρ : Measure X) [SigmaFinite ρ] :
    ∀ᵐ x ∂ρ, x ∈ G →
      ((P : Measure X).rnDeriv ρ x).toReal-((N : Measure X).rnDeriv ρ x).toReal ≤
      ((Q : Measure X).rnDeriv ρ x).toReal-((M : Measure X).rnDeriv ρ x).toReal := by
  obtain ⟨χ,hpos,hzero⟩ := open_has_window_cutoff hG
  have hleft := windowLocalize_tendsto χ (hP.add hM)
  have hright := windowLocalize_tendsto χ (hQ.add hN)
  have hlo : ((windowLocalize χ (P+M) : FiniteMeasure X) : Measure X) ≤
      ((windowLocalize χ (Q+N) : FiniteMeasure X) : Measure X) :=
    weakly_dominated_positive_measure_limit hleft hright
      (horder.mono fun _ h => windowLocalize_order_of_restrict_order χ hG.measurableSet hzero h)
  have h₀ := projected_signed_density_order (windowLocalize χ (P+M) : Measure X) 0
    (windowLocalize χ (Q+N) : Measure X) 0 ρ (by simpa only [add_zero] using hlo)
  filter_upwards [h₀,Measure.rnDeriv_zero ρ,windowLocalize_projection χ (P+M) ρ,windowLocalize_projection χ (Q+N) ρ,
    Measure.rnDeriv_add (P : Measure X) (M : Measure X) ρ,
    Measure.rnDeriv_add (Q : Measure X) (N : Measure X) ρ,
    Measure.rnDeriv_ne_top (P : Measure X) ρ,Measure.rnDeriv_ne_top (N : Measure X) ρ,
    Measure.rnDeriv_ne_top (Q : Measure X) ρ,Measure.rnDeriv_ne_top (M : Measure X) ρ]
    with x hx hz hPM hQN hPM' hQN' hp hn hq hm hxG
  rw [hz] at hx
  simp only [Pi.zero_apply,ENNReal.toReal_zero,sub_zero] at hx
  rw [hPM,hQN] at hx
  change ((χ.weight x : ℝ≥0∞) * ((P : Measure X)+(M : Measure X)).rnDeriv ρ x).toReal ≤
    ((χ.weight x : ℝ≥0∞) * ((Q : Measure X)+(N : Measure X)).rnDeriv ρ x).toReal at hx
  rw [hPM',hQN',Pi.add_apply,Pi.add_apply,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_add hp hm,ENNReal.toReal_add hq hn] at hx
  have hχ : 0 < (χ.weight x : ℝ) := by exact_mod_cast hpos x hxG
  simp only [ENNReal.coe_toReal] at hx
  have hx' := le_of_mul_le_mul_left hx hχ
  linarith only [hx']

#print axioms open_has_window_cutoff
#print axioms windowLocalize_tendsto
#print axioms windowLocalize_projection
#print axioms signed_weak_local_density_order
end GreavesMertens

#print axioms GreavesMertens.local_weight_measurable

#print axioms GreavesMertens.cutoff_measure_le
