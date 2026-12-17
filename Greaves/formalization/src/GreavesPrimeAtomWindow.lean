import GreavesOrderedPacketMeasure
import GreavesPrimeWeakConvergence
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The background-coordinate prime laws converge as actual finite
measures on every fixed positive cutoff, not just on interval masses. -/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Topology ENNReal NNReal Interval BoundedContinuousFunction

namespace GreavesMertens

theorem finiteAtoms_integral_real {I X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [MeasurableSingletonClass X] (s : Finset I) (x : I → X) (w : I → ℝ≥0) (f : X →ᵇ ℝ) :
    (∫ z, f z ∂(finiteAtoms s x w : Measure X)) = ∑ i ∈ s, (w i : ℝ)*f (x i) := by
  rw [finiteAtoms,FiniteMeasure.toMeasure_sum,integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [FiniteMeasure.toMeasure_smul]
    change (∫ z, f z ∂(w i • Measure.dirac (x i))) = _
    rw [integral_smul_nnreal_measure, integral_dirac (f : X → ℝ), NNReal.smul_def, smul_eq_mul]
  · intro i hi
    exact f.integrable (μ:=((w i • finiteAtom (x i) : FiniteMeasure X) : Measure X))

noncomputable def primeReferenceWindow (a b : ℝ) (ha : 0 < a) : FiniteMeasure ℝ := by
  let ρ := volume.restrict (Set.Ioc a b)
  let w (x : ℝ) := (1/x).toNNReal
  haveI : IsFiniteMeasure ρ := ⟨by
    rw [show ρ Set.univ = volume (Set.Ioc a b) by simp [ρ],Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  have hm : ρ.withDensity (fun x => (w x : ℝ≥0∞)) ≤ ρ.withDensity (fun _ => ((1/a).toNNReal : ℝ≥0∞)) := by
    apply withDensity_mono
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Set.Ioc a b))] with x hx
    exact ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal (one_div_le_one_div_of_le ha hx.1.le))
  haveI : IsFiniteMeasure (ρ.withDensity (fun _ => ((1/a).toNNReal : ℝ≥0∞))) := by
    rw [withDensity_const]
    refine ⟨?_⟩
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  exact ⟨ρ.withDensity (fun x => (w x : ℝ≥0∞)),isFiniteMeasure_of_le _ hm⟩

theorem primeReferenceWindow_integral {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (f : ℝ →ᵇ ℝ) :
    (∫ z, f z ∂(primeReferenceWindow a b ha : Measure ℝ)) = ∫ x in a..b, f x/x := by
  change (∫ z, f z ∂((volume.restrict (Set.Ioc a b)).withDensity
    (fun x => ((1/x).toNNReal : ℝ≥0∞)))) = _
  have hw : Measurable (fun x : ℝ => (1/x).toNNReal) :=
    continuous_real_toNNReal.measurable.comp (measurable_const.div measurable_id)
  rw [integral_withDensity_eq_integral_smul hw,intervalIntegral.integral_of_le hab]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hx₀ : 0 < x := ha.trans hx.1
  change (1/x).toNNReal • f x = f x/x
  rw [NNReal.smul_def,Real.coe_toNNReal _ (by positivity : 0 ≤ (1:ℝ)/x)]
  ring

noncomputable def actualPrimeAtomWindow (D a b : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ) (useOdds : Bool) :
    FiniteMeasure ℝ :=
  finiteAtoms (primeBand (D^a) (D^b) \ (S ∪ E)) (primePosition D)
    (fun p => (if useOdds then odds θ p else θ p).toNNReal)

theorem actualPrimeAtomWindow_weak {ι : Type*} {F : Filter ι}
    (D h₀ B δ : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ) (c : ι → Finset ℕ → ℝ)
    (hD : Tendsto D F atTop) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hh₀ : Tendsto h₀ F (𝓝 0))
    (hg : ∀ᶠ j in F, PrimeSignData (D j) (h₀ j) (B j) (δ j) (S j) (E j) (θ j) (c j))
    (useOdds : Bool) :
    Tendsto (fun j => actualPrimeAtomWindow (D j) a b (S j) (E j) (θ j) useOdds)
      F (𝓝 (primeReferenceWindow a b ha)) := by
  have hvalid : ∀ᶠ j in F, h₀ j ≤ a ∧ S j ⊆ Nat.primesLE ⌊D j ^ h₀ j⌋₊ ∧
        (∀ p ∈ E j, p.Prime) ∧ (∏ p ∈ E j, (p : ℝ)) ≤ D j^(4:ℝ) ∧
        ∀ p ∈ retainedPrimes (D j) (S j) (E j), 1/((p:ℝ)+1) ≤ θ j p ∧ θ j p ≤ 1/(p:ℝ) := by
    filter_upwards [hg,hh₀.eventually (gt_mem_nhds ha)] with j hj hjcut
    exact ⟨hjcut.le,hj.initial,hj.exceptions_prime,hj.exceptions_prod,hj.prob⟩
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  rw [primeReferenceWindow_integral ha hab f]
  have hh := retained_prime_atoms_test_tendsto D h₀ S E θ hD ha hab hb hvalid f.continuous.continuousOn
  have heq : (fun j => ∫ x, f x ∂(actualPrimeAtomWindow (D j) a b (S j) (E j) (θ j) useOdds : Measure ℝ))
      =ᶠ[F] (fun j => ∑ p ∈ primeBand (D j^a) (D j^b) \ (S j ∪ E j),
          (if useOdds then odds (θ j) p else θ j p)*f (primePosition (D j) p)) := by
    filter_upwards [hg,hD.eventually (eventually_gt_atTop (1:ℝ))] with j hj hjD
    rw [actualPrimeAtomWindow,finiteAtoms_integral_real]
    apply Finset.sum_congr rfl
    intro p hp
    have hpR := (signBox_mem hjD hb (S j) (E j) p).mp hp |>.1
    have hn := odds_nonneg_retained (S j) (E j) (θ j) hj.prob p hpR
    have hw : 0 ≤ (if useOdds then odds (θ j) p else θ j p) := by split_ifs <;> tauto
    rw [Real.coe_toNNReal _ hw]
  refine (show Tendsto (fun j => ∑ p ∈ primeBand (D j^a) (D j^b) \ (S j ∪ E j),
      (if useOdds then odds (θ j) p else θ j p)*f (primePosition (D j) p)) F (𝓝 _) from ?_).congr' heq.symm
  cases useOdds
  · simpa using hh.1
  · simpa only [ite_true,odds,GreavesRealTail.bernoulliOdds] using hh.2

#print axioms primeReferenceWindow_integral
#print axioms actualPrimeAtomWindow_weak
end GreavesMertens
