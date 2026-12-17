import GreavesR36References
import GreavesActualSelectedLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Actual retained small-prime free weights, with their maximum
atom and total window mass controlled by proved elementary estimates. -/

open Set Filter Finset Real MeasureTheory
open scoped ENNReal NNReal Topology BigOperators

namespace GreavesMertens

noncomputable def actualSmallWeight (D : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ)
    (p : smallPrimes D S E) : ℝ≥0 :=
  (odds θ p.val).toNNReal

noncomputable def actualSmallWindowWeight (D a b : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ)
    (p : smallPrimes D S E) : ℝ≥0 :=
  if primePosition D p.val ∈ Set.Ioc a b then actualSmallWeight D S E θ p else 0

theorem actualSmallWindow_oneAtomLaw {D a b : ℝ} (hD : 1 < D) (hb : b ≤ 1/2)
    (S E : Finset ℕ) (θ : ℕ → ℝ) :
    oneAtomLaw (primePosition D ∘ Subtype.val) (actualSmallWindowWeight D a b S E θ) =
      actualPrimeAtomWindow D a b S E θ true := by
  classical
  apply Subtype.ext
  apply Measure.ext
  intro G hG
  change (finiteAtoms Finset.univ (primePosition D ∘ Subtype.val) (actualSmallWindowWeight D a b S E θ) : Measure ℝ) G =
    (finiteAtoms (signBox D a b S E) (primePosition D) (fun p => (odds θ p).toNNReal) : Measure ℝ) G
  rw [finiteAtoms_apply _ _ _ hG,finiteAtoms_apply _ _ _ hG]
  let f (p : ℕ) := G.indicator (fun _ => ((odds θ p).toNNReal : ℝ≥0∞)) (primePosition D p)
  have hS : (smallPrimes D S E).filter (fun p => primePosition D p ∈ Set.Ioc a b) =
      signBox D a b S E := by
    ext p
    rw [Finset.mem_filter,signBox_mem hD (hb.trans (by norm_num))]
    constructor
    · intro hp
      exact ⟨(Finset.mem_filter.mp hp.1).1,hp.2⟩
    · intro hp
      exact ⟨Finset.mem_filter.mpr ⟨hp.1,hp.2.2.trans hb⟩,hp.2⟩
  rw [← hS,Finset.sum_filter]
  change _ = ∑ p ∈ smallPrimes D S E, if primePosition D p ∈ Set.Ioc a b then f p else 0
  rw [Finset.sum_subtype (smallPrimes D S E) (fun _ => Iff.rfl) (fun p => if primePosition D p ∈ Set.Ioc a b then f p else 0)]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : primePosition D p.val ∈ Set.Ioc a b
  · simp [actualSmallWindowWeight,hp,actualSmallWeight,f]
  · simp [actualSmallWindowWeight,hp]

theorem actualSmallWindow_atom_cap {D a b h₀ B δ : ℝ} (hD : 1 < D)
    (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ) (h : PrimeSignData D h₀ B δ S E θ c)
    (p : smallPrimes D S E) :
    actualSmallWindowWeight D a b S E θ p ≤ (2/D^a).toNNReal := by
  classical
  unfold actualSmallWindowWeight
  split_ifs with hx
  · unfold actualSmallWeight
    apply Real.toNNReal_le_toNNReal
    have hD₀ : 0 < D := lt_trans zero_lt_one hD
    have hpR := (Finset.mem_filter.mp p.property).1
    have hp₂ : (2:ℝ) ≤ p.val := by
      exact_mod_cast (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hpR).1).two_le
    have hp₀ : (0:ℝ) < p.val := by linarith
    have hw := h.prob p.val hpR
    have half : θ p.val ≤ 1/2 := hw.2.trans ((div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp₂))
    have hh : D^a < p.val := by
      have hh := (lt_div_iff₀ (log_pos hD)).mp hx.1
      rw [← log_rpow hD₀] at hh
      exact (log_lt_log_iff (Real.rpow_pos_of_pos hD₀ _) hp₀).mp hh
    have hden : 0 < 1-θ p.val := by linarith
    calc
      odds θ p.val ≤ 2 * θ p.val := by
        apply (div_le_iff₀ hden).mpr
        have hn := (odds_nonneg_retained S E θ h.prob p.val hpR).2
        nlinarith only [half,hn,mul_nonneg hn (show 0 ≤ 1/2-θ p.val by linarith)]
      _ ≤ 2 * (1/(p.val:ℝ)) := mul_le_mul_of_nonneg_left hw.2 (by norm_num)
      _ ≤ 2/D^a := by
        rw [← mul_div_assoc,mul_one]
        exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hD₀ _) hh.le
  · exact zero_le

theorem actualSmallWindow_inputs {ι : Type*} {F : Filter ι}
    (D h₀ B δ : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ) (c : ι → Finset ℕ → ℝ)
    (hD : Tendsto D F atTop) (hh₀ : Tendsto h₀ F (𝓝 0))
    (hg : ∀ᶠ j in F, PrimeSignData (D j) (h₀ j) (B j) (δ j) (S j) (E j) (θ j) (c j))
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    Tendsto (fun j => oneAtomLaw (primePosition (D j) ∘ Subtype.val)
        (actualSmallWindowWeight (D j) a b (S j) (E j) (θ j)))
      F (𝓝 (primeReferenceWindow a b ha)) ∧
    Tendsto (fun j => (2/(D j)^a).toNNReal) F (𝓝 0) ∧
    ∀ᶠ j in F, ∀ p, actualSmallWindowWeight (D j) a b (S j) (E j) (θ j) p ≤ (2/(D j)^a).toNNReal := by
  have hD' := hD.eventually (eventually_gt_atTop (1:ℝ))
  refine ⟨?_,?_,?_⟩
  · refine (actualPrimeAtomWindow_weak D h₀ B δ S E θ c hD ha hab (hb.trans (by norm_num)) hh₀ hg true).congr' ?_
    filter_upwards [hD'] with j hj
    exact (actualSmallWindow_oneAtomLaw hj hb (S j) (E j) (θ j)).symm
  · have hh : Tendsto (fun j => 2/(D j)^a) F (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero,Function.comp_apply,Pi.inv_apply] using
        (((tendsto_rpow_atTop ha).comp hD).inv_tendsto_atTop).const_mul (2:ℝ)
    change Tendsto (Real.toNNReal ∘ fun j => 2 / D j ^ a) F (𝓝 0)
    simpa only [Real.toNNReal_zero,Function.comp_apply] using (continuous_real_toNNReal.tendsto 0).comp hh
  · filter_upwards [hD',hg] with j hj hjg p
    exact actualSmallWindow_atom_cap hj (S j) (E j) (θ j) (c j) hjg p

#print axioms actualSmallWindow_oneAtomLaw
#print axioms actualSmallWindow_atom_cap
#print axioms actualSmallWindow_inputs
end GreavesMertens
