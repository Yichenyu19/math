import GreavesNontrivialSign
import GreavesSingletonInterior
import GreavesWeakMassRetention
import GreavesWeakPositiveDomination
import GreavesPacketDensityProjection

/-! Exact handoff between discrete sign losses and the separately
tracked positive singleton measure of the R36 compactness argument. -/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Nat.Prime Topology ENNReal NNReal

namespace GreavesMertens

/-- Same coefficient sequence as in the sign estimates satisfies all
previously checked singleton retention hypotheses, simultaneously. -/
theorem greaves_sign_and_singleton_retention {ι : Type*} {F : Filter ι}
    (D h₀ B δ α : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ) (c : ι → Finset ℕ → ℝ)
    (hD : Tendsto D F atTop) (hh₀ : Tendsto h₀ F (𝓝 0))
    (hB : Tendsto B F atTop) (hδ : Tendsto δ F (𝓝 0)) (hδ₀ : ∀ᶠ j in F, 0 < δ j)
    (hα : Tendsto α F (𝓝 0))
    (hg : ∀ᶠ j in F, PrimeSignData (D j) (h₀ j) (B j) (δ j) (S j) (E j) (θ j) (c j))
    (hnorm : ∀ᶠ j in F, packetNorm (smallPrimes (D j) (S j) (E j)) (odds (θ j)) (coefficientKernel (c j))+
      correctionNorm (smallPrimes (D j) (S j) (E j)) (largePrimes (D j) (S j) (E j))
        (odds (θ j)) (θ j) (c j) = 1)
    (hmean : ∀ᶠ j in F, -α j ≤ smallKernelMean (smallPrimes (D j) (S j) (E j)) (odds (θ j)) (c j)-
      correctionMean (smallPrimes (D j) (S j) (E j)) (largePrimes (D j) (S j) (E j))
        (odds (θ j)) (θ j) (c j)) :
    (∀ ε > 0, ∀ᶠ j in F, 1/2-ε ≤ emptySingletonPositiveMass
      (smallPrimes (D j) (S j) (E j)) (odds (θ j)) (c j)) ∧
    (∀ ε > 0, ∃ u : ℝ, 0 < u ∧ u ≤ 1/4 ∧ ∀ᶠ j in F,
      singletonPositiveMass (D j) (S j) (E j) (θ j) (c j) u < ε) ∧
    (∀ ε > 0, ∃ η : ℝ, 0 < η ∧ η ≤ 1/8 ∧ ∀ᶠ j in F,
      singletonRightPositiveMass (D j) (S j) (E j) (θ j) (c j) η < ε) ∧
    (∀ v : ℝ, 0 < v → v ≤ 1/2 → ∀ᶠ j in F,
      ∀ p ∈ smallPrimes (D j) (S j) (E j), v ≤ primePosition (D j) p →
        max (coefficientKernel (c j) {p}) 0 ≤ 56/v) := by
  have hvalid : ∀ᶠ j in F, S j ⊆ Nat.primesLE ⌊D j ^ h₀ j⌋₊ ∧
      (∀ p ∈ E j, p.Prime) ∧ (∏ p ∈ E j, (p : ℝ)) ≤ D j^(4:ℝ) ∧
      ∀ p ∈ retainedPrimes (D j) (S j) (E j), 1/((p:ℝ)+1) ≤ θ j p ∧ θ j p ≤ 1/(p:ℝ) := hg.mono (fun _ hj => ⟨hj.initial,hj.exceptions_prime,hj.exceptions_prod,hj.prob⟩)
  have hlevel := hg.mono (fun _ hj => hj.level)
  have hallowed := hg.mono (fun _ hj => hj.allowed)
  have hC := hg.mono (fun _ hj => hj.norm_C)
  have hdom (v : ℝ) (hv : 0 < v) (hv' : v ≤ 1/2) :=
    actual_positive_singleton_domination D h₀ δ B S E θ c hD hh₀ hδ hB hvalid hlevel hallowed hC hv hv'
  exact ⟨greaves_prelimit_positive_nontrivial D h₀ B δ α S E θ c hD hh₀ hB hδ hδ₀ hα hg hnorm hmean,
    actual_positive_singleton_tightness D h₀ δ B S E θ c hD hh₀ hδ hB hvalid hlevel hallowed hC,
    positive_singleton_no_right_escape D h₀ S E θ c hD hh₀ hvalid
      (hdom (1/4) (by norm_num) (by norm_num)),
    hdom⟩

/-- Any separately extracted positive singleton weak limit with the
validated endpoint and local domination properties retains the
whole positive mass in its RN density. The two claims are kept
logically separate: retaining mass does not commute a signed
positive-part with convergence. -/
theorem retained_positive_rn_mass {ι : Type*} {F : Filter ι} [F.NeBot]
    {μs νs : ι → FiniteMeasure ℝ} {μ ν : FiniteMeasure ℝ}
    (hμ : Tendsto μs F (𝓝 μ)) (hν : Tendsto νs F (𝓝 ν))
    (E : Set ℝ) (hE : MeasurableSet E) (ρ : Measure ℝ) [SigmaFinite ρ]
    (hνac : (ν : Measure ℝ) ≪ ρ)
    (hdom : ∀ᶠ j in F, (μs j : Measure ℝ) ≤ (νs j : Measure ℝ))
    (hbudget : ∀ ε : ℝ≥0, 0 < ε → ∃ G : Set ℝ, IsOpen G ∧ Eᶜ ⊆ G ∧
      ∀ᶠ j in F, (μs j : Measure ℝ) G ≤ ε) :
    (μ : Measure ℝ) ≪ ρ ∧
    Tendsto (fun j => (μs j : Measure ℝ) Set.univ) F
      (𝓝 (∫⁻ x in E, (μ : Measure ℝ).rnDeriv ρ x ∂ρ)) := by
  have hreg : Measure.WeaklyRegular (μ : Measure ℝ) := inferInstance
  let _ : Measure.WeaklyRegular (μ : Measure ℝ) := hreg
  have hμac := weakly_dominated_positive_measure_ac hμ hν hνac hdom
  have hNull := weak_limit_null_of_neighborhood_budgets hμ Eᶜ hbudget
  have hmass := weak_limit_mass_retained hμ hE hNull
  have heq : (μ : Measure ℝ) E = ∫⁻ x in E, (μ : Measure ℝ).rnDeriv ρ x ∂ρ := by
    have hdecomp := Measure.singularPart_add_rnDeriv (μ : Measure ℝ) ρ
    rw [Measure.singularPart_eq_zero_of_ac hμac,zero_add] at hdecomp
    conv_lhs => rw [← hdecomp]
    exact withDensity_apply _ hE
  exact ⟨hμac,heq ▸ hmass⟩

#print axioms greaves_sign_and_singleton_retention
#print axioms retained_positive_rn_mass
end GreavesMertens
