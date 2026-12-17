import GreavesSignLimits

/-! Normalization converts the two sign losses into surviving
empty-and-singleton mass. This is before any signed limits. -/

open Set Finset Real Filter
open scoped BigOperators Nat.Prime Topology

namespace GreavesMertens

noncomputable def smallKernelMean {P : Type*} (S : Finset P) (w : P → ℝ) (c : Finset P → ℝ) :=
  ∑ T ∈ S.powerset, packetWeight w T*coefficientKernel c T

noncomputable def correctionMean {P : Type*} [DecidableEq P]
    (S L : Finset P) (w θ : P → ℝ) (c : Finset P → ℝ) :=
  ∑ q ∈ L, θ q*(∑ T ∈ S.powerset, packetWeight w T*packetCorrection c q T)

noncomputable def emptySingletonPositiveMass {P : Type*} [DecidableEq P]
    (S : Finset P) (w : P → ℝ) (c : Finset P → ℝ) :=
  posPart (coefficientKernel c ∅)+∑ p ∈ S, w p*posPart (coefficientKernel c {p})

private theorem negPart_formula (x : ℝ) : |x|-x = 2*negPart x := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx,negPart,max_eq_right (by linarith)]
    ring
  · have hx' := le_of_not_ge hx
    rw [abs_of_nonpos hx',negPart,max_eq_left (by linarith)]
    ring

private theorem posPart_formula (x : ℝ) : |x|+x = 2*posPart x := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx,posPart,max_eq_left hx]
    ring
  · have hx' := le_of_not_ge hx
    rw [abs_of_nonpos hx',posPart,max_eq_right hx']
    ring

private theorem positive_singleton_expansion {P : Type*} [DecidableEq P]
    (S : Finset P) (w : P → ℝ) (c : Finset P → ℝ) :
    (∑ T ∈ S.powerset.filter (fun T => ¬2 ≤ T.card),
        packetWeight w T*posPart (coefficientKernel c T)) = emptySingletonPositiveMass S w c := by
  classical
  have heq : S.powerset.filter (fun T => ¬2 ≤ T.card) = insert ∅ (S.image fun p => {p}) := by
    ext T
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_insert,Finset.mem_image,not_le]
    constructor
    · rintro ⟨hsub,hcard⟩
      by_cases h : T.card = 0
      · exact Or.inl (Finset.card_eq_zero.mp h)
      · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp (show T.card=1 by omega)
        exact Or.inr ⟨p,hsub (Finset.mem_singleton_self _),rfl⟩
    · rintro (rfl | ⟨p,hp,rfl⟩)
      · simp
      · simp [hp]
  have hne : (∅:Finset P) ∉ S.image (fun p => {p}) := by
    simp
  rw [heq,Finset.sum_insert hne,Finset.sum_image (fun _ _ _ _ h => Finset.singleton_injective h)]
  simp only [packetWeight,Finset.prod_empty,one_mul,Finset.prod_singleton,emptySingletonPositiveMass]

/-- The exact balance identity after normalization. The positive
mass retained in empty and singleton rows is at least one half
minus the two sign losses and half the violating margin. -/
theorem normalized_singleton_positive_lower {P : Type*} [DecidableEq P]
    (S L : Finset P) (w θ : P → ℝ) (c : Finset P → ℝ) (α : ℝ)
    (hnorm : packetNorm S w (coefficientKernel c)+correctionNorm S L w θ c = 1)
    (hmean : -α ≤ smallKernelMean S w c-correctionMean S L w θ c) :
    (1-α)/2 - negativeCorrectionMass S L w θ c - positiveMultipacketMass S w c ≤
      emptySingletonPositiveMass S w c := by
  classical
  have h₁ : packetNorm S w (coefficientKernel c)+smallKernelMean S w c =
      2*(∑ T ∈ S.powerset, packetWeight w T*posPart (coefficientKernel c T)) := by
    unfold packetNorm smallKernelMean
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    rw [← mul_add,posPart_formula]
    ring
  have h₂ : correctionNorm S L w θ c-correctionMean S L w θ c =
      2*negativeCorrectionMass S L w θ c := by
    unfold correctionNorm correctionMean negativeCorrectionMass packetNorm
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q hq
    rw [← mul_sub,← Finset.sum_sub_distrib]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    rw [← mul_sub,negPart_formula]
    ring
  rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun T => 2 ≤ T.card),
    positive_singleton_expansion] at h₁
  change packetNorm S w (coefficientKernel c)+smallKernelMean S w c =
    2*(positiveMultipacketMass S w c+emptySingletonPositiveMass S w c) at h₁
  linarith only [hnorm,hmean,h₁,h₂]

/-- True quantitative nontriviality after the two discrete sign losses.
The pre-limit positive parts are computed before any vague extraction. -/
theorem greaves_prelimit_positive_nontrivial {ι : Type*} {F : Filter ι}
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
    ∀ ε > 0, ∀ᶠ j in F, 1/2-ε ≤ emptySingletonPositiveMass (smallPrimes (D j) (S j) (E j)) (odds (θ j)) (c j) := by
  intro ε hε
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨h₁,h₂⟩ := actual_greaves_sign_losses_tendsto_zero D h₀ B δ S E θ c hD hh₀ hB hδ hδ₀ hg
  filter_upwards [hnorm,hmean,h₁.eventually (gt_mem_nhds hε'),h₂.eventually (gt_mem_nhds hε'),
    hα.eventually (gt_mem_nhds hε')] with j hj hm hl₁ hl₂ hα'
  have h := normalized_singleton_positive_lower (smallPrimes (D j) (S j) (E j))
    (largePrimes (D j) (S j) (E j)) (odds (θ j)) (θ j) (c j) (α j) hj hm
  linarith only [h,hl₁,hl₂,hα',hε]

#print axioms normalized_singleton_positive_lower
#print axioms greaves_prelimit_positive_nontrivial
end GreavesMertens

#print axioms GreavesMertens.negPart_formula

#print axioms GreavesMertens.posPart_formula

#print axioms GreavesMertens.positive_singleton_expansion
