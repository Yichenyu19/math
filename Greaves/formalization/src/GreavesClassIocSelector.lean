import GreavesUniformTop

noncomputable section
namespace GreavesFinite
open Finset
open scoped BigOperators
/-- A convenient family interface that returns the exact real test errors. -/
theorem R37_class_tests_many_Ioc (k L A : ℕ) (ζ J ν α β : ℝ)
    (hk : 0 < k) (hL : 0 < L) (hν : 0 < ν)
    (hA : 1+(3*L+2)*(2*k) ≤ A) (hGap : J+ν < ζ*(k : ℝ)/2)
    (hβ0 : 0 < β) (hβα : 3*β/2 ≤ α) (hβ : β ≤ 2/3) :
    ∃ η T : ℝ, 0 < η ∧ ∀ X : ℕ, T ≤ (X : ℝ) → ∀ (tests : Finset ClassTest)
      (cfs : ClassTest → TestCoeffs), (tests.card : ℝ) ≤ (X : ℝ)^J →
      (∀ q ∈ tests, let b := q.2.1*q.2.2.1; 0 < b ∧ b ≤ X ∧ (X : ℝ)^ζ ≤ classTestLen X q) →
      (∀ q ∈ tests, (cfs q).support ⊆ Icc 1 (X^L) ∧ ∀ r, |cfs q r| ≤ (X : ℝ)^η) →
      ∃ good : Finset ℕ, good ⊆ (translatedInterval (X^A) (X^A)).toFinset ∧ X^A ≤ 2*good.card ∧
        ∀ Y ∈ good,
        (∀ q ∈ tests, |actualTestErr X q.2.1 q.2.2.1 (cfs q) Y| ≤
          classTestLen X q^(3/4 : ℝ)) ∧
        (∀ retained : List ℕ, retained.Nodup → retained ⊆ translatedInterval Y X →
          (↑(retained.filter (retainedExceptional X ⌊(X : ℝ)^β⌋₊
            ⌊(X : ℝ)^α⌋₊)).length : ℝ) ≤ 3*(X : ℝ)^(1-β/2)) := by
  obtain ⟨η,T,hη,hSelect⟩ := R37_actual_tests_many_good_Ioc k L A ζ J ν α β
    hk hL hν hA hGap hβ0 hβα hβ
  refine ⟨η,T,hη,?_⟩
  intro X hX tests cfs hTests hStep hCfs
  obtain ⟨good,hGood,hCard,hAll⟩ := hSelect X hX tests (fun q => q.2.1*q.2.2.1)
    (fun q r => (cfs q r : ℂ)) hTests (fun q hq => hStep q hq)
    (fun q hq r _ _ => by simpa [Complex.norm_real] using (hCfs q hq).2 r)
  refine ⟨good,hGood,hCard,?_⟩
  intro Y hY
  obtain ⟨hErr,hExc⟩ := hAll Y hY
  refine ⟨?_,hExc⟩
  intro q hq
  have h := hErr q hq
  rw [actualQuotient_eq_actualTestErr (cfs q) (X^L) X q.2.1 q.2.2.1 Y (hCfs q hq).1,
    Complex.norm_real] at h
  exact h

end GreavesFinite
#print axioms GreavesFinite.R37_class_tests_many_Ioc
