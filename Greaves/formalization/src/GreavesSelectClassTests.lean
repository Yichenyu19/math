import GreavesR37ManyGoodTranslations
import GreavesR37Bracket
import GreavesFourierClassBridge
import GreavesActualTestSelection

/-! Connect authentic R37 class coefficients directly to the completed
Fourier selector. No test errors and no high moments occur as premises. -/
noncomputable section
namespace GreavesFinite
open Finset Filter GreavesBracket
open scoped BigOperators

def classTestCoeffsDirect (cut : Bool → ℕ) (X : ℕ) (top : Bool → Finset ℕ)
    (cm cp : Bool → TestCoeffs) (q : ClassTest) : TestCoeffs :=
  classTestCoeffs (cut false) (cut true) X
    (fun t => (cm t).support) (fun t => (cp t).support) top
    (fun t r => cm t r) (fun t r => cp t r) q

theorem classTestDirect_support_and_norm (cut : Bool → ℕ) (X L : ℕ) (top : Bool → Finset ℕ)
    (cm cp : Bool → TestCoeffs) (η : ℝ) (hX : 0 < X) (hL : 2 ≤ L)
    (hSu : ∀ t r, r ∈ (cp t).support → 0 < r ∧ r ≤ X^(L-1) ∧ IntervalSmallPrimes (cut t) r)
    (hSl : ∀ t r, r ∈ (cm t).support → 0 < r ∧ r ≤ X^(L-1))
    (hU : ∀ t r, |cp t r| ≤ 1) (hM : ∀ t r, |cm t r| ≤ (X : ℝ)^η)
    (hTop : ∀ t r, r ∈ top t → 0 < r ∧ r ≤ X ∧ IntervalRoughPrimes (cut t) r)
    (hXη : 2 ≤ (X : ℝ)^η) (t : Bool) (u d : ℕ) (i : Fin 4) (hd : 0 < d) :
    let cfs := classTestCoeffsDirect cut X top cm cp (t,u,d,i)
    cfs.support ⊆ Icc 1 (X^L) ∧ ∀ r : ℕ, |cfs r| ≤ (X : ℝ)^η := by
  have hcut : r05Cut (cut false) (cut true) t = cut t := by cases t <;> rfl
  have hlX : X^(L-1) ≤ X^L := Nat.pow_le_pow_right hX (by omega)
  have hMul : X^(L-1)*X = X^L := by rw [← pow_succ,show L-1+1=L by omega]
  fin_cases i
  · simp only [classTestCoeffsDirect,classTestCoeffs,plonk_support_self]
    exact ⟨fun r hr => mem_Icc.mpr ⟨(hSl t r hr).1,(hSl t r hr).2.trans hlX⟩,hM t⟩
  · norm_num [classTestCoeffsDirect,classTestCoeffs,plonk_support_self]
    exact ⟨fun r hr => mem_Icc.mpr ⟨(hSu t r hr).1,(hSu t r hr).2.1.trans hlX⟩,
      fun r => (hU t r).trans (by linarith)⟩
  · norm_num [classTestCoeffsDirect,classTestCoeffs,hcut]
    exact ⟨fun r hr => by
      obtain ⟨hr0,hr2⟩ := squareCoeffs_pos_bound (cut t) X d hX hr
      exact mem_Icc.mpr ⟨hr0,hr2.trans (Nat.pow_le_pow_right hX hL)⟩,
      fun r => (squareCoeffs_abs_bound (cut t) X d r).trans hXη⟩
  · norm_num [classTestCoeffsDirect,classTestCoeffs]
    refine ⟨?_,?_⟩
    · intro r hr
      obtain ⟨hr0,hrX⟩ := wallCoeffs_pos_bound (cp t).support (top t) d X (X^(L-1)) (cp t)
        hd (fun a ha => ⟨(hSu t a ha).1,(hSu t a ha).2.1⟩)
        (fun a ha => ⟨(hTop t a ha).1,(hTop t a ha).2.1⟩) hr
      exact mem_Icc.mpr ⟨hr0,hMul ▸ hrX⟩
    · intro r
      exact (wallCoeffs_bound (cp t).support (top t) (cut t) d (cp t) 1
        (fun a ha => (hSu t a ha).1) (fun a ha => (hSu t a ha).2.2)
        (fun a ha => (hTop t a ha).2.2) hd (fun a _ => hU t a) (by norm_num) r).trans (by linarith)

/-- A convenient family interface that returns the exact real test errors. -/
theorem R37_class_tests_one_translate (k L A : ℕ) (ζ J ν α β : ℝ)
    (hk : 0 < k) (hL : 0 < L) (hν : 0 < ν)
    (hA : 1+(3*L+2)*(2*k) ≤ A) (hGap : J+ν < ζ*(k : ℝ)/2)
    (hβ0 : 0 < β) (hβα : 3*β/2 ≤ α) (hβ : β ≤ 2/3) :
    ∃ η T : ℝ, 0 < η ∧ ∀ X : ℕ, T ≤ (X : ℝ) → ∀ (tests : Finset ClassTest)
      (cfs : ClassTest → TestCoeffs), (tests.card : ℝ) ≤ (X : ℝ)^J →
      (∀ q ∈ tests, let b := q.2.1*q.2.2.1; 0 < b ∧ b ≤ X ∧ (X : ℝ)^ζ ≤ classTestLen X q) →
      (∀ q ∈ tests, (cfs q).support ⊆ Icc 1 (X^L) ∧ ∀ r, |cfs q r| ≤ (X : ℝ)^η) →
      ∃ Y ∈ Finset.Icc (X^A) (2*X^A),
        (∀ q ∈ tests, |actualTestErr X q.2.1 q.2.2.1 (cfs q) Y| ≤
          classTestLen X q^(3/4 : ℝ)) ∧
        (∀ retained : List ℕ, retained.Nodup → retained ⊆ translatedInterval Y X →
          (↑(retained.filter (retainedExceptional X ⌊(X : ℝ)^β⌋₊
            ⌊(X : ℝ)^α⌋₊)).length : ℝ) ≤ 3*(X : ℝ)^(1-β/2)) := by
  obtain ⟨η,T,hη,hSelect⟩ := R37_actual_tests_one_translate k L A ζ J ν α β
    hk hL hν hA hGap hβ0 hβα hβ
  refine ⟨η,T,hη,?_⟩
  intro X hX tests cfs hTests hStep hCfs
  obtain ⟨Y,hY,hErr,hExc⟩ := hSelect X hX tests (fun q => q.2.1*q.2.2.1)
    (fun q r => (cfs q r : ℂ)) hTests (fun q hq => hStep q hq)
    (fun q hq r _ _ => by simpa [Complex.norm_real] using (hCfs q hq).2 r)
  refine ⟨Y,hY,?_,hExc⟩
  intro q hq
  have h := hErr q hq
  rw [actualQuotient_eq_actualTestErr (cfs q) (X^L) X q.2.1 q.2.2.1 Y (hCfs q hq).1,
    Complex.norm_real] at h
  exact h

/-- A convenient family interface that returns the exact real test errors. -/
theorem R37_class_tests_many_good (k L A : ℕ) (ζ J ν α β : ℝ)
    (hk : 0 < k) (hL : 0 < L) (hν : 0 < ν)
    (hA : 1+(3*L+2)*(2*k) ≤ A) (hGap : J+ν < ζ*(k : ℝ)/2)
    (hβ0 : 0 < β) (hβα : 3*β/2 ≤ α) (hβ : β ≤ 2/3) :
    ∃ η T : ℝ, 0 < η ∧ ∀ X : ℕ, T ≤ (X : ℝ) → ∀ (tests : Finset ClassTest)
      (cfs : ClassTest → TestCoeffs), (tests.card : ℝ) ≤ (X : ℝ)^J →
      (∀ q ∈ tests, let b := q.2.1*q.2.2.1; 0 < b ∧ b ≤ X ∧ (X : ℝ)^ζ ≤ classTestLen X q) →
      (∀ q ∈ tests, (cfs q).support ⊆ Icc 1 (X^L) ∧ ∀ r, |cfs q r| ≤ (X : ℝ)^η) →
      ∃ good : Finset ℕ, good ⊆ Finset.Icc (X^A) (2*X^A) ∧ X^A+1 ≤ 2*good.card ∧
        ∀ Y ∈ good,
        (∀ q ∈ tests, |actualTestErr X q.2.1 q.2.2.1 (cfs q) Y| ≤
          classTestLen X q^(3/4 : ℝ)) ∧
        (∀ retained : List ℕ, retained.Nodup → retained ⊆ translatedInterval Y X →
          (↑(retained.filter (retainedExceptional X ⌊(X : ℝ)^β⌋₊
            ⌊(X : ℝ)^α⌋₊)).length : ℝ) ≤ 3*(X : ℝ)^(1-β/2)) := by
  obtain ⟨η,T,hη,hSelect⟩ := R37_actual_tests_many_good_translations k L A ζ J ν α β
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
#print axioms GreavesFinite.classTestDirect_support_and_norm
#print axioms GreavesFinite.R37_class_tests_one_translate

#print axioms GreavesFinite.R37_class_tests_many_good
