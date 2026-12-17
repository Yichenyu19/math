import GreavesClassCoefficients
import GreavesRoughSquareTail

/-! Turn the actual four arithmetic tests into the two local estimates
used in the R37 reconstruction. -/

noncomputable section
namespace GreavesFinite
open Finset
open scoped BigOperators

def classScale (X u : ℕ) (V : ℝ) : ℝ := (X : ℝ)*V/(u : ℝ)

def stepScale (X u d : ℕ) : ℝ := (X : ℝ)/((u*d : ℕ) : ℝ)

theorem stepScale_mul (X u d : ℕ) (V : ℝ) :
    stepScale X u d * V = classScale X u V / (d : ℝ) := by
  simp only [stepScale,classScale,Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
  ring

def actualTestErr (X u d : ℕ) (cfs : TestCoeffs) (Y : ℕ) : ℝ :=
  (∑ v ∈ quotientInterval Y X (u*d), divisorTest cfs v) -
    stepScale X u d * testMean cfs

theorem squareTestMean_le (cut X d : ℕ) (hc : 0 < cut) (hd : 0 < d) :
    squareTestMean cut X d ≤ ((d.primeFactors.card : ℝ)+1)/(cut : ℝ) := by
  classical
  unfold squareTestMean
  rw [add_div]
  have hsub : (primeBand cut X).filter (fun p => p ∣ d) ⊆ d.primeFactors := by
    intro p hp
    have h1 := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_primeBand.mp h1.1).2.2,h1.2,hd.ne'⟩
  have ha :
      ∑ p ∈ (primeBand cut X).filter (fun p => p ∣ d), (1 : ℝ)/(p : ℝ) ≤
        (d.primeFactors.card : ℝ)/(cut : ℝ) := calc
    _ ≤ ∑ _ ∈ (primeBand cut X).filter (fun p => p ∣ d), (1 : ℝ)/(cut : ℝ) := by
      apply sum_le_sum
      intro p hp
      have hp' := (mem_primeBand.mp (mem_filter.mp hp).1).1
      exact one_div_le_one_div_of_le (by exact_mod_cast hc) (by exact_mod_cast hp'.le)
    _ = (((primeBand cut X).filter (fun p => p ∣ d)).card : ℝ)/(cut : ℝ) := by
      simp [div_eq_mul_inv]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hsub) (by positivity)
  have hb :
      ∑ p ∈ primeBand cut X, (1 : ℝ)/(↑(p*p) : ℝ) ≤ (1 : ℝ)/(cut : ℝ) := calc
    _ ≤ ∑ p ∈ Ioc cut X, (1 : ℝ)/(p : ℝ)^2 := by
      simp_rw [Nat.cast_mul, ← pow_two]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ _ := interval_reciprocal_square_sum_le hc
  exact add_le_add ha hb

/-- Finite arithmetic at the heart of classes.tex (interval and wall).
The error assumptions concern actual input divisor sums, not M or its wall. -/
theorem actualClass_centers_from_tests (Aminus Aplus top : Finset ℕ) (wminus wplus : ℕ → ℝ)
    {beta tau U X Y u d : ℕ} {t : Bool}
    (hbt : beta ≤ tau) (hu : u ∈ r05Classes beta U t) (hu0 : 0 < u)
    (hd : Squarefree d) (hdr : IntervalRoughPrimes (r05Cut beta tau t) d)
    (hA0 : ∀ a ∈ Aplus, 0 < a)
    (hA : ∀ a ∈ Aplus, IntervalSmallPrimes (r05Cut beta tau t) a)
    (htop : ∀ r ∈ top, IntervalRoughPrimes (r05Cut beta tau t) r)
    (hlo : ∀ v, divisorTest (plonk Aminus id wminus) v ≤ oneIf (IntervalRoughPrimes (r05Cut beta tau t) v))
    (hhi : ∀ v, oneIf (IntervalRoughPrimes (r05Cut beta tau t) v) ≤ divisorTest (plonk Aplus id wplus) v)
    (δ C Csq Cband V e : ℝ) (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hV : 0 ≤ V)
    (hLo : |testMean (plonk Aminus id wminus)-V| ≤ C*δ*V)
    (hHi : |testMean (plonk Aplus id wplus)-V| ≤ C*δ*V)
    (hSq : squareTestMean (r05Cut beta tau t) X d ≤ Csq*δ*V)
    (hBand : (∑ j ∈ topCofactors top d, (1 : ℝ)/(j : ℝ)) ≤ Cband*δ)
    (hWide : e ≤ δ*(stepScale X u d*V))
    (hErrLo : |actualTestErr X u d (plonk Aminus id wminus) Y| ≤ e)
    (hErrHi : |actualTestErr X u d (plonk Aplus id wplus) Y| ≤ e)
    (hErrSq : |actualTestErr X u d (squareCoeffs (r05Cut beta tau t) X d) Y| ≤ e)
    (hErrW : |actualTestErr X u d (wallCoeffs Aplus top d wplus) Y| ≤ e) :
    |(actualClassM beta tau U X Y t u d : ℝ) - classScale X u V/(d : ℝ)| ≤
      (C+max Csq 0+2)*(δ*classScale X u V)/(d : ℝ) ∧
    (actualWall top beta tau U X Y t u d : ℝ) ≤
      ((1+C*δ)*Cband+1)*(δ*classScale X u V)/(d : ℝ) := by
  classical
  have hd0 := Nat.pos_of_ne_zero hd.ne_zero
  have hStep : 0 ≤ stepScale X u d := by unfold stepScale; positivity
  have hStepV : 0 ≤ δ*(stepScale X u d*V) := by positivity
  have hSV : stepScale X u d*V = classScale X u V/(d : ℝ) := stepScale_mul X u d V
  obtain ⟨hml,hmu⟩ := actualClassM_le_ge_tests (X := X) (Y := Y) hbt hu hu0 hd hdr _ _ hlo hhi
  have hw := actualWall_le_test top (X := X) (Y := Y) hbt hu hu0 hd0 hdr _ hhi
  simp only [actualTestErr,divisorTest_squareCoeffs,testMean_squareCoeffs,
    divisorTest_wallCoeffs Aplus top (r05Cut beta tau t) d wplus hA0 hA htop hd0,
    testMean_wallCoeffs] at hErrLo hErrHi hErrSq hErrW
  have hL := (abs_le.mp hLo).1
  have hU := (abs_le.mp hHi).2
  have hL' := mul_le_mul_of_nonneg_left hL hStep
  have hU' := mul_le_mul_of_nonneg_left hU hStep
  have hsq' := mul_le_mul_of_nonneg_left hSq hStep
  have hmax := mul_le_mul_of_nonneg_right (le_max_left Csq 0) hStepV
  have hmax0 := mul_nonneg (le_max_right Csq 0) hStepV
  have hLow := (abs_le.mp hErrLo).1
  have hHigh := (abs_le.mp hErrHi).2
  have hS := (abs_le.mp hErrSq).2
  have hWall := (abs_le.mp hErrW).2
  have hBand0 : 0 ≤ ∑ j ∈ topCofactors top d, (1 : ℝ)/(j : ℝ) :=
    sum_nonneg (fun _ _ => by positivity)
  have hw₁ : testMean (plonk Aplus id wplus) *
       (∑ j ∈ topCofactors top d, (1 : ℝ)/(j : ℝ)) ≤ ((1+C*δ)*V)*(Cband*δ) := calc
    _ ≤ ((1+C*δ)*V) * (∑ j ∈ topCofactors top d, (1 : ℝ)/(j : ℝ)) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [hU]) hBand0
    _ ≤ _ := mul_le_mul_of_nonneg_left hBand (by positivity)
  have hw₂ := mul_le_mul_of_nonneg_left hw₁ hStep
  have hM : |(actualClassM beta tau U X Y t u d : ℝ) - stepScale X u d*V| ≤
      (C+max Csq 0+2)*(δ*(stepScale X u d*V)) := by
    rw [abs_le]
    constructor <;> nlinarith only [hml,hmu,hL',hU',hsq',hmax,hmax0,hLow,hHigh,hS,hWide,hStepV]
  have hW : (actualWall top beta tau U X Y t u d : ℝ) ≤
      ((1+C*δ)*Cband+1)*(δ*(stepScale X u d*V)) := by
    nlinarith only [hw,hWall,hw₂,hWide]
  rw [hSV] at hM hW
  constructor
  · (convert hM using 1; ring)
  · (convert hW using 1; ring)

end GreavesFinite
#print axioms GreavesFinite.squareTestMean_le
#print axioms GreavesFinite.actualClass_centers_from_tests
