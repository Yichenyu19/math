import GreavesClassCenters
import GreavesConcentrationBridge

/-! One common translate for both genuine class families. -/
noncomputable section
namespace GreavesFinite
open Finset
open scoped BigOperators

abbrev ClassTest := Bool × ℕ × ℕ × Fin 4

def classTestKeys (beta U : ℕ) (D : Bool → Finset ℕ) : Finset ClassTest :=
  univ.biUnion (fun t : Bool =>
    {t} ×ˢ ((r05Classes beta U t).toFinset ×ˢ (D t ×ˢ univ)))

@[simp] theorem mem_classTestKeys (beta U : ℕ) (D : Bool → Finset ℕ)
    (t : Bool) (u d : ℕ) (i : Fin 4) :
    (t,u,d,i) ∈ classTestKeys beta U D ↔ u ∈ r05Classes beta U t ∧ d ∈ D t := by
  classical
  cases t <;> simp [classTestKeys]

theorem card_classTestKeys_le (beta U X : ℕ) (D : Bool → Finset ℕ)
    (hD : ∀ t d, d ∈ D t → d ≤ X) :
    (classTestKeys beta U D).card ≤ 4*(U+2)*(X+1) := by
  classical
  unfold classTestKeys
  apply card_biUnion_le.trans
  simp only [card_product,card_singleton,one_mul,card_univ,Fintype.card_fin]
  rw [show (Finset.univ : Finset Bool) = {false,true} by decide,
    Finset.sum_insert (by decide),Finset.sum_singleton]
  have hd (t : Bool) : (D t).card ≤ X+1 := by
    simpa using card_le_card (show D t ⊆ range (X+1) by
      intro d hd
      exact mem_range.mpr (by have := hD t d hd; omega))
  have ht : (r05Classes beta U true).toFinset.card ≤ U+1 := by
    refine (List.toFinset_card_le _).trans ?_
    simpa [r05Classes,r05TauLabels] using List.length_filter_le (fun u => decide (R05TauLabel beta U u)) (List.range (U+1))
  have hf : (r05Classes beta U false).toFinset.card = 1 := by simp [r05Classes]
  have h1 := Nat.mul_le_mul ht (Nat.mul_le_mul_right 4 (hd true))
  have h2 := Nat.mul_le_mul_right 4 (hd false)
  rw [hf, one_mul]
  nlinarith only [h1,h2]

def classTestCoeffs (beta tau X : ℕ) (Aminus Aplus top : Bool → Finset ℕ)
    (wminus wplus : Bool → ℕ → ℝ) (k : ClassTest) : TestCoeffs :=
  let (t,_,d,i) := k
  if i = 0 then plonk (Aminus t) id (wminus t)
  else if i = 1 then plonk (Aplus t) id (wplus t)
  else if i = 2 then squareCoeffs (r05Cut beta tau t) X d
  else wallCoeffs (Aplus t) (top t) d (wplus t)

def classTestLen (X : ℕ) (k : ClassTest) : ℝ := stepScale X k.2.1 k.2.2.1

def classTestError (beta tau X : ℕ) (Aminus Aplus top : Bool → Finset ℕ)
    (wminus wplus : Bool → ℕ → ℝ) (k : ClassTest) (Y : ℕ) : ℝ :=
  actualTestErr X k.2.1 k.2.2.1 (classTestCoeffs beta tau X Aminus Aplus top wminus wplus k) Y

theorem classLabel_positive {beta U u : ℕ} {t : Bool} (hu : u ∈ r05Classes beta U t) :
    0 < u := by
  cases t
  · have hh : u = 1 := by simpa [r05Classes] using hu
    omega
  · apply r05_tau_label_positive
    apply (r05_mem_tauLabels beta U u).mp
    simpa [r05Classes] using hu

/-- Genuine class-table estimate, conditional on high moments of the
explicit coefficient arrays and the two sieve mean inputs. -/
theorem R37_actual_classes_one_translate (Z W X beta tau U : ℕ)
    (D Aminus Aplus top : Bool → Finset ℕ) (wm wp : Bool → ℕ → ℝ)
    (ε C Csq Cband V : Bool → ℝ) (α β ζ ν J : ℝ) (k : ℕ)
    (hBt : beta ≤ tau) (hX : 0 < X) (hβα : 3*β/2 ≤ α) (hβ : β ≤ 2/3)
    (hPow : 2 ≤ (X : ℝ)^β) (hWide : 6 < (X : ℝ)^(β/2))
    (hW : X^2 ≤ W)
    (hD : ∀ t d, d ∈ D t → Squarefree d ∧ IntervalRoughPrimes (r05Cut beta tau t) d)
    (hA0 : ∀ t a, a ∈ Aplus t → 0 < a)
    (hA : ∀ t a, a ∈ Aplus t → IntervalSmallPrimes (r05Cut beta tau t) a)
    (hTop : ∀ t r, r ∈ top t → IntervalRoughPrimes (r05Cut beta tau t) r)
    (hlo : ∀ t v, divisorTest (plonk (Aminus t) id (wm t)) v ≤
      oneIf (IntervalRoughPrimes (r05Cut beta tau t) v))
    (hhi : ∀ t v, oneIf (IntervalRoughPrimes (r05Cut beta tau t) v) ≤
      divisorTest (plonk (Aplus t) id (wp t)) v)
    (hε : ∀ t, 0 ≤ ε t) (hC : ∀ t, 0 ≤ C t) (hV : ∀ t, 0 ≤ V t)
    (hLo : ∀ t, |testMean (plonk (Aminus t) id (wm t))-V t| ≤ C t*ε t*V t)
    (hHi : ∀ t, |testMean (plonk (Aplus t) id (wp t))-V t| ≤ C t*ε t*V t)
    (hSq : ∀ t d, d ∈ D t → ((d.primeFactors.card : ℝ)+1)/(r05Cut beta tau t : ℝ) ≤ Csq t*ε t*V t)
    (hcut : ∀ t, 0 < r05Cut beta tau t)
    (hBand : ∀ t d, d ∈ D t → (∑ j ∈ topCofactors (top t) d, (1 : ℝ)/(j : ℝ)) ≤ Cband t*ε t)
    (hBudget : ∀ t u d, u ∈ r05Classes beta U t → d ∈ D t →
      stepScale X u d ^ (3/4 : ℝ) ≤ ε t*(stepScale X u d*V t))
    (hTests : ((classTestKeys beta U D).card : ℝ) ≤ (X : ℝ)^J)
    (hScale : ∀ q ∈ classTestKeys beta U D, (X : ℝ)^ζ ≤ classTestLen X q)
    (hMoment : ∀ q ∈ classTestKeys beta U D,
      (∑ y ∈ (translatedInterval Z W).toFinset,
        |classTestError beta tau X Aminus Aplus top wm wp q y| ^ (2*k)) ≤
        (W : ℝ)*(X : ℝ)^ν*(classTestLen X q)^k)
    (hLarge : 2 ≤ (X : ℝ)^(ζ*(k : ℝ)/2-J-ν)) :
    ∃ Y ∈ translatedInterval Z W,
      (∀ t u d, u ∈ r05Classes beta U t → d ∈ D t →
        |(actualClassM beta tau U X Y t u d : ℝ) - classScale X u (V t)/(d : ℝ)| ≤
          (C t + max (Csq t) 0+2)*(ε t*classScale X u (V t))/(d : ℝ) ∧
        (actualWall (top t) beta tau U X Y t u d : ℝ) ≤
          ((1+C t*ε t)*Cband t+1)*(ε t*classScale X u (V t))/(d : ℝ)) ∧
      (∀ retained : List ℕ, retained.Nodup → retained ⊆ translatedInterval Y X →
        (↑(retained.filter (retainedExceptional X ⌊(X : ℝ) ^ β⌋₊
          ⌊(X : ℝ) ^ α⌋₊)).length : ℝ) ≤ 3 * (X : ℝ) ^ (1 - β / 2)) := by
  obtain ⟨Y,hY,hErr,hExc⟩ := R37_select_translate_of_uniform_moment Z W X (classTestKeys beta U D)
    (classTestError beta tau X Aminus Aplus top wm wp) (classTestLen X) α β ζ ν J k
    hX hβα hβ hPow hWide hW hTests hScale hMoment hLarge
  refine ⟨Y,hY,?_,hExc⟩
  intro t u d hu hd
  have hd' := hD t d hd
  have hSquare := (squareTestMean_le _ X d (hcut t) (Nat.pos_of_ne_zero hd'.1.ne_zero)).trans (hSq t d hd)
  have herr (i : Fin 4) := hErr (t,u,d,i) ((mem_classTestKeys beta U D t u d i).mpr ⟨hu,hd⟩)
  apply actualClass_centers_from_tests (Aminus t) (Aplus t) (top t) (wm t) (wp t) hBt hu
    (classLabel_positive hu) hd'.1 hd'.2 (hA0 t) (hA t) (hTop t) (hlo t) (hhi t)
    (ε t) (C t) (Csq t) (Cband t) (V t) (stepScale X u d ^ (3/4 : ℝ))
    (hε t) (hC t) (hV t) (hLo t) (hHi t) hSquare (hBand t d hd) (hBudget t u d hu hd)
  · simpa [classTestError,classTestLen,classTestCoeffs] using herr 0
  · simpa [classTestError,classTestLen,classTestCoeffs] using herr 1
  · simpa [classTestError,classTestLen,classTestCoeffs] using herr 2
  · simpa [classTestError,classTestLen,classTestCoeffs] using herr 3

end GreavesFinite
#print axioms GreavesFinite.card_classTestKeys_le
#print axioms GreavesFinite.R37_actual_classes_one_translate
