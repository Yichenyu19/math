import GreavesR37ManyGoodTranslations

namespace GreavesFinite

open Finset Filter
open scoped BigOperators

theorem translatedInterval_power_window_Ioc (X A : ℕ) :
    (translatedInterval (X^A) (X^A)).toFinset = Finset.Ioc (X^A) (2*X^A) := by
  ext Y
  rw [List.mem_toFinset, translatedInterval_mem, Finset.mem_Ioc]
  omega

private theorem shiftedIoc_window_sum (f : ℕ → ℝ) (Z W : ℕ) :
    (∑ y ∈ (translatedInterval Z W).toFinset, f y) =
      ∑ j ∈ Finset.range W, f (Z+1+j) := by
  symm
  apply Finset.sum_bij (fun j _ => Z+1+j)
  · intro j hj
    exact List.mem_toFinset.mpr ((translatedInterval_mem Z W _).mpr
      (by have := Finset.mem_range.mp hj; omega))
  · intro j hj k hk he
    omega
  · intro y hy
    have hm := (translatedInterval_mem Z W y).mp (List.mem_toFinset.mp hy)
    refine ⟨y-(Z+1), Finset.mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

/-- Actual normalized moment on the half-open search window
    (X^A,2X^A], of exactly X^A shifts. -/
theorem R37_actual_divisor_moment_Ioc_window (k L A : ℕ) (ν : ℝ)
    (hk : 0 < k) (hL : 0 < L) (hν : 0 < ν)
    (hA : 1 + (3*L+2)*(2*k) ≤ A) :
    ∃ η T : ℝ, 0 < η ∧ ∀ X b : ℕ, T ≤ (X : ℝ) → 0 < b → b ≤ X →
      ∀ weight : ℕ → ℂ,
      (∀ r : ℕ, 0 < r → r ≤ X^L → ‖weight r‖ ≤ (X : ℝ)^η) →
      (∑ Y ∈ Finset.range (X^A),
        ‖actualQuotientTest (shortFourierTestValue weight (X^L))
          (shortFourierZeroMode weight (X^L)) X b (X^A+1+Y)‖^(2*k)) ≤
        (↑(X^A : ℕ) : ℝ) * (X : ℝ)^ν * ((X : ℝ)/(b : ℝ))^k := by
  obtain ⟨δ,T₁,hδ,hMom⟩ := R37_quotient_moment_subpower k L A ν hk hL hν hA
  obtain ⟨T₂,hPoint⟩ := R37_one_point_and_mean_subpower L (A+2) δ hδ
  let η := δ/4
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η, max T₁ (max T₂ 2), hη, ?_⟩
  intro X b hX hb hbX weight hWeight
  have hX₁ := (le_max_left T₁ _).trans hX
  have hTail := (le_max_right T₁ _).trans hX
  have hX₂ := (le_max_left T₂ _).trans hTail
  have hX2R : (2 : ℝ) ≤ X := (le_max_right T₂ _).trans hTail
  have hX2 : 2 ≤ X := by exact_mod_cast hX2R
  have hA1 : 1 ≤ A := by omega
  have hXA : X ≤ X^A := by simpa using Nat.pow_le_pow_right (by omega : 0 < X) hA1
  have hXA1 : 1 ≤ X^A := Nat.pow_pos (by omega)
  have hLB : (X : ℝ)^η ≤ (X : ℝ)^δ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [η]; linarith)
  apply hMom X b (X^A+1) (X^A) hX₁ hb hbX le_rfl weight ((X : ℝ)^η) ((X : ℝ)^δ)
    (by positivity) hLB (by positivity) le_rfl hWeight
  intro Y hY
  let n := (X^A+1+Y)/b + X/b + 1
  have hn : 0 < n := Nat.succ_pos _
  have hYX : Y+1 ≤ X^A := Finset.mem_range.mp hY
  have hnA : n ≤ X^(A+2) := calc
    _ ≤ X^A+1+Y + X + 1 := by
      dsimp [n]
      have h₁ := Nat.div_le_self (X^A+1+Y) b
      have h₂ := Nat.div_le_self X b
      omega
    _ ≤ 4 * X^A := by omega
    _ ≤ _ := by
      rw [pow_add, mul_comm 4]
      apply Nat.mul_le_mul_left
      nlinarith
  exact hPoint X n hX₂ hn hnA weight hWeight

/-- At least half of the exact half-open replacement window passes all
    specified tests and the rough-square bound, without dropping an endpoint. -/
theorem R37_actual_tests_many_good_Ioc (k L A : ℕ) (ζ J ν α β : ℝ)
    (hk : 0 < k) (hL : 0 < L) (hν : 0 < ν)
    (hA : 1 + (3*L+2)*(2*k) ≤ A)
    (hGap : J + ν < ζ * (k : ℝ) / 2)
    (hBeta : 0 < β) (hβα : 3 * β / 2 ≤ α) (hβ : β ≤ 2 / 3) :
    ∃ η T : ℝ, 0 < η ∧ ∀ X : ℕ, T ≤ (X : ℝ) → ∀ (tests : Finset τ)
      (b : τ → ℕ) (weight : τ → ℕ → ℂ), (tests.card : ℝ) ≤ (X : ℝ)^J →
      (∀ t ∈ tests, 0 < b t ∧ b t ≤ X ∧ (X : ℝ)^ζ ≤ (X : ℝ)/(b t : ℝ)) →
      (∀ t ∈ tests, ∀ r : ℕ, 0 < r → r ≤ X^L → ‖weight t r‖ ≤ (X : ℝ)^η) →
      ∃ good : Finset ℕ, good ⊆ (translatedInterval (X^A) (X^A)).toFinset ∧ X^A ≤ 2*good.card ∧
        ∀ Y ∈ good,
        (∀ t ∈ tests, ‖actualQuotientTest (shortFourierTestValue (weight t) (X^L))
          (shortFourierZeroMode (weight t) (X^L)) X (b t) Y‖ ≤
            ((X : ℝ)/(b t : ℝ)) ^ (3/4 : ℝ)) ∧
        (∀ retained : List ℕ, retained.Nodup → retained ⊆ translatedInterval Y X →
          (↑(retained.filter (retainedExceptional X ⌊(X : ℝ)^β⌋₊
            ⌊(X : ℝ)^α⌋₊)).length : ℝ) ≤ 3*(X : ℝ)^(1 - β/2)) := by
  classical
  obtain ⟨η,T₁,hη,hMoment⟩ := R37_actual_divisor_moment_Ioc_window k L A ν hk hL hν hA
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < ζ * (k : ℝ)/2-J-ν by linarith)).eventually
      (eventually_ge_atTop (4 : ℝ)))
  obtain ⟨T₃,hT₃⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hBeta).eventually (eventually_ge_atTop (2 : ℝ)))
  obtain ⟨T₄,hT₄⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < β/2 by positivity)).eventually (eventually_ge_atTop (12 : ℝ)))
  refine ⟨η,max T₁ (max T₂ (max T₃ (max T₄ 1))),hη,?_⟩
  intro X hX tests b weight hTests hStep hWeight
  have hx₁ := (le_max_left T₁ _).trans hX
  have hTail₁ := (le_max_right T₁ _).trans hX
  have hx₂ := (le_max_left T₂ _).trans hTail₁
  have hTail₂ := (le_max_right T₂ _).trans hTail₁
  have hx₃ := (le_max_left T₃ _).trans hTail₂
  have hTail₃ := (le_max_right T₃ _).trans hTail₂
  have hx₄ := (le_max_left T₄ _).trans hTail₃
  have hx1 : (1 : ℝ) ≤ X := (le_max_right T₄ _).trans hTail₃
  have hxP : (0 : ℝ) < X := by linarith
  have hx : 0 < X := by exact_mod_cast hxP
  let a := X^A
  let Z := a
  let W := a
  let Ys := (translatedInterval Z W).toFinset
  have hYC : Ys.card = W :=
    (List.toFinset_card_of_nodup (translatedInterval_nodup Z W)).trans (translatedInterval_length Z W)
  have hA2 : 2 ≤ A := by
    have hpos : 0 < (3*L+2)*(2*k) := by positivity
    omega
  have hW : X^2 ≤ W := Nat.pow_le_pow_right hx hA2
  let H (t : τ) : ℝ := (X : ℝ)/(b t : ℝ)
  let cut (t : τ) := H t ^ (3/4 : ℝ)
  let err (t : τ) (Y : ℕ) : ℝ := ‖actualQuotientTest (shortFourierTestValue (weight t) (X^L))
    (shortFourierZeroMode (weight t) (X^L)) X (b t) Y‖
  let TestGood (Y : ℕ) := ∀ t ∈ tests, |err t Y| ≤ cut t
  let nRough (Y : ℕ) := ((translatedInterval Y X).filter
    (roughSquareExceptional ⌊(X : ℝ)^β⌋₊ X)).length
  let RoughGood (Y : ℕ) := (nRough Y : ℝ) ≤ (X : ℝ) ^ (1 - β/2)
  let badT := momentBad Ys tests err cut
  let badR := Ys.filter (fun Y => ¬RoughGood Y)
  let good := Ys.filter (fun Y => TestGood Y ∧ RoughGood Y)
  let bad := Ys.filter (fun Y => ¬(TestGood Y ∧ RoughGood Y))
  have hMomentWindow : ∀ t ∈ tests, (∑ y ∈ Ys,
        |err t y| ^ (2*k)) ≤ (Ys.card : ℝ)*(X : ℝ)^ν*(H t)^k := by
    intro t ht
    change (∑ y ∈ (translatedInterval Z W).toFinset, |err t y| ^ (2*k)) ≤ _
    rw [shiftedIoc_window_sum _ Z W, hYC]
    simp only [err, abs_of_nonneg (norm_nonneg _)]
    exact hMoment X (b t) hx₁ (hStep t ht).1 (hStep t ht).2.1 (weight t) (hWeight t ht)
  have hBT : (badT.card : ℝ) ≤ (W : ℝ)/4 := by
    have hh := R37_uniform_moment_bad_budget Ys tests err H X ζ ν J 4 k (by norm_num) hxP
      hTests (fun t ht => (hStep t ht).2.2) hMomentWindow (hT₂ X hx₂)
    simpa [badT, cut, hYC] using hh
  have hBR : (badR.card : ℝ) ≤ (W : ℝ)/4 := by
    have hh := rough_square_R37_bad_fraction Z W X β hx (by linarith) (hT₃ X hx₃) hW
    have hh' : (badR.card : ℝ) * (X : ℝ)^(β/2) ≤ 3 * (W : ℝ) := by
      simpa only [badR, Ys, RoughGood, nRough, not_le] using hh
    have hWide : (12 : ℝ) ≤ (X : ℝ)^(β/2) := hT₄ X hx₄
    have h := mul_le_mul_of_nonneg_left hWide (show (0 : ℝ) ≤ badR.card by positivity)
    linarith
  have hBadSub : bad ⊆ badT ∪ badR := by
    intro y hy
    have hMem := Finset.mem_filter.mp hy
    by_cases hT : TestGood y
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hMem.1, fun hR => hMem.2 ⟨hT,hR⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hMem.1,hT⟩)
  have hBadCard : bad.card ≤ badT.card + badR.card :=
    (Finset.card_le_card hBadSub).trans (Finset.card_union_le _ _)
  have hPart : good.card + bad.card = W :=
    (Finset.card_filter_add_card_filter_not (fun Y => TestGood Y ∧ RoughGood Y)).trans hYC
  have hHalf : W ≤ 2*good.card := by
    have hbR : (bad.card : ℝ) ≤ (badT.card : ℝ)+(badR.card : ℝ) := by exact_mod_cast hBadCard
    have hpR : (good.card : ℝ)+(bad.card : ℝ) = (W : ℝ) := by exact_mod_cast hPart
    have hh : (W : ℝ) ≤ 2*(good.card : ℝ) := by linarith
    exact_mod_cast hh
  refine ⟨good, ?_, hHalf, ?_⟩
  · intro Y hY
    exact (Finset.mem_filter.mp hY).1
  · intro Y hY
    have hh : Y ∈ Ys ∧ TestGood Y ∧ RoughGood Y := Finset.mem_filter.mp hY
    refine ⟨?_, ?_⟩
    · intro t ht
      simpa only [err, cut, H, abs_of_nonneg (norm_nonneg _)] using hh.2.1 t ht
    · intro retained hn hsub
      exact retained_exceptional_power_bound Y X α β hx hβα hβ retained hn hsub hh.2.2


#print axioms translatedInterval_power_window_Ioc
#print axioms R37_actual_divisor_moment_Ioc_window
#print axioms R37_actual_tests_many_good_Ioc

end GreavesFinite

#print axioms GreavesFinite.shiftedIoc_window_sum
