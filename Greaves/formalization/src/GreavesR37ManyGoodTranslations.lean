import GreavesActualTestSelection

namespace GreavesFinite

open Finset Filter
open scoped BigOperators

/-- Shifts failing at least one prescribed moment threshold. -/
noncomputable def momentBad (ys : Finset σ) (tests : Finset τ)
    (err : τ → σ → ℝ) (cut : τ → ℝ) : Finset σ := by
  classical
  exact ys.filter (fun y => ¬∀ t ∈ tests, |err t y| ≤ cut t)

/-- The moment input controls any specified exceptional fraction,
    not just the existence of a good shift. -/
theorem R37_uniform_moment_bad_budget (ys : Finset σ) (tests : Finset τ)
    (err : τ → σ → ℝ) (H : τ → ℝ) (x ζ ν J q : ℝ) (k : ℕ)
    (hq : 0 < q) (hx : 0 < x) (hTests : (tests.card : ℝ) ≤ x ^ J)
    (hScale : ∀ t ∈ tests, x ^ ζ ≤ H t)
    (hMoment : ∀ t ∈ tests, (∑ y ∈ ys, |err t y| ^ (2*k)) ≤
      (ys.card : ℝ) * x ^ ν * (H t) ^ k)
    (hLarge : q ≤ x ^ (ζ * (k : ℝ) / 2 - J - ν)) :
    ((momentBad ys tests err (fun t => H t ^ (3 / 4 : ℝ))).card : ℝ) ≤ (ys.card : ℝ) / q := by
  classical
  let cut (t : τ) := H t ^ (3/4 : ℝ)
  let r := x ^ (ν - ζ * (k : ℝ) / 2)
  have hCut : ∀ t ∈ tests, 0 < cut t := by
    intro t ht
    exact Real.rpow_pos_of_pos ((Real.rpow_pos_of_pos hx _).trans_le (hScale t ht)) _
  have hBudget : (∑ _t ∈ tests, r) ≤ 1 / q := calc
    _ = (tests.card : ℝ) * r := by simp
    _ ≤ x^J * r := mul_le_mul_of_nonneg_right hTests (by dsimp [r]; positivity)
    _ = 1 / x ^ (ζ * (k : ℝ) / 2 - J - ν) := by
      dsimp [r]
      rw [← Real.rpow_add hx]
      have he : J + (ν - ζ * (k : ℝ) / 2) = -(ζ * (k : ℝ) / 2 - J - ν) := by ring
      rw [he, Real.rpow_neg hx.le, one_div]
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hq hLarge
  have hM : ∀ t ∈ tests, (∑ y ∈ ys, |err t y|^(2*k)) ≤
      (ys.card : ℝ) * r * (cut t)^(2*k) := by
    intro t ht
    have hh := mul_le_mul_of_nonneg_left (R37_moment_scale_bound (ν := ν) k hx (hScale t ht))
      (show (0 : ℝ) ≤ ys.card by positivity)
    exact (hMoment t ht).trans (by simpa only [mul_assoc, r, cut] using hh)
  have hUnion := moment_assertions_union_bound ys tests err cut (fun _ => r) (2*k) hCut hM
  have hPart : (momentGood ys tests err cut).card + (momentBad ys tests err cut).card = ys.card :=
    Finset.card_filter_add_card_filter_not _
  have hPart' : ((momentGood ys tests err cut).card : ℝ) +
      ((momentBad ys tests err cut).card : ℝ) = (ys.card : ℝ) := by exact_mod_cast hPart
  have hTerm := mul_le_mul_of_nonneg_left hBudget (show (0 : ℝ) ≤ ys.card by positivity)
  change ((momentBad ys tests err cut).card : ℝ) ≤ _
  rw [mul_one_div] at hTerm
  linarith

private theorem shifted_interval_sum_eq (f : ℕ → ℝ) {a W : ℕ} (ha : 0 < a) :
    (∑ y ∈ (translatedInterval (a-1) W).toFinset, f y) =
      ∑ j ∈ Finset.range W, f (a+j) := by
  symm
  apply Finset.sum_bij (fun j _ => a+j)
  · intro j hj
    exact List.mem_toFinset.mpr ((translatedInterval_mem (a-1) W _).mpr
      (by have := Finset.mem_range.mp hj; omega))
  · intro j hj k hk he
    omega
  · intro y hy
    have hm := (translatedInterval_mem (a-1) W y).mp (List.mem_toFinset.mp hy)
    refine ⟨y-a, Finset.mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

/-- On at least half of the genuine search window, all the prescribed
    actual quotient tests pass and the retained square-exception bound
    holds. Both failure counts are controlled at one quarter, so this
    keeps the half-density required for subsequent replacements. -/
theorem R37_actual_tests_many_good_translations (k L A : ℕ) (ζ J ν α β : ℝ)
    (hk : 0 < k) (hL : 0 < L) (hν : 0 < ν)
    (hA : 1 + (3*L+2)*(2*k) ≤ A)
    (hGap : J + ν < ζ * (k : ℝ) / 2)
    (hBeta : 0 < β) (hβα : 3 * β / 2 ≤ α) (hβ : β ≤ 2 / 3) :
    ∃ η T : ℝ, 0 < η ∧ ∀ X : ℕ, T ≤ (X : ℝ) → ∀ (tests : Finset τ)
      (b : τ → ℕ) (weight : τ → ℕ → ℂ), (tests.card : ℝ) ≤ (X : ℝ)^J →
      (∀ t ∈ tests, 0 < b t ∧ b t ≤ X ∧ (X : ℝ)^ζ ≤ (X : ℝ)/(b t : ℝ)) →
      (∀ t ∈ tests, ∀ r : ℕ, 0 < r → r ≤ X^L → ‖weight t r‖ ≤ (X : ℝ)^η) →
      ∃ good : Finset ℕ, good ⊆ Finset.Icc (X^A) (2*X^A) ∧ X^A+1 ≤ 2*good.card ∧
        ∀ Y ∈ good,
        (∀ t ∈ tests, ‖actualQuotientTest (shortFourierTestValue (weight t) (X^L))
          (shortFourierZeroMode (weight t) (X^L)) X (b t) Y‖ ≤
            ((X : ℝ)/(b t : ℝ)) ^ (3/4 : ℝ)) ∧
        (∀ retained : List ℕ, retained.Nodup → retained ⊆ translatedInterval Y X →
          (↑(retained.filter (retainedExceptional X ⌊(X : ℝ)^β⌋₊
            ⌊(X : ℝ)^α⌋₊)).length : ℝ) ≤ 3*(X : ℝ)^(1 - β/2)) := by
  classical
  obtain ⟨η,T₁,hη,hMoment⟩ := R37_actual_divisor_moment_initial_window k L A ν hk hL hν hA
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
  let Z := a-1
  let W := a+1
  let Ys := (translatedInterval Z W).toFinset
  have hYC : Ys.card = W :=
    (List.toFinset_card_of_nodup (translatedInterval_nodup Z W)).trans (translatedInterval_length Z W)
  have ha : 0 < a := Nat.pow_pos hx
  have hA2 : 2 ≤ A := by
    have hpos : 0 < (3*L+2)*(2*k) := by positivity
    omega
  have hW : X^2 ≤ W := (Nat.pow_le_pow_right hx hA2).trans (Nat.le_succ a)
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
    rw [shifted_interval_sum_eq (a := a) (W := W) _ ha, hYC]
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
    have hY' := (translatedInterval_mem Z W Y).mp (List.mem_toFinset.mp (Finset.mem_filter.mp hY).1)
    apply Finset.mem_Icc.mpr
    dsimp [Z,W] at hY'
    change a ≤ Y ∧ Y ≤ 2*a
    omega
  · intro Y hY
    have hh : Y ∈ Ys ∧ TestGood Y ∧ RoughGood Y := Finset.mem_filter.mp hY
    refine ⟨?_, ?_⟩
    · intro t ht
      simpa only [err, cut, H, abs_of_nonneg (norm_nonneg _)] using hh.2.1 t ht
    · intro retained hn hsub
      exact retained_exceptional_power_bound Y X α β hx hβα hβ retained hn hsub hh.2.2

#print axioms R37_uniform_moment_bad_budget
#print axioms R37_actual_tests_many_good_translations

end GreavesFinite

#print axioms GreavesFinite.shifted_interval_sum_eq
