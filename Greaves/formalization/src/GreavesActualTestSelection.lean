import GreavesActualR37Concentration
import GreavesConcentrationBridge

namespace GreavesFinite

open Finset Filter
open scoped BigOperators

private theorem translated_shift_sum_range (f : ℕ → ℝ) {a W : ℕ} (ha : 0 < a) :
    (∑ y ∈ (translatedInterval (a-1) W).toFinset, f y) =
      ∑ j ∈ Finset.range W, f (a+j) := by
  symm
  apply Finset.sum_bij (fun j _ => a+j)
  · intro j hj
    have hj' := Finset.mem_range.mp hj
    exact List.mem_toFinset.mpr ((translatedInterval_mem (a-1) W _).mpr (by omega))
  · intro j hj k hk he
    omega
  · intro y hy
    have hm := (translatedInterval_mem (a-1) W y).mp (List.mem_toFinset.mp hy)
    refine ⟨y-a, Finset.mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

/-- A single translation in the genuine R37 polynomial search window
    passes the entire supplied finite family of actual divisor-sum tests
    as well as the retained rough-square test. Here the coefficient
    thresholds are consequences needed from the arithmetic weights; the
    theorem assumes no higher moment estimates. -/
theorem R37_actual_tests_one_translate (k L A : ℕ) (ζ J ν α β : ℝ)
    (hk : 0 < k) (hL : 0 < L) (hν : 0 < ν)
    (hA : 1 + (3*L+2)*(2*k) ≤ A)
    (hGap : J + ν < ζ * (k : ℝ) / 2)
    (hBeta : 0 < β) (hβα : 3 * β / 2 ≤ α) (hβ : β ≤ 2 / 3) :
    ∃ η T : ℝ, 0 < η ∧ ∀ X : ℕ, T ≤ (X : ℝ) → ∀ (tests : Finset τ)
      (b : τ → ℕ) (weight : τ → ℕ → ℂ), (tests.card : ℝ) ≤ (X : ℝ)^J →
      (∀ t ∈ tests, 0 < b t ∧ b t ≤ X ∧ (X : ℝ)^ζ ≤ (X : ℝ)/(b t : ℝ)) →
      (∀ t ∈ tests, ∀ r : ℕ, 0 < r → r ≤ X^L → ‖weight t r‖ ≤ (X : ℝ)^η) →
      ∃ Y ∈ Finset.Icc (X^A) (2*X^A),
        (∀ t ∈ tests, ‖actualQuotientTest (shortFourierTestValue (weight t) (X^L))
          (shortFourierZeroMode (weight t) (X^L)) X (b t) Y‖ ≤
            ((X : ℝ)/(b t : ℝ)) ^ (3/4 : ℝ)) ∧
        (∀ retained : List ℕ, retained.Nodup → retained ⊆ translatedInterval Y X →
          (↑(retained.filter (retainedExceptional X ⌊(X : ℝ)^β⌋₊
            ⌊(X : ℝ)^α⌋₊)).length : ℝ) ≤ 3*(X : ℝ)^(1 - β/2)) := by
  obtain ⟨η,T₁,hη,hMoment⟩ := R37_actual_divisor_moment_initial_window k L A ν hk hL hν hA
  obtain ⟨T₂,hT₂⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < ζ * (k : ℝ)/2-J-ν by linarith)).eventually
      (eventually_ge_atTop (2 : ℝ)))
  obtain ⟨T₃,hT₃⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hBeta).eventually (eventually_ge_atTop (2 : ℝ)))
  obtain ⟨T₄,hT₄⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < β/2 by positivity)).eventually (eventually_ge_atTop (7 : ℝ)))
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
  have ha : 0 < a := Nat.pow_pos hx
  have hA2 : 2 ≤ A := by
    have hpos : 0 < (3*L+2)*(2*k) := by positivity
    omega
  have hW : X^2 ≤ W :=
    (Nat.pow_le_pow_right hx hA2).trans (Nat.le_succ a)
  let H (t : τ) : ℝ := (X : ℝ)/(b t : ℝ)
  let err (t : τ) (Y : ℕ) : ℝ := ‖actualQuotientTest (shortFourierTestValue (weight t) (X^L))
    (shortFourierZeroMode (weight t) (X^L)) X (b t) Y‖
  have hMomentWindow : ∀ t ∈ tests, (∑ y ∈ (translatedInterval Z W).toFinset,
        |err t y| ^ (2*k)) ≤ (W : ℝ)*(X : ℝ)^ν*(H t)^k := by
    intro t ht
    rw [translated_shift_sum_range (a := a) (W := W) _ ha]
    have hh := hMoment X (b t) hx₁ (hStep t ht).1 (hStep t ht).2.1 (weight t) (hWeight t ht)
    simp only [err, abs_of_nonneg (norm_nonneg _)]
    exact hh
  obtain ⟨Y,hY,hGood,hExc⟩ := R37_select_translate_of_uniform_moment Z W X tests err H
    α β ζ ν J k hx hβα hβ (hT₃ X hx₃) (by
      have h := hT₄ X hx₄
      linarith) hW hTests (fun t ht => (hStep t ht).2.2) hMomentWindow (hT₂ X hx₂)
  have hy := (translatedInterval_mem Z W Y).mp hY
  refine ⟨Y, Finset.mem_Icc.mpr ?_, ?_, hExc⟩
  · dsimp [Z,W] at hy
    change a ≤ Y ∧ Y ≤ 2*a
    omega
  · intro t ht
    simpa only [err, abs_of_nonneg (norm_nonneg _)] using hGood t ht

#print axioms R37_actual_tests_one_translate

end GreavesFinite

#print axioms GreavesFinite.translated_shift_sum_range
