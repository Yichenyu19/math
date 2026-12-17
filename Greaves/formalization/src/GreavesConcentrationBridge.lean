import GreavesRoughSquareTail

namespace GreavesFinite

open Finset
open scoped BigOperators

/-- Shifts that simultaneously satisfy all prescribed error thresholds. -/
noncomputable def momentGood (ys : Finset σ) (tests : Finset τ)
    (err : τ → σ → ℝ) (cut : τ → ℝ) : Finset σ := by
  classical
  exact ys.filter (fun y => ∀ t ∈ tests, |err t y| ≤ cut t)

theorem mem_momentGood {ys : Finset σ} {tests : Finset τ}
    {err : τ → σ → ℝ} {cut : τ → ℝ} {y : σ} :
    y ∈ momentGood ys tests err cut ↔ y ∈ ys ∧ ∀ t ∈ tests, |err t y| ≤ cut t := by
  classical
  simp [momentGood]

/-- A finite Markov bound using an arbitrary integer moment, followed by
    a union bound. No independence or distribution assumptions are used. -/
theorem moment_assertions_union_bound (ys : Finset σ) (tests : Finset τ)
    (err : τ → σ → ℝ) (cut budget : τ → ℝ) (m : ℕ)
    (hCut : ∀ t ∈ tests, 0 < cut t)
    (hMoment : ∀ t ∈ tests,
      (∑ y ∈ ys, |err t y| ^ m) ≤ (ys.card : ℝ) * budget t * (cut t) ^ m) :
    (ys.card : ℝ) ≤ (momentGood ys tests err cut).card +
      (ys.card : ℝ) * ∑ t ∈ tests, budget t := by
  classical
  let tBad (t : τ) := ys.filter (fun y => cut t < |err t y|)
  let bad := ys.filter (fun y => ¬∀ t ∈ tests, |err t y| ≤ cut t)
  have hsub : bad ⊆ tests.biUnion tBad := by
    intro y hy
    obtain ⟨hy₁, hy₂⟩ := Finset.mem_filter.mp hy
    obtain ⟨t, ht₁, ht₂⟩ : ∃ t ∈ tests, cut t < |err t y| := by
      by_contra h
      apply hy₂
      intro t ht
      exact le_of_not_gt (fun hh => h ⟨t, ht, hh⟩)
    exact Finset.mem_biUnion.mpr ⟨t, ht₁, Finset.mem_filter.mpr ⟨hy₁, ht₂⟩⟩
  have hFor : ∀ t ∈ tests, (↑(tBad t).card : ℝ) ≤ (ys.card : ℝ) * budget t := by
    intro t ht
    have hm : 0 < (cut t) ^ m := pow_pos (hCut t ht) m
    have hmul : (↑(tBad t).card : ℝ) * (cut t) ^ m ≤
        (ys.card : ℝ) * budget t * (cut t) ^ m := calc
      _ = ∑ y ∈ tBad t, (cut t) ^ m := by simp
      _ ≤ ∑ y ∈ tBad t, |err t y| ^ m := by
        apply Finset.sum_le_sum
        intro y hy
        exact pow_le_pow_left₀ (hCut t ht).le (Finset.mem_filter.mp hy).2.le _
      _ ≤ ∑ y ∈ ys, |err t y| ^ m :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => by positivity)
      _ ≤ _ := hMoment t ht
    exact le_of_mul_le_mul_right hmul hm
  have hBad : (bad.card : ℝ) ≤ (ys.card : ℝ) * ∑ t ∈ tests, budget t := calc
    _ ≤ ∑ t ∈ tests, (↑(tBad t).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ t ∈ tests, (ys.card : ℝ) * budget t := Finset.sum_le_sum hFor
    _ = _ := by rw [Finset.mul_sum]
  have hPartition : (momentGood ys tests err cut).card + bad.card = ys.card :=
    Finset.card_filter_add_card_filter_not _
  have hPartitionR : (↑(momentGood ys tests err cut).card : ℝ) + (bad.card : ℝ) =
      (ys.card : ℝ) := by exact_mod_cast hPartition
  linarith

/-- A budget of one half leaves at least half of the shifts good. -/
theorem half_good_of_moment_budget (ys : Finset σ) (tests : Finset τ)
    (err : τ → σ → ℝ) (cut budget : τ → ℝ) (m : ℕ)
    (hCut : ∀ t ∈ tests, 0 < cut t)
    (hMoment : ∀ t ∈ tests,
      (∑ y ∈ ys, |err t y| ^ m) ≤ (ys.card : ℝ) * budget t * (cut t) ^ m)
    (hBudget : ∑ t ∈ tests, budget t ≤ 1 / 2) :
    ys.card ≤ 2 * (momentGood ys tests err cut).card := by
  have hh := moment_assertions_union_bound ys tests err cut budget m hCut hMoment
  have hbound := mul_le_mul_of_nonneg_left hBudget (show (0 : ℝ) ≤ ys.card by positivity)
  have hw : (ys.card : ℝ) ≤ 2 * ((momentGood ys tests err cut).card : ℝ) := by linarith
  exact_mod_cast hw

/-- The precise loss in the R37 normalization: the test tolerance H^(3/4)
    eats X^(-ζk/2) of the normalized moment estimate whenever H ≥ X^ζ. -/
theorem R37_moment_scale_bound {x H ζ ν : ℝ} (k : ℕ) (hx : 0 < x) (hH : x ^ ζ ≤ H) :
    x ^ ν * H^k ≤ x ^ (ν - ζ * (k : ℝ) / 2) * (H ^ (3 / 4 : ℝ))^(2*k) := by
  have hHp : 0 < H := (Real.rpow_pos_of_pos hx _).trans_le hH
  have hk : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
  have hEx : x ^ (ζ * (k : ℝ) / 2) ≤ H ^ ((k : ℝ) / 2) := by
    rw [show ζ * (k : ℝ) / 2 = ζ * ((k : ℝ) / 2) by ring, Real.rpow_mul hx.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hx.le _) hH hk
  have hh : H ^ k * H ^ ((k : ℝ) / 2) = (H ^ (3 / 4 : ℝ)) ^ (2*k) := by
    rw [← Real.rpow_natCast H k, ← Real.rpow_add hHp,
      ← Real.rpow_natCast (H ^ (3 / 4 : ℝ)) (2*k), ← Real.rpow_mul hHp.le]
    push_cast
    congr 1
    ring
  let c := ν - ζ * (k : ℝ) / 2
  have hν : x ^ ν = x ^ c * x ^ (ζ * (k : ℝ) / 2) := by
    rw [← Real.rpow_add hx]
    congr 1
    dsimp [c]
    ring
  calc
    _ = x ^ c * (H ^ k * x ^ (ζ * (k : ℝ) / 2)) := by rw [hν]; ring
    _ ≤ x ^ c * (H ^ k * H ^ ((k : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEx (by positivity)) (by positivity)
    _ = _ := by rw [hh]

/-- Uniform simultaneous concentration, conditional only on the specified
    high moment estimate for each test. One does not need to compare tests
    or assume they are independent. -/
theorem R37_half_good_of_uniform_moment (ys : Finset σ) (tests : Finset τ)
    (err : τ → σ → ℝ) (H : τ → ℝ) (x ζ ν J : ℝ) (k : ℕ)
    (hx : 0 < x) (hTests : (tests.card : ℝ) ≤ x ^ J)
    (hScale : ∀ t ∈ tests, x ^ ζ ≤ H t)
    (hMoment : ∀ t ∈ tests, (∑ y ∈ ys, |err t y| ^ (2*k)) ≤
      (ys.card : ℝ) * x ^ ν * (H t) ^ k)
    (hLarge : 2 ≤ x ^ (ζ * (k : ℝ) / 2 - J - ν)) :
    ys.card ≤ 2 * (momentGood ys tests err (fun t => H t ^ (3 / 4 : ℝ))).card := by
  let budget := x ^ (ν - ζ * (k : ℝ) / 2)
  apply half_good_of_moment_budget ys tests err (fun t => H t ^ (3 / 4 : ℝ))
    (fun _ => budget) (2*k)
  · intro t ht
    exact Real.rpow_pos_of_pos ((Real.rpow_pos_of_pos hx _).trans_le (hScale t ht)) _
  · intro t ht
    have h := R37_moment_scale_bound (ν := ν) k hx (hScale t ht)
    have hh := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ ys.card by positivity)
    exact (hMoment t ht).trans
      (by simpa only [mul_assoc, budget] using hh)
  · calc
      _ = (tests.card : ℝ) * budget := by simp
      _ ≤ x ^ J * budget := mul_le_mul_of_nonneg_right hTests (by dsimp [budget]; positivity)
      _ = 1 / x ^ (ζ * (k : ℝ) / 2 - J - ν) := by
        dsimp [budget]
        rw [← Real.rpow_add hx]
        have he : J + (ν - ζ * (k : ℝ) / 2) = -(ζ * (k : ℝ) / 2 - J - ν) := by ring
        rw [he, Real.rpow_neg hx.le, one_div]
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hLarge

#print axioms moment_assertions_union_bound
#print axioms half_good_of_moment_budget
#print axioms R37_moment_scale_bound
#print axioms R37_half_good_of_uniform_moment

/-- On the exact R37 translation window, verified per-test moment bounds
    permit choosing one shift that passes all moment tests and the
    rough-square test simultaneously. -/
theorem R37_select_translate_of_uniform_moment (Z W X : ℕ) (tests : Finset τ)
    (err : τ → ℕ → ℝ) (H : τ → ℝ) (α β ζ ν J : ℝ) (k : ℕ)
    (hX : 0 < X) (hβα : 3 * β / 2 ≤ α) (hβ : β ≤ 2 / 3)
    (hPow : 2 ≤ (X : ℝ) ^ β) (hWide : 6 < (X : ℝ) ^ (β / 2)) (hW : X^2 ≤ W)
    (hTests : (tests.card : ℝ) ≤ (X : ℝ) ^ J)
    (hScale : ∀ t ∈ tests, (X : ℝ) ^ ζ ≤ H t)
    (hMoment : ∀ t ∈ tests, (∑ y ∈ (translatedInterval Z W).toFinset,
      |err t y| ^ (2*k)) ≤ (W : ℝ) * (X : ℝ) ^ ν * (H t) ^ k)
    (hLarge : 2 ≤ (X : ℝ) ^ (ζ * (k : ℝ) / 2 - J - ν)) :
    ∃ Y ∈ translatedInterval Z W,
      (∀ t ∈ tests, |err t Y| ≤ H t ^ (3 / 4 : ℝ)) ∧
      (∀ retained : List ℕ, retained.Nodup → retained ⊆ translatedInterval Y X →
        (↑(retained.filter (retainedExceptional X ⌊(X : ℝ) ^ β⌋₊
          ⌊(X : ℝ) ^ α⌋₊)).length : ℝ) ≤ 3 * (X : ℝ) ^ (1 - β / 2)) := by
  let ys := (translatedInterval Z W).toFinset
  let good := momentGood ys tests err (fun t => H t ^ (3 / 4 : ℝ))
  have hSize : ys.card = W := by
    rw [List.toFinset_card_of_nodup (translatedInterval_nodup Z W), translatedInterval_length]
  have hHalf : W ≤ 2 * good.card := by
    rw [← hSize]
    exact R37_half_good_of_uniform_moment ys tests err H X ζ ν J k (by exact_mod_cast hX)
      hTests hScale (by simpa only [hSize] using hMoment) hLarge
  have hSub : good ⊆ ys := fun _ h => (mem_momentGood.mp h).1
  obtain ⟨Y, hY, hExc⟩ := exists_translate_bounded_retained_exceptionals Z W X α β
    hX hβα hβ hPow hWide hW good hSub hHalf
  obtain ⟨hYmem, hGood⟩ := mem_momentGood.mp hY
  exact ⟨Y, List.mem_toFinset.mp hYmem, hGood, hExc⟩

#print axioms R37_select_translate_of_uniform_moment

end GreavesFinite
