import GreavesRetainedExceptional

namespace GreavesFinite

open Finset
open scoped BigOperators

/-- Bound the reciprocal-square tail by a telescoping sum over all integers. -/
theorem interval_reciprocal_square_sum_le {B X : ℕ} (hB : 0 < B) :
    ∑ p ∈ Finset.Ioc B X, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (B : ℝ) := by
  by_cases hBX : B ≤ X
  · have hh : ∑ p ∈ Finset.Ioc B X, (1 : ℝ) / (p : ℝ)^2 ≤
        1 / (B : ℝ) - 1 / (X : ℝ) := by
      induction X, hBX using Nat.le_induction with
      | base => simp
      | succ X hBX ih =>
        rw [Finset.sum_Ioc_succ_top hBX, Nat.cast_add, Nat.cast_one]
        have hx : (0 : ℝ) < X := by exact_mod_cast hB.trans_le hBX
        have hstep : (1 : ℝ) / ((X : ℝ) + 1) ^ 2 ≤
            1 / (X : ℝ) - 1 / ((X : ℝ) + 1) := by
          have hx' : (X : ℝ) + 1 > 0 := by linarith
          field_simp
          nlinarith
        linarith
    exact hh.trans (by linarith [show (0 : ℝ) ≤ 1 / (X : ℝ) by positivity])
  · have he : Finset.Ioc B X = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [he, Finset.sum_empty]
    positivity

/-- The offset-union bound in one translate: count all (offset, prime)
    incidences, thereby allowing duplicate witnesses for a bad row. -/
theorem rough_square_count_le_incidence (Y X B : ℕ) :
    (↑((translatedInterval Y X).filter (roughSquareExceptional B X)).length : ℝ) ≤
      ∑ p ∈ ((Finset.Ioc B X).filter (fun p => primeTest p = true)),
        ∑ i ∈ Finset.range X, if p^2 ∣ Y + i + 1 then (1 : ℝ) else 0 := by
  let Q := (Finset.Ioc B X).filter (fun p => primeTest p = true)
  let f (p : ℕ) := (Finset.range X).filter (fun i => p^2 ∣ Y + i + 1)
  let off := (List.range X).filter (fun i => roughSquareExceptional B X (Y + i + 1))
  have hLength : ((translatedInterval Y X).filter (roughSquareExceptional B X)).length =
      off.length := by
    simp only [translatedInterval, List.filter_map, List.length_map, off, Function.comp_def]
  have hNodup : off.Nodup := List.filter_sublist.nodup List.nodup_range
  have hs : off.toFinset ⊆ Q.biUnion f := by
    intro i hi
    obtain ⟨hxi, hBad⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
    obtain ⟨p, hPrime, hgt, hle, hdvd⟩ := roughSquareExceptional_iff.mp hBad
    exact Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hle⟩,
        (primeTest_eq_true_iff p).2 hPrime⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (List.mem_range.mp hxi), hdvd⟩⟩
  have hC : off.length ≤ ∑ p ∈ Q, (f p).card := by
    rw [← List.toFinset_card_of_nodup hNodup]
    exact (Finset.card_le_card hs).trans Finset.card_biUnion_le
  rw [hLength]
  change (off.length : ℝ) ≤ ∑ p ∈ Q, _
  simp only [Finset.sum_boole]
  exact_mod_cast hC

/-- Translation of a fixed offset preserves the elementary interval bound
    on multiples. -/
theorem shift_incidence_sum_le (Z H i d : ℕ) (hd : 0 < d) :
    (∑ Y ∈ (translatedInterval Z H).toFinset,
      if d ∣ Y + i then (1 : ℝ) else 0) ≤ (H : ℝ) / d + 1 := by
  rw [Finset.sum_boole]
  let U := (translatedInterval (Z + i) H).toFinset.filter (fun n => d ∣ n)
  have hC : ((translatedInterval Z H).toFinset.filter (fun y => d ∣ y + i)).card ≤ U.card := by
    apply Finset.card_le_card_of_injOn (fun y => y + i)
    · intro y hy
      change y ∈ (translatedInterval Z H).toFinset.filter (fun y => d ∣ y + i) at hy
      change y + i ∈ U
      obtain ⟨hIn, hDiv⟩ := Finset.mem_filter.mp hy
      have hᵧ := (translatedInterval_mem Z H y).mp (List.mem_toFinset.mp hIn)
      exact Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr ((translatedInterval_mem (Z + i) H _).mpr (by omega)), hDiv⟩
    · intro a ha b hb he
      change a + i = b + i at he
      omega
  exact (by exact_mod_cast hC : (_ : ℝ) ≤ (U.card : ℝ)).trans
    (interval_card_filter_divisor_le (Z + i) H d hd)

/-- Over any H consecutive translates, the total rough-square exceptional
    count is at most X(H/B + X). The second term pays for incomplete periods. -/
theorem rough_square_translate_sum_bound (Z H X B : ℕ) (hB : 0 < B) :
    ∑ Y ∈ (translatedInterval Z H).toFinset,
      (↑((translatedInterval Y X).filter (roughSquareExceptional B X)).length : ℝ)
      ≤ (X : ℝ) * ((H : ℝ) / B + X) := by
  let Ys := (translatedInterval Z H).toFinset
  let P := (Finset.Ioc B X).filter (fun p => primeTest p = true)
  have hpCard : P.card ≤ X :=
    (Finset.card_filter_le ..).trans (by rw [Nat.card_Ioc]; omega)
  have hRecip : (∑ p ∈ P, (1 : ℝ) / (p : ℝ)^2) ≤ 1 / (B : ℝ) := by
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => by positivity)).trans
      (interval_reciprocal_square_sum_le hB)
  have hs : ∀ p ∈ P,
      (∑ Y ∈ Ys, ∑ i ∈ Finset.range X, if p^2 ∣ Y + i + 1 then (1 : ℝ) else 0) ≤
        (X : ℝ) * ((H : ℝ) / (p : ℝ)^2 + 1) := by
    intro p hp
    have hpNat := ((Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1)
    have hp2 : 0 < p^2 := Nat.pow_pos (hB.trans hpNat)
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _i ∈ Finset.range X, ((H : ℝ) / (p : ℝ)^2 + 1) := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [Nat.add_assoc, Nat.cast_pow] using
          shift_incidence_sum_le Z H (i + 1) (p ^ 2) hp2
      _ = _ := by simp [mul_add]
  calc
    _ ≤ ∑ Y ∈ Ys, ∑ p ∈ P, ∑ i ∈ Finset.range X, if p^2 ∣ Y + i + 1 then (1 : ℝ) else 0 :=
      Finset.sum_le_sum (fun Y _ => rough_square_count_le_incidence Y X B)
    _ = ∑ p ∈ P, ∑ Y ∈ Ys, ∑ i ∈ Finset.range X, if p^2 ∣ Y + i + 1 then (1 : ℝ) else 0 :=
      Finset.sum_comm
    _ ≤ ∑ p ∈ P, (X : ℝ) * ((H : ℝ) / (p : ℝ)^2 + 1) := Finset.sum_le_sum hs
    _ = (X : ℝ) * ((H : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ)^2) + P.card) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
      have hsum : (∑ p ∈ P, (H : ℝ) / (p : ℝ)^2) =
          (H : ℝ) * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)^2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p hp => (mul_one_div ..).symm)
      simp [hsum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hH := mul_le_mul_of_nonneg_left hRecip (show (0 : ℝ) ≤ H by positivity)
      exact add_le_add (by simpa only [mul_one_div] using hH) (by exact_mod_cast hpCard)

/-- A finite counting form of Markov's inequality for the square test. -/
theorem rough_square_large_translate_bound (Z H X B : ℕ) (hB : 0 < B) (W : ℝ) :
    (↑(((translatedInterval Z H).toFinset.filter (fun Y =>
      W < (↑((translatedInterval Y X).filter (roughSquareExceptional B X)).length : ℝ))).card) : ℝ)
      * W ≤ (X : ℝ) * ((H : ℝ) / B + X) := by
  let Ys := (translatedInterval Z H).toFinset
  let f (Y : ℕ) : ℝ := ((translatedInterval Y X).filter (roughSquareExceptional B X)).length
  let bad := Ys.filter (fun Y => W < f Y)
  change (bad.card : ℝ) * W ≤ _
  calc
    _ = ∑ Y ∈ bad, W := by simp
    _ ≤ ∑ Y ∈ bad, f Y := Finset.sum_le_sum (fun Y hy => (Finset.mem_filter.mp hy).2.le)
    _ ≤ ∑ Y ∈ Ys, f Y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      (fun _ _ _ => by positivity)
    _ ≤ _ := rough_square_translate_sum_bound Z H X B hB

#print axioms interval_reciprocal_square_sum_le
#print axioms rough_square_count_le_incidence
#print axioms rough_square_translate_sum_bound
#print axioms rough_square_large_translate_bound

/-- For the exact R37 square threshold, at most a `3X^(-β/2)` fraction
    of translations are bad once the translation window has length ≥ X².
    This controls the square test without imposing any separate
    independence condition or claiming the other tests have been proved. -/
theorem rough_square_R37_bad_fraction (Z H X : ℕ) (β : ℝ)
    (hX : 0 < X) (hβ : β ≤ 1) (hPow : 2 ≤ (X : ℝ) ^ β) (hH : X^2 ≤ H) :
    (↑(((translatedInterval Z H).toFinset.filter (fun Y =>
      (X : ℝ) ^ (1 - β / 2) <
      (↑((translatedInterval Y X).filter
        (roughSquareExceptional ⌊(X : ℝ) ^ β⌋₊ X)).length : ℝ))).card) : ℝ) *
      (X : ℝ) ^ (β / 2) ≤ 3 * (H : ℝ) := by
  let x : ℝ := X
  let B := ⌊x ^ β⌋₊
  have hx : 0 < x := by dsimp [x]; exact_mod_cast hX
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (Nat.succ_le_of_lt hX)
  have hb₁ : x ^ β < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb₂ : x ^ β / 2 ≤ (B : ℝ) := by
    change 2 ≤ x ^ β at hPow
    linarith
  have hBpos : (0 : ℝ) < B := by linarith [show 2 ≤ x ^ β from hPow]
  have hB : 0 < B := by exact_mod_cast hBpos
  let W := x ^ (1 - β / 2)
  let bad := ((translatedInterval Z H).toFinset.filter (fun Y =>
    W < (↑((translatedInterval Y X).filter (roughSquareExceptional B X)).length : ℝ)))
  have hMark : (bad.card : ℝ) * W ≤ x * ((H : ℝ) / B + x) :=
    rough_square_large_translate_bound Z H X B hB W
  let z := x ^ (1 - β)
  have hz0 : 0 < z := by dsimp [z]; positivity
  have hz1 : 1 ≤ z := by
    dsimp [z]
    simpa using Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : (0 : ℝ) ≤ 1 - β)
  have hW : W = x ^ (β / 2) * z := by
    dsimp [W, z]
    rw [← Real.rpow_add hx]
    congr 1
    ring
  have hH' : x ^ 2 ≤ (H : ℝ) := by dsimp [x]; exact_mod_cast hH
  have hdiv : (H : ℝ) / B ≤ (H : ℝ) / (x ^ β / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hb₂
  have hzEq : z = x / x ^ β := by dsimp [z]; rw [Real.rpow_sub hx, Real.rpow_one]
  have hmain : x * ((H : ℝ) / B) ≤ 2 * H * z := calc
    _ ≤ x * ((H : ℝ) / (x ^ β / 2)) := mul_le_mul_of_nonneg_left hdiv hx.le
    _ = _ := by rw [hzEq]; field_simp
  have hsmall : x * x ≤ (H : ℝ) * z := calc
    _ = x^2 := by ring
    _ ≤ H := hH'
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hz1 (show (0 : ℝ) ≤ H by positivity)
  change (bad.card : ℝ) * x ^ (β / 2) ≤ 3 * (H : ℝ)
  have hfinish : (bad.card : ℝ) * x ^ (β / 2) * z ≤ 3 * (H : ℝ) * z := by
    rw [hW, mul_add, ← mul_assoc] at hMark
    linarith only [hMark, hmain, hsmall]
  exact le_of_mul_le_mul_right hfinish hz0

#print axioms rough_square_R37_bad_fraction

/-- A pre-existing set of good translations intersects the square test as
    soon as it outnumbers the bad-square set. There is no independence
    hypothesis, so this can be combined with any other concentration proof. -/
theorem exists_square_clean_translate_of_good_count (Z H X : ℕ) (β : ℝ)
    (hX : 0 < X) (hβ : β ≤ 1) (hPow : 2 ≤ (X : ℝ) ^ β) (hH : X^2 ≤ H)
    (good : Finset ℕ) (hgsub : good ⊆ (translatedInterval Z H).toFinset)
    (hgood : 3 * (H : ℝ) < (good.card : ℝ) * (X : ℝ) ^ (β / 2)) :
    ∃ Y ∈ good, (↑((translatedInterval Y X).filter
      (roughSquareExceptional ⌊(X : ℝ) ^ β⌋₊ X)).length : ℝ) ≤ (X : ℝ) ^ (1 - β / 2) := by
  classical
  let bad := ((translatedInterval Z H).toFinset.filter (fun Y =>
    (X : ℝ) ^ (1 - β / 2) <
      (↑((translatedInterval Y X).filter
        (roughSquareExceptional ⌊(X : ℝ) ^ β⌋₊ X)).length : ℝ)))
  have hbad : (bad.card : ℝ) * (X : ℝ) ^ (β / 2) ≤ 3 * (H : ℝ) :=
    rough_square_R37_bad_fraction Z H X β hX hβ hPow hH
  have hCard : bad.card < good.card := by
    have hXP : (0 : ℝ) < X := by exact_mod_cast hX
    have hpowP := Real.rpow_pos_of_pos hXP (β / 2)
    exact_mod_cast lt_of_mul_lt_mul_right (hbad.trans_lt hgood) hpowP.le
  obtain ⟨Y, hY, hYn⟩ := Finset.exists_mem_notMem_of_card_lt_card hCard
  refine ⟨Y, hY, le_of_not_gt ?_⟩
  exact fun h => hYn (Finset.mem_filter.mpr ⟨hgsub hY, h⟩)

/-- Once at least half the translates pass other tests, retain one that
    simultaneously has the R37 bound for every list of retained rows. -/
theorem exists_translate_bounded_retained_exceptionals (Z H X : ℕ) (α β : ℝ)
    (hX : 0 < X) (hβα : 3 * β / 2 ≤ α) (hβ : β ≤ 2 / 3)
    (hPow : 2 ≤ (X : ℝ) ^ β) (hWide : 6 < (X : ℝ) ^ (β / 2)) (hH : X^2 ≤ H)
    (good : Finset ℕ) (hgsub : good ⊆ (translatedInterval Z H).toFinset)
    (hgood : H ≤ 2 * good.card) :
    ∃ Y ∈ good, ∀ retained : List ℕ, retained.Nodup → retained ⊆ translatedInterval Y X →
      (↑(retained.filter (retainedExceptional X ⌊(X : ℝ) ^ β⌋₊
        ⌊(X : ℝ) ^ α⌋₊)).length : ℝ) ≤ 3 * (X : ℝ) ^ (1 - β / 2) := by
  have hHp : 0 < H := (Nat.pow_pos hX).trans_le hH
  have hCardP : (0 : ℝ) < good.card := by exact_mod_cast (show 0 < good.card by omega)
  have hCard : 3 * (H : ℝ) < (good.card : ℝ) * (X : ℝ) ^ (β / 2) := by
    have hCast : (H : ℝ) ≤ 2 * (good.card : ℝ) := by exact_mod_cast hgood
    have hh := mul_lt_mul_of_pos_right hWide hCardP
    linarith
  obtain ⟨Y, hY, hClean⟩ := exists_square_clean_translate_of_good_count Z H X β hX
    (by linarith) hPow hH good hgsub hCard
  exact ⟨Y, hY, fun retained hr hs =>
    retained_exceptional_power_bound Y X α β hX hβα hβ retained hr hs hClean⟩

#print axioms exists_square_clean_translate_of_good_count
#print axioms exists_translate_bounded_retained_exceptionals

end GreavesFinite
