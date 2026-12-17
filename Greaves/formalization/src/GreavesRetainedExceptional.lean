import GreavesInterval
import GreavesFactorList
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace GreavesFinite

open Finset
open scoped BigOperators

/-- The large-prime square obstruction on an original retained row. -/
def roughSquareExceptional (B X n : ℕ) : Bool :=
  (List.range (X + 1)).any
    (fun p => primeTest p && decide (B < p) && decide (p ^ 2 ∣ n))

/-- The smooth-prime obstruction, using the least prime power above A. -/
def smoothPowerExceptional (B A n : ℕ) : Bool :=
  (List.range (B + 1)).any
    (fun p => primeTest p && decide (p ^ (Nat.log p A + 1) ∣ n))

def retainedExceptional (X B A n : ℕ) : Bool :=
  roughSquareExceptional B X n || smoothPowerExceptional B A n

theorem roughSquareExceptional_iff {B X n : ℕ} :
    roughSquareExceptional B X n = true ↔
      ∃ p : ℕ, IsPrime p ∧ B < p ∧ p ≤ X ∧ p ^ 2 ∣ n := by
  simp only [roughSquareExceptional, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
    Bool.and_eq_true, primeTest_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hpx, ⟨hprime, hbp⟩, hdvd⟩
    exact ⟨p, hprime, hbp, hpx, hdvd⟩
  · rintro ⟨p, hprime, hbp, hpx, hdvd⟩
    exact ⟨p, hpx, ⟨hprime, hbp⟩, hdvd⟩

theorem smoothPowerExceptional_least_iff {B A n : ℕ} :
    smoothPowerExceptional B A n = true ↔
      ∃ p : ℕ, IsPrime p ∧ p ≤ B ∧ p ^ (Nat.log p A + 1) ∣ n := by
  simp only [smoothPowerExceptional, List.any_eq_true, List.mem_range, Nat.lt_succ_iff,
    Bool.and_eq_true, primeTest_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨p, hpb, hprime, hdvd⟩
    exact ⟨p, hprime, hpb, hdvd⟩
  · rintro ⟨p, hprime, hpb, hdvd⟩
    exact ⟨p, hpb, hprime, hdvd⟩

theorem smoothPowerExceptional_iff {B A n : ℕ} (hA : 0 < A) :
    smoothPowerExceptional B A n = true ↔
      ∃ p : ℕ, IsPrime p ∧ p ≤ B ∧ ∃ k : ℕ, A < p ^ k ∧ p ^ k ∣ n := by
  rw [smoothPowerExceptional_least_iff]
  constructor
  · rintro ⟨p, hp, hpb, hpd⟩
    exact ⟨p, hp, hpb, Nat.log p A + 1, Nat.lt_pow_of_log_lt hp.1 (by omega), hpd⟩
  · rintro ⟨p, hp, hpb, k, hl, hpd⟩
    have hk := (Nat.log_lt_iff_lt_pow hp.1 (Nat.ne_of_gt hA)).2 hl
    exact ⟨p, hp, hpb, Nat.dvd_trans (Nat.pow_dvd_pow p (by omega)) hpd⟩

theorem retainedExceptional_iff {X B A n : ℕ} (hA : 0 < A) :
    retainedExceptional X B A n = true ↔
      (∃ p : ℕ, IsPrime p ∧ B < p ∧ p ≤ X ∧ p ^ 2 ∣ n) ∨
      (∃ p : ℕ, IsPrime p ∧ p ≤ B ∧ ∃ k : ℕ, A < p ^ k ∧ p ^ k ∣ n) := by
  rw [retainedExceptional, Bool.or_eq_true, roughSquareExceptional_iff,
    smoothPowerExceptional_iff hA]

private theorem tally_eq_length_filter {xs : List α} {p : α → Bool} :
    tally p xs = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [tally, h, ih, Nat.add_comm]

/-- Cardinality of a modulus fibre in a genuine interval, with the precise
    floor-discrepancy conversion to real numbers. -/
theorem interval_card_filter_divisor_le (Y X d : ℕ) (hd : 0 < d) :
    (↑(((translatedInterval Y X).toFinset.filter (fun n => d ∣ n)).card) : ℝ)
      ≤ (X : ℝ) / d + 1 := by
  let rows := translatedInterval Y X
  have hnd : (rows.filter (fun n => decide (d ∣ n))).Nodup :=
    List.filter_sublist.nodup (translatedInterval_nodup Y X)
  have hcount : (rows.toFinset.filter (fun n => d ∣ n)).card =
      divisorCount rows id d := by
    simp only [divisorCount, id_eq]
    rw [tally_eq_length_filter, ← List.toFinset_card_of_nodup hnd, List.toFinset_filter]
    simp
  change (↑((rows.toFinset.filter (fun n => d ∣ n)).card) : ℝ) ≤ _
  rw [hcount, translatedInterval_modulus]
  have h := (interval_discrepancy Y X d hd).1
  have hc : (↑((Y + X)/d - Y/d) : ℝ) * (d : ℝ) ≤ (X : ℝ) + d := by
    exact_mod_cast (Nat.mul_comm d ((Y + X)/d - Y/d) ▸ (by simpa using h) :
      ((Y + X)/d - Y/d) * d ≤ X + d)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hle := (le_div_iff₀ hdR).2 hc
  simpa [add_div, div_self hdR.ne'] using hle

/-- The deterministic smooth-power bound applies to all translates, without
    any probabilistic hypothesis or estimate for the number of primes. -/
theorem smooth_exceptional_card_bound (Y X B A : ℕ) (retained : List ℕ)
    (hn : retained.Nodup) (hsub : retained ⊆ translatedInterval Y X) :
    (↑(retained.filter (smoothPowerExceptional B A)).length : ℝ) ≤
      (B : ℝ) * ((X : ℝ) / (A + 1 : ℕ) + 1) := by
  classical
  let primes := (Finset.Ioc 1 B).filter (fun p => IsPrime p)
  let fibres (p : ℕ) := (translatedInterval Y X).toFinset.filter
    (fun n => p ^ (Nat.log p A + 1) ∣ n)
  have hfilterN : (retained.filter (smoothPowerExceptional B A)).Nodup :=
    List.filter_sublist.nodup hn
  have hfSub : (retained.filter (smoothPowerExceptional B A)).toFinset ⊆
      primes.biUnion fibres := by
    intro n hn
    obtain ⟨hret, hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hn)
    obtain ⟨p, hpr, hpB, hpn⟩ := smoothPowerExceptional_least_iff.mp hb
    apply Finset.mem_biUnion.mpr
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpr.1, hpB⟩, hpr⟩,
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hsub hret), hpn⟩⟩
  have hB : primes.card ≤ B :=
    (Finset.card_filter_le (Finset.Ioc 1 B) (fun p => IsPrime p)).trans
      (by rw [Nat.card_Ioc]; omega)
  have hFibre : ∀ p ∈ primes, (↑(fibres p).card : ℝ) ≤
      (X : ℝ) / (A + 1 : ℕ) + 1 := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    have hA' : A < p ^ (Nat.log p A + 1) :=
      Nat.lt_pow_of_log_lt hpr.1 (by omega)
    have hpos : 0 < p ^ (Nat.log p A + 1) := by omega
    have h := interval_card_filter_divisor_le Y X _ hpos
    have hQA : (↑(A + 1 : ℕ) : ℝ) ≤ (↑(p ^ (Nat.log p A + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show A + 1 ≤ p ^ (Nat.log p A + 1) by omega)
    have hh := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ X by positivity)
      (show (0 : ℝ) < (↑(A + 1 : ℕ) : ℝ) by positivity) hQA
    exact h.trans (by linarith only [hh])
  have hcard : (retained.filter (smoothPowerExceptional B A)).length ≤
      ∑ p ∈ primes, (fibres p).card := by
    rw [← List.toFinset_card_of_nodup hfilterN]
    exact (Finset.card_le_card hfSub).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ p ∈ primes, (↑(fibres p).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _p ∈ primes, ((X : ℝ) / (A + 1 : ℕ) + 1) := Finset.sum_le_sum hFibre
    _ = (primes.card : ℝ) * ((X : ℝ) / (A + 1 : ℕ) + 1) := by simp [mul_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by positivity)

#print axioms roughSquareExceptional_iff
#print axioms smoothPowerExceptional_iff
#print axioms retainedExceptional_iff
#print axioms smooth_exceptional_card_bound

/-- With the R37 power cutoffs, the smooth exception bound has the required
    exponent. The assumptions are weaker than the paper's beta < alpha/10. -/
theorem smooth_exceptional_power_bound (Y X : ℕ) (α β : ℝ) (hX : 0 < X)
    (hβα : 3 * β / 2 ≤ α) (hβ : β ≤ 2 / 3)
    (retained : List ℕ) (hn : retained.Nodup) (hsub : retained ⊆ translatedInterval Y X) :
    (↑(retained.filter (smoothPowerExceptional ⌊(X : ℝ) ^ β⌋₊
      ⌊(X : ℝ) ^ α⌋₊)).length : ℝ) ≤ 2 * (X : ℝ) ^ (1 - β / 2) := by
  let x : ℝ := X
  have hx : 0 < x := by dsimp [x]; exact_mod_cast hX
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast (Nat.succ_le_of_lt hX)
  let B := ⌊x ^ β⌋₊
  let A := ⌊x ^ α⌋₊
  have hB : (B : ℝ) ≤ x ^ β := Nat.floor_le (by positivity)
  have hA' : x ^ α ≤ (A : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hA : x ^ α ≤ (↑(A + 1 : ℕ) : ℝ) := by exact_mod_cast hA'
  have hd : x / (↑(A + 1 : ℕ) : ℝ) ≤ x ^ (1 - α) := by
    rw [Real.rpow_sub hx, Real.rpow_one]
    exact div_le_div_of_nonneg_left hx.le (by positivity) hA
  have hFirst : x ^ β * x ^ (1 - α) ≤ x ^ (1 - β / 2) := by
    rw [← Real.rpow_add hx]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    linarith
  have hSecond : x ^ β ≤ x ^ (1 - β / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le hx1
    linarith
  calc
    _ ≤ (B : ℝ) * (x / (↑(A + 1 : ℕ) : ℝ) + 1) :=
      smooth_exceptional_card_bound Y X B A retained hn hsub
    _ ≤ x ^ β * (x ^ (1 - α) + 1) :=
      mul_le_mul hB (by linarith) (by positivity) (by positivity)
    _ = x ^ β * x ^ (1 - α) + x ^ β := by ring
    _ ≤ _ := by linarith

private theorem length_filter_or_le (xs : List α) (p q : α → Bool) :
    (xs.filter (fun x => p x || q x)).length ≤ (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

private theorem length_filter_le_of_nodup_subset {xs ys : List ℕ} (q : ℕ → Bool)
    (hn : xs.Nodup) (h : xs ⊆ ys) :
    (xs.filter q).length ≤ (ys.filter q).length := by
  apply List.Nodup.length_le_of_subset (List.filter_sublist.nodup hn)
  intro n hn
  obtain ⟨h₁, h₂⟩ := List.mem_filter.mp hn
  exact List.mem_filter.mpr ⟨h h₁, h₂⟩

/-- R37's retained exception bound given the chosen translate's rough-square
    estimate. The smooth contribution is entirely uniform in the translate. -/
theorem retained_exceptional_power_bound (Y X : ℕ) (α β : ℝ) (hX : 0 < X)
    (hβα : 3 * β / 2 ≤ α) (hβ : β ≤ 2 / 3)
    (retained : List ℕ) (hn : retained.Nodup) (hsub : retained ⊆ translatedInterval Y X)
    (hRough : (↑((translatedInterval Y X).filter
      (roughSquareExceptional ⌊(X : ℝ) ^ β⌋₊ X)).length : ℝ) ≤ (X : ℝ) ^ (1 - β / 2)) :
    (↑(retained.filter (retainedExceptional X ⌊(X : ℝ) ^ β⌋₊
      ⌊(X : ℝ) ^ α⌋₊)).length : ℝ) ≤ 3 * (X : ℝ) ^ (1 - β / 2) := by
  let B := ⌊(X : ℝ) ^ β⌋₊
  let A := ⌊(X : ℝ) ^ α⌋₊
  have hr : (↑(retained.filter (roughSquareExceptional B X)).length : ℝ) ≤
      (X : ℝ) ^ (1 - β / 2) := by
    apply le_trans _ hRough
    exact_mod_cast length_filter_le_of_nodup_subset (roughSquareExceptional B X) hn hsub
  have hs := smooth_exceptional_power_bound Y X α β hX hβα hβ retained hn hsub
  have ht : (↑(retained.filter (retainedExceptional X B A)).length : ℝ) ≤
      (↑(retained.filter (roughSquareExceptional B X)).length : ℝ) +
        (↑(retained.filter (smoothPowerExceptional B A)).length : ℝ) := by
    exact_mod_cast length_filter_or_le retained (roughSquareExceptional B X)
      (smoothPowerExceptional B A)
  linarith

#print axioms smooth_exceptional_power_bound
#print axioms retained_exceptional_power_bound

end GreavesFinite

#print axioms GreavesFinite.tally_eq_length_filter

#print axioms GreavesFinite.length_filter_or_le

#print axioms GreavesFinite.length_filter_le_of_nodup_subset
