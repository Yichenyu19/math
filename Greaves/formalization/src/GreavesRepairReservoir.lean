import DyadicPrime
import GreavesRepairSizedSupply

namespace GreavesFinite

open GreavesDyadic Filter

/-- A repair interval chooses actual primes, with extra size slack.  The
    square comparison holds for the floor threshold, not merely the real
    left endpoint. -/
theorem repair_prime_pool_polynomial_slack
    {a b d C : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : 1 / 2 < b)
    (hbd : b < d) (hd : d ≤ 1) (hC : 0 < C) :
    ∃ X₀ : ℝ, ∀ X : ℕ, X₀ ≤ (X : ℝ) → ∀ k : ℕ, (k : ℝ) ≤ C * (X : ℝ) ^ a →
      X ≤ ⌊(X : ℝ) ^ b⌋₊ ^ 2 ∧
        ∃ pool : List ℕ, pool.Nodup ∧ k = pool.length ∧
          ∀ p ∈ pool, IsPrime p ∧ ⌊(X : ℝ) ^ b⌋₊ < p ∧ p ≤ X ∧
            (X : ℝ) ^ b < p ∧ (p : ℝ) ≤ 2 * (X : ℝ) ^ b ∧ (p : ℝ) ≤ (X : ℝ) ^ d := by
  obtain ⟨T₀, hT₀⟩ := polynomial_scale_prime_list ha hab hC
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < b - 1 / 2 by linarith)).eventually
      (eventually_ge_atTop (2 : ℝ)))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (show 0 < d - b by linarith)).eventually
      (eventually_ge_atTop (2 : ℝ)))
  refine ⟨max T₀ (max T₁ (max T₂ 1)), ?_⟩
  intro X hX k hk
  have hX₀ := (le_max_left T₀ _).trans hX
  have htail := (le_max_right T₀ _).trans hX
  have hX₁ := (le_max_left T₁ _).trans htail
  have htail' := (le_max_right T₁ _).trans htail
  have hX₂ := (le_max_left T₂ _).trans htail'
  have hx1 : (1 : ℝ) ≤ X := (le_max_right T₂ _).trans htail'
  have hxP : 0 < (X : ℝ) := by linarith
  have hxsqrt1 : 1 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hx1
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
  let t := ⌊(X : ℝ) ^ b⌋₊
  have hbelow : 2 * (X : ℝ) ^ (1 / 2 : ℝ) ≤ (X : ℝ) ^ b := calc
    _ ≤ (X : ℝ) ^ (b - 1 / 2) * (X : ℝ) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right (hT₁ X hX₁) (by positivity)
    _ = _ := by rw [← Real.rpow_add hxP]; congr 1; ring
  have hfloor : (X : ℝ) ^ b < (t : ℝ) + 1 := Nat.lt_floor_add_one _
  have hT : (X : ℝ) ^ (1 / 2 : ℝ) ≤ (t : ℝ) := by linarith
  refine ⟨?_, ?_⟩
  · have hsq : ((X : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ (t : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hT _
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hxP.le] at hsq
    exact_mod_cast hsq
  · obtain ⟨ps, hnd, hlen, hps⟩ := hT₀ X hX₀ ((X : ℝ) ^ b) le_rfl k hk
    have hsub := List.take_sublist k ps
    have hslack : 2 * (X : ℝ) ^ b ≤ (X : ℝ) ^ d := calc
      _ ≤ (X : ℝ) ^ (d - b) * (X : ℝ) ^ b :=
        mul_le_mul_of_nonneg_right (hT₂ X hX₂) (by positivity)
      _ = _ := by rw [← Real.rpow_add hxP]; congr 1; ring
    have hback : (X : ℝ) ^ d ≤ X := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx1 hd
    refine ⟨ps.take k, List.Nodup.sublist hsub hnd,
      (List.length_take.trans (min_eq_left hlen)).symm, ?_⟩
    intro p hp
    obtain ⟨hpr, hlo, hhi⟩ := hps p (hsub.subset hp)
    have ht : t < p := by exact_mod_cast (Nat.floor_le (by positivity)).trans_lt hlo
    have hpx : p ≤ X := by exact_mod_cast hhi.trans (hslack.trans hback)
    exact ⟨⟨hpr.one_lt, hpr.eq_one_or_self_of_dvd⟩, ht, hpx, hlo, hhi, hhi.trans hslack⟩

/-- Actual repair primes for a family with the R37 exceptional-row bound.
    The budget includes exclusions, not just the required number of labels. -/
theorem repair_pool_of_exceptional_bound (κ K : ℝ) (hκ : 0 < κ) (hκsmall : κ < 1 / 5)
    (hK : 0 ≤ K) (J A : ℕ) :
    ∃ X₀ : ℝ, ∀ X : ℕ, X₀ ≤ (X : ℝ) → ∀ E : ℕ, (E : ℝ) ≤ K * (X : ℝ) ^ (1 - 5 * κ) →
      X ≤ ⌊(X : ℝ) ^ (1 - κ)⌋₊ ^ 2 ∧
        ∃ pool : List ℕ, pool.Nodup ∧ E * J + 2 * A = pool.length ∧
          ∀ p ∈ pool, IsPrime p ∧ ⌊(X : ℝ) ^ (1 - κ)⌋₊ < p ∧ p ≤ X ∧
            (X : ℝ) ^ (1 - κ) < p ∧ (p : ℝ) ≤ 2 * (X : ℝ) ^ (1 - κ) ∧
            (p : ℝ) ≤ (X : ℝ) ^ (1 - κ / 2) := by
  let C : ℝ := (J : ℝ) * K + 2 * A + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have ha : 0 ≤ 1 - 5 * κ := by linarith
  obtain ⟨T, hT⟩ := repair_prime_pool_polynomial_slack (a := 1 - 5 * κ)
    (b := 1 - κ) (d := 1 - κ / 2) ha (by linarith) (by linarith)
    (by linarith) (by linarith) hC
  refine ⟨max T 1, ?_⟩
  intro X hX E hE
  have hXT : T ≤ (X : ℝ) := (le_max_left ..).trans hX
  have hx1 : (1 : ℝ) ≤ X := (le_max_right ..).trans hX
  have hPow : (1 : ℝ) ≤ (X : ℝ) ^ (1 - 5 * κ) := by
    simpa using Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hx1 ha
  apply hT X hXT (E * J + 2 * A)
  have h₁ := mul_le_mul_of_nonneg_right hE (show 0 ≤ (J : ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hPow (show 0 ≤ 2 * (A : ℝ) by positivity)
  push_cast
  dsimp [C]
  nlinarith only [h₁, h₂, hPow]

#print axioms repair_prime_pool_polynomial_slack
#print axioms repair_pool_of_exceptional_bound

end GreavesFinite
