/-
Portions adapted from Mathlib.NumberTheory.Bertrand.
Upstream copyright (c) 2020 Patrick Stevens. All rights reserved.
Upstream authors: Patrick Stevens, Bolton Bailey.
Upstream license: Apache 2.0; see third-party/Apache-2.0.txt.
https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/Bertrand.lean

The small-prime estimates here use the split in Mathlib.NumberTheory.Bertrand
(Patrick Stevens and Bolton Bailey, Apache 2.0). Instead of assuming an empty
dyadic interval, we retain its contribution to obtain a counting estimate.
-/
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace GreavesDyadic

open Finset
open scoped BigOperators

/-- Primes strictly above `n` and at most `2n`. -/
def dyadicPrimes (n : ℕ) : Finset ℕ := (Ioc n (2 * n)).filter Nat.Prime

theorem centralBinom_le_with_dyadic_card (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3) *
      (2 * n) ^ (dyadicPrimes n).card := by
  have hn2 : 0 < 2 * n := by omega
  let lo := (Finset.range (2 * n / 3 + 1)).filter Nat.Prime
  let hi := dyadicPrimes n
  let F (p : ℕ) := p ^ n.centralBinom.factorization p
  have hlo : ∀ p ∈ lo, p ≤ 2 * n / 3 ∧ p.Prime := by
    intro p hp
    have h₁ := (Finset.mem_filter.mp hp).1
    have h₂ := (Finset.mem_filter.mp hp).2
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp h₁), h₂⟩
  have hhi : ∀ p ∈ hi, n < p ∧ p ≤ 2 * n := by
    intro p hp
    exact Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
  have hsep : Disjoint lo hi := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hm := (hlo p hp).1
    have hl := (hhi p hq).1
    omega
  have hsubset : lo ∪ hi ⊆ Finset.range (2 * n + 1) := by
    intro p hp
    apply Finset.mem_range.mpr
    rcases Finset.mem_union.mp hp with hp | hp
    · have hm := (hlo p hp).1
      omega
    · have hm := (hhi p hp).2
      omega
  have hzero : ∀ p ∈ Finset.range (2 * n + 1), p ∉ lo ∪ hi → F p = 1 := by
    intro p hp hr
    by_cases hprime : Nat.Prime p
    · have hb : p ≤ 2 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
      have hlt : 2 * n / 3 < p := by
        by_cases hs : p ≤ 2 * n / 3
        · exact False.elim (hr (Finset.mem_union_left hi
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hprime⟩)))
        · omega
      have hle : p ≤ n := by
        by_cases hs : n < p
        · exact False.elim (hr (Finset.mem_union_right lo
            (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hs, hb⟩, hprime⟩)))
        · omega
      have hvanish := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hle
        (by omega : 2 * n < 3 * p)
      simp [F, hvanish]
    · simp [F, Nat.factorization_eq_zero_of_not_prime _ hprime]
  have hfac :
      n.centralBinom = (∏ p ∈ lo, F p) * (∏ p ∈ hi, F p) := by
    rw [← Finset.prod_union hsep]
    exact n.prod_pow_factorization_centralBinom.symm.trans
      (Finset.prod_subset hsubset hzero).symm
  have hlow :
      (∏ p ∈ lo, F p) ≤ (2 * n) ^ (2 * n).sqrt * 4 ^ (2 * n / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not lo (· ≤ (2 * n).sqrt)]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod fun p _ => (?_ : F p ≤ 2 * n)).trans ?_
      · exact Nat.pow_factorization_choose_le hn2
      have hcard : (Icc 1 (2 * n).sqrt).card = (2 * n).sqrt := by simp
      rw [Finset.prod_const]
      refine pow_right_mono₀ (by omega : 1 ≤ 2 * n)
        ((Finset.card_le_card fun p hp => ?_).trans hcard.le)
      obtain ⟨hp₁, hp₂⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(hlo p hp₁).2.one_lt.le, hp₂⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
      refine (Finset.prod_le_prod fun p hp => (?_ : F p ≤ p)).trans ?_
      · have ⟨hp₁, hp₂⟩ := Finset.mem_filter.mp hp
        refine (pow_right_mono₀ (hlo p hp₁).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hp₂))
      refine Finset.prod_le_prod_of_subset_of_one_le (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (hlo p hp).2.one_lt.le
  have hhigh : (∏ p ∈ hi, F p) ≤ (2 * n) ^ hi.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod fun p _ => Nat.pow_factorization_choose_le hn2
  rw [hfac]
  exact mul_le_mul' hlow hhigh

#print axioms centralBinom_le_with_dyadic_card

open Filter Asymptotics Real

private theorem sqrt_log_eventually_le (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, sqrt x * log x ≤ ε * x := by
  have h := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).bound hε
  filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx h1
  have hx0 : 0 ≤ x := by linarith
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.log_nonneg h1),
    Real.norm_of_nonneg (Real.sqrt_nonneg x)] at hx
  calc
    sqrt x * log x ≤ sqrt x * (ε * sqrt x) :=
      mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)
    _ = ε * sqrt x ^ 2 := by ring
    _ = ε * x := by rw [Real.sq_sqrt hx0]

/-- A quantitative dyadic lower bound without an imported prime number theorem. -/
theorem dyadic_count_log_lower :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      Real.log 4 / 6 * (n : ℝ) ≤ (dyadicPrimes n).card * Real.log (2 * (n : ℝ)) := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  obtain ⟨B, hB⟩ := eventually_atTop.mp
    (sqrt_log_eventually_le (Real.log 4 / 48) (by positivity))
  obtain ⟨N, hN⟩ := exists_nat_ge B
  refine ⟨max N 4, ?_⟩
  intro n hn
  have hNn : N ≤ n := (le_max_left ..).trans hn
  have hn4 : 4 ≤ n := (le_max_right ..).trans hn
  have hn2 : 2 < n := by omega
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnP : 0 < (n : ℝ) := by linarith
  let x : ℝ := 2 * (n : ℝ)
  have hx : (↑(2 * n : ℕ) : ℝ) = x := by simp [x]
  have hx1 : 1 ≤ x := by dsimp [x]; linarith
  have hxP : 0 < x := by linarith
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hsqrt1 : 1 ≤ Real.sqrt x := by
    simpa using Real.sqrt_le_sqrt hx1
  have hslow : Real.sqrt x * Real.log x ≤ Real.log 4 / 48 * x := by
    have hBN : B ≤ (n : ℝ) := hN.trans (by exact_mod_cast hNn)
    exact hB _ (by dsimp [x]; linarith)
  have hlogsmall : Real.log n ≤ Real.sqrt x * Real.log x := by
    have hxge : (n : ℝ) ≤ x := by dsimp [x]; linarith
    refine (Real.log_le_log hnP hxge).trans ?_
    simpa using mul_le_mul_of_nonneg_right hsqrt1 hlogx
  have hsqrtsmall : (↑(2 * n).sqrt : ℝ) * Real.log x ≤ Real.sqrt x * Real.log x := by
    apply mul_le_mul_of_nonneg_right _ hlogx
    rw [← hx]
    exact Real.nat_sqrt_le_real_sqrt
  have hb1 : 0 < (n.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos n
  have upper : (n.centralBinom : ℝ) ≤
      x ^ (2 * n).sqrt * 4 ^ (2 * n / 3 : ℕ) * x ^ (dyadicPrimes n).card := by
    rw [← hx]
    exact_mod_cast centralBinom_le_with_dyadic_card n hn2
  have hu := Real.log_le_log hb1 upper
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hu
  have lower : (4 : ℝ) ^ n ≤ (n : ℝ) * (n.centralBinom : ℝ) := by
    exact_mod_cast (Nat.four_pow_lt_mul_centralBinom n hn4).le
  have hl := Real.log_le_log (by positivity) lower
  rw [Real.log_pow, Real.log_mul hnP.ne' hb1.ne'] at hl
  have hfloor : (2 * n / 3 : ℕ) * 3 ≤ 2 * n := Nat.div_mul_le_self ..
  have hfloorR : (↑(2 * n / 3 : ℕ) : ℝ) * 3 ≤ 2 * (n : ℝ) := by exact_mod_cast hfloor
  have hfloorL := mul_le_mul_of_nonneg_right hfloorR h4.le
  change _ ≤ _ * Real.log x
  change Real.sqrt x * Real.log x ≤ Real.log 4 / 48 * (2 * (n : ℝ)) at hslow
  have hnn : 0 ≤ (n : ℝ) * Real.log 4 := by positivity
  linarith only [hl, hu, hlogsmall, hsqrtsmall, hslow, hfloorL, hnn]

#print axioms dyadic_count_log_lower

/-- Actual duplicate-free prime lists in real dyadic intervals.  Rounding
    the left endpoint down does not sacrifice any guarantee of membership. -/
theorem real_interval_prime_list_of_budget :
    ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) ≤ x → ∀ k : ℕ,
      (k : ℝ) * Real.log (2 * x) ≤ Real.log 4 / 6 * (x - 1) →
      ∃ ps : List ℕ, ps.Nodup ∧ k ≤ ps.length ∧
        ∀ p ∈ ps, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x := by
  obtain ⟨N, hN⟩ := dyadic_count_log_lower
  refine ⟨max 1 N, ?_⟩
  intro x hx k hk
  let n := ⌊x⌋₊
  have hfloor : max 1 N ≤ n := Nat.le_floor hx
  have hn1 : 1 ≤ n := (le_max_left ..).trans hfloor
  have hnN : N ≤ n := (le_max_right ..).trans hfloor
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hx0 : 0 ≤ x := by
    have hx1 : (1 : ℝ) ≤ (max 1 N : ℕ) := by exact_mod_cast (le_max_left 1 N)
    linarith
  have hnx : (n : ℝ) ≤ x := Nat.floor_le hx0
  have hxn : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hlogP : 0 < Real.log (2 * (n : ℝ)) := Real.log_pos (by linarith)
  have hc0 : 0 ≤ Real.log 4 / 6 := by positivity
  have hlogLe : Real.log (2 * (n : ℝ)) ≤ Real.log (2 * x) :=
    Real.log_le_log (by linarith) (by linarith)
  have hmul : (k : ℝ) * Real.log (2 * (n : ℝ)) ≤
      (dyadicPrimes n).card * Real.log (2 * (n : ℝ)) := calc
    _ ≤ (k : ℝ) * Real.log (2 * x) := mul_le_mul_of_nonneg_left hlogLe (by positivity)
    _ ≤ Real.log 4 / 6 * (x - 1) := hk
    _ ≤ Real.log 4 / 6 * (n : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hc0
    _ ≤ _ := hN n hnN
  have hkSize : k ≤ (dyadicPrimes n).card := by
    exact_mod_cast le_of_mul_le_mul_right hmul hlogP
  refine ⟨(dyadicPrimes n).toList, Finset.nodup_toList _, by simpa using hkSize, ?_⟩
  intro p hp
  have ⟨hpI, hpPrime⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
  have ⟨hl, hh⟩ := Finset.mem_Ioc.mp hpI
  have hl' : (n : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hl
  have hh' : (p : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hh
  exact ⟨hpPrime, hxn.trans_le hl', by linarith⟩

/-- Every dyadic interval at large real `x` has more than any specified
    constant times `x^(1-ε)` primes, for each fixed positive `ε`. -/
theorem real_interval_prime_list_of_exponent {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) :
    ∃ T : ℝ, ∀ x ≥ T, ∀ k : ℕ, (k : ℝ) ≤ C * x ^ (1 - ε) →
      ∃ ps : List ℕ, ps.Nodup ∧ k ≤ ps.length ∧
        ∀ p ∈ ps, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x := by
  obtain ⟨N, hN⟩ := real_interval_prime_list_of_budget
  have h4 : 0 < Real.log 4 := by positivity
  let D := Real.log 4 / (24 * C)
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((isLittleO_log_rpow_atTop hε).bound hD)
  refine ⟨max (max T N) 2, ?_⟩
  intro x hx k hk
  have hxN : (N : ℝ) ≤ x := ((le_max_right T (N : ℝ)).trans (le_max_left ..)).trans hx
  have hxT : T ≤ x := ((le_max_left T (N : ℝ)).trans (le_max_left ..)).trans hx
  have hx2 : (2 : ℝ) ≤ x := (le_max_right ..).trans hx
  have hxP : 0 < x := by linarith
  have hlog : Real.log x ≤ D * x ^ ε := by
    have hh := hT x hxT
    rwa [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
      Real.norm_of_nonneg (Real.rpow_nonneg hxP.le _)] at hh
  have hlog2 : Real.log (2 * x) ≤ 2 * D * x ^ ε := by
    have hle := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx2
    rw [Real.log_mul two_ne_zero hxP.ne']
    linarith
  have hlog0 : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  apply hN x hxN k
  calc
    (k : ℝ) * Real.log (2 * x) ≤ (C * x ^ (1 - ε)) * Real.log (2 * x) :=
      mul_le_mul_of_nonneg_right hk hlog0
    _ ≤ (C * x ^ (1 - ε)) * (2 * D * x ^ ε) :=
      mul_le_mul_of_nonneg_left hlog2 (by positivity)
    _ = Real.log 4 / 12 * x := by
      have hp : x ^ (1 - ε) * x ^ ε = x := by rw [← Real.rpow_add hxP]; simp
      calc
        _ = C * (2 * D) * (x ^ (1 - ε) * x ^ ε) := by ring
        _ = _ := by rw [hp]; dsimp [D]; field_simp; ring
    _ ≤ Real.log 4 / 6 * (x - 1) := by nlinarith

#print axioms real_interval_prime_list_of_budget
#print axioms real_interval_prime_list_of_exponent

/-- A larger polynomial scale supplies any fixed lower polynomial amount.
    This covers repair-prime pools and final-prime pools once the respective
    row-count and interval-location estimates are available. -/
theorem polynomial_scale_prime_list {a b C : ℝ} (ha : 0 ≤ a) (hab : a < b) (hC : 0 < C) :
    ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ y : ℝ, X ^ b ≤ y → ∀ k : ℕ, (k : ℝ) ≤ C * X ^ a →
      ∃ ps : List ℕ, ps.Nodup ∧ k ≤ ps.length ∧
        ∀ p ∈ ps, p.Prime ∧ y < (p : ℝ) ∧ (p : ℝ) ≤ 2 * y := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  let ε := (b - a) / (2 * b)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hexp : b * (1 - ε) = (a + b) / 2 := by
    dsimp [ε]
    field_simp
    ring
  have he : a ≤ b * (1 - ε) := by rw [hexp]; linarith
  have he0 : 0 ≤ 1 - ε := by
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg hb hn
    linarith
  obtain ⟨T, hT⟩ := real_interval_prime_list_of_exponent hε hC
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop hb).eventually (eventually_ge_atTop T))
  refine ⟨max 1 X₀, ?_⟩
  intro X hX y hy k hk
  have hXX₀ : X₀ ≤ X := (le_max_right ..).trans hX
  have hX1 : 1 ≤ X := (le_max_left ..).trans hX
  have hXnonneg : 0 ≤ X := by linarith
  have hY : T ≤ y := (hX₀ X hXX₀).trans hy
  apply hT y hY k
  refine hk.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  calc
    X ^ a ≤ X ^ (b * (1 - ε)) := Real.rpow_le_rpow_of_exponent_le hX1 he
    _ = (X ^ b) ^ (1 - ε) := Real.rpow_mul hXnonneg _ _
    _ ≤ y ^ (1 - ε) := Real.rpow_le_rpow (by positivity) hy he0

/-- The first-stage common-pool interval is already large enough for
    a linear demand, even though its left endpoint is only `X log² X`. -/
theorem log_sq_scale_prime_list {C : ℝ} (hC : 0 < C) :
    ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ k : ℕ, (k : ℝ) ≤ C * X →
      ∃ ps : List ℕ, ps.Nodup ∧ ps.length = k ∧
        ∀ p ∈ ps, p.Prime ∧ X * Real.log X ^ 2 < (p : ℝ) ∧
          (p : ℝ) ≤ 2 * (X * Real.log X ^ 2) := by
  obtain ⟨N, hN⟩ := real_interval_prime_list_of_budget
  have h4 : 0 < Real.log 4 := by positivity
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 (48 * C / Real.log 4))))
  refine ⟨max (max T N) 2, ?_⟩
  intro X hX k hk
  have hxN : (N : ℝ) ≤ X := ((le_max_right T (N : ℝ)).trans (le_max_left ..)).trans hX
  have hxT : T ≤ X := ((le_max_left T (N : ℝ)).trans (le_max_left ..)).trans hX
  have hx2 : (2 : ℝ) ≤ X := (le_max_right ..).trans hX
  have hxP : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := (le_max_left ..).trans (hT X hxT)
  have hLbig : 48 * C / Real.log 4 ≤ Real.log X :=
    (le_max_right ..).trans (hT X hxT)
  have hLlo : 48 * C ≤ Real.log X * Real.log 4 := (div_le_iff₀ h4).mp hLbig
  have hLhi : Real.log X ≤ X := (Real.log_le_sub_one_of_pos hxP).trans (by linarith)
  let y := X * Real.log X ^ 2
  have hyX : X ≤ y := by
    change X ≤ X * Real.log X ^ 2
    nlinarith [mul_nonneg hxP.le (mul_nonneg (by linarith : 0 ≤ Real.log X - 1)
      (by linarith : 0 ≤ Real.log X + 1))]
  have hy2 : 2 ≤ y := hx2.trans hyX
  have hyPos : 0 < y := by linarith
  have hyLog : Real.log (2 * y) ≤ 4 * Real.log X := by
    have hlog2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hx2
    have hloglog : Real.log (Real.log X) ≤ Real.log X :=
      Real.log_le_log (by linarith) hLhi
    dsimp [y]
    rw [Real.log_mul two_ne_zero (by positivity), Real.log_mul hxP.ne' (by positivity),
      Real.log_pow]
    norm_num
    linarith
  have hkLog : (k : ℝ) * Real.log (2 * y) ≤ Real.log 4 / 6 * (y - 1) := calc
    (k : ℝ) * Real.log (2 * y) ≤ (C * X) * Real.log (2 * y) :=
      mul_le_mul_of_nonneg_right hk (Real.log_nonneg (by linarith))
    _ ≤ (C * X) * (4 * Real.log X) := mul_le_mul_of_nonneg_left hyLog (by positivity)
    _ ≤ Real.log 4 / 12 * y := by
      have hmul := mul_le_mul_of_nonneg_right hLlo
        (show 0 ≤ X * Real.log X by positivity)
      dsimp [y]
      nlinarith only [hmul]
    _ ≤ Real.log 4 / 6 * (y - 1) := by nlinarith
  obtain ⟨ps, hnd, hlen, hm⟩ := hN y (hxN.trans hyX) k hkLog
  have hsub := List.take_sublist k ps
  exact ⟨ps.take k, List.Nodup.sublist hsub hnd,
    List.length_take.trans (min_eq_left hlen), fun p hp => hm p (hsub.subset hp)⟩

#print axioms polynomial_scale_prime_list
#print axioms log_sq_scale_prime_list

/-- The small extra exponent needed to use a genuinely polynomial reservoir. -/
noncomputable def stageEta (δ : ℝ) (R : ℕ) : ℝ := δ / (8 * ((R : ℝ) + 1))

/-- Multiplicative bound for an actual list of chosen prefix primes; no
    primality is needed for this purely numerical part of the proof. -/
theorem polynomial_prefix_product_bound {X η : ℝ} (hX : 1 ≤ X)
    (hTwo : 2 ≤ X ^ η) (ps : List ℕ)
    (hLabels : ∀ p ∈ ps, (p : ℝ) ≤ 2 * X ^ (1 + η)) :
    (ps.prod : ℝ) ≤ X ^ ((ps.length : ℝ) * (1 + 2 * η)) := by
  have hxP : 0 < X := by linarith
  have hp : ∀ p ∈ ps, (p : ℝ) ≤ X ^ (1 + 2 * η) := by
    intro p hm
    calc
      _ ≤ 2 * X ^ (1 + η) := hLabels p hm
      _ ≤ X ^ η * X ^ (1 + η) := mul_le_mul_of_nonneg_right hTwo (by positivity)
      _ = _ := by rw [← Real.rpow_add hxP]; congr 1; ring
  clear hLabels
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hpp := hp p (by simp)
    have ht : ∀ q ∈ ps, (q : ℝ) ≤ X ^ (1 + 2 * η) := by
      intro q hq
      exact hp q (by simp [hq])
    simp only [List.prod_cons, Nat.cast_mul, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_mul, one_mul, add_comm, Real.rpow_add hxP]
    exact mul_le_mul hpp (ih ht) (by positivity) (by positivity)

/-- Uniform lower bound for the last dyadic interval.  The estimate allows
    taking the integer floor of the target upper endpoint. -/
theorem final_endpoint_ge_of_polynomial_prefix
    {R w : ℕ} {X δ s m Z U : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hX : 1 ≤ X)
    (hXfour : 4 ≤ X ^ (δ / 4)) (hR : 1 ≤ R)
    (hm : 0 < m) (hZ : 0 < Z) (hms : m ≤ X ^ s)
    (hs : s + 4 ≤ R) (hH : s + 1 + 2 * δ ≤ w)
    (hprefix : Z ≤ X ^ ((max 1 (R - w) : ℕ) * (1 + 2 * stageEta δ R)))
    (hU : X ^ ((R : ℝ) - δ) / 2 ≤ U) :
    X ^ (1 + δ / 2) ≤ U / (2 * (m * Z)) := by
  let j := max 1 (R - w)
  have hxP : 0 < X := by linarith
  have hj : j ≤ R := max_le hR (Nat.sub_le ..)
  have hjR : (j : ℝ) ≤ R := by exact_mod_cast hj
  have hjS : s + (j : ℝ) ≤ R - 1 - 2 * δ := by
    by_cases hw : w ≤ R
    · have hsub : ((R - w : ℕ) : ℝ) = (R : ℝ) - (w : ℝ) := Nat.cast_sub hw
      by_cases h1 : 1 ≤ R - w
      · change s + ((max 1 (R - w) : ℕ) : ℝ) ≤ _
        rw [max_eq_right h1, hsub]
        linarith
      · have h1' : R - w ≤ 1 := by omega
        change s + ((max 1 (R - w) : ℕ) : ℝ) ≤ _
        rw [max_eq_left h1']
        push_cast
        linarith
    · have hw' : R - w ≤ 1 := by omega
      change s + ((max 1 (R - w) : ℕ) : ℝ) ≤ _
      rw [max_eq_left hw']
      push_cast
      linarith
  have hEta0 : 0 ≤ stageEta δ R := by unfold stageEta; positivity
  have hExtra : 2 * stageEta δ R * (j : ℝ) ≤ δ / 4 := calc
    _ ≤ 2 * stageEta δ R * ((R : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by unfold stageEta; field_simp; ring
  have hExp : s + (j : ℝ) * (1 + 2 * stageEta δ R) ≤ R - 1 - 7 * δ / 4 := by
    linarith
  have hMZ : m * Z ≤ X ^ ((R : ℝ) - 1 - 7 * δ / 4) := calc
    _ ≤ X ^ s * X ^ ((j : ℝ) * (1 + 2 * stageEta δ R)) :=
      mul_le_mul hms hprefix (by positivity) (by positivity)
    _ = X ^ (s + (j : ℝ) * (1 + 2 * stageEta δ R)) := by rw [Real.rpow_add hxP]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX hExp
  apply (le_div_iff₀ (by positivity)).2
  calc
    X ^ (1 + δ / 2) * (2 * (m * Z)) ≤
        X ^ (1 + δ / 2) * (2 * X ^ ((R : ℝ) - 1 - 7 * δ / 4)) := by gcongr
    _ = 2 * X ^ ((R : ℝ) - 5 * δ / 4) := by
      calc
        _ = 2 * (X ^ (1 + δ / 2) * X ^ ((R : ℝ) - 1 - 7 * δ / 4)) := by ring
        _ = _ := by rw [← Real.rpow_add hxP]; congr 2; ring
    _ ≤ X ^ ((R : ℝ) - δ) / 2 := by
      have he : X ^ ((R : ℝ) - δ) =
          X ^ ((R : ℝ) - 5 * δ / 4) * X ^ (δ / 4) := by
        rw [← Real.rpow_add hxP]; congr 1; ring
      rw [he, le_div_iff₀ (by norm_num)]
      have hh := mul_le_mul_of_nonneg_left hXfour
        (Real.rpow_nonneg hxP.le ((R : ℝ) - 5 * δ / 4))
      nlinarith only [hh]
    _ ≤ U := hU

#print axioms polynomial_prefix_product_bound
#print axioms final_endpoint_ge_of_polynomial_prefix

end GreavesDyadic

#print axioms GreavesDyadic.sqrt_log_eventually_le
