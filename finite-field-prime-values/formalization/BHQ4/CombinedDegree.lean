import CP20.Divisors
import CP20.Opening
import CP20.Corners
import CP20.Monics
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise symmetric folding and the combined-degree identity

This module proves two unconditional algebraic identities over an arbitrary field `K`
(in particular over any finite field `K`):

1. **Pointwise symmetric folding (`CP20-Q4` eq. (2), `symmetric_folding_pointwise`)**:
   For any squarefree monic polynomial `Y ∈ K[X]` of even degree `2 * n` (`n ≥ 1`),
   reusing `CP20.Divisor.B`, `CP20.Divisor.opening`, `CP20.Divisor.B_total`, and
   `CP20.Divisor.B_complement`:
   ```
   2 * n * (if Irreducible Y then 1 else 0)
     = ∑ d ∈ Finset.Icc 1 n, d * (B Y (n - d) - μ(Y) * B Y (n - d))
     = (1 - μ(Y)) * ∑ d ∈ Finset.Icc 1 n, d * B Y (n - d).
   ```

2. **Combined-degree identity (`03-Roadmap §1`, `combined_degree_identity`)**:
   For any `k` nonconstant monic polynomials `Y₁, …, Yₖ ∈ K[X]` and any shift `b`,
   setting `D_i(z) = ∏_{P ∈ primes (Y i)} (1 - z^(deg P))` and
   `∏ i, D_i(z) = ∑ j, C_j z^j`, with `Λ_sf(Y) = -D_Y'(1)` (which equals
   `CP20.Divisor.mangoldt Y`):
   ```
   ∏ i, Λ_sf(Y i) = (1 / k!) * ∑ j, (b - j)^k * C_j.
   ```
-/

noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid

namespace BHQ4

/-! ## Section 1: Pointwise symmetric folding (`CP20-Q4` eq. (2)) -/

section SymmetricFolding

variable {K : Type} [Field K]

/-- For a squarefree monic polynomial of positive degree, `CP20.Divisor.mangoldt Y`
equals `Y.natDegree` if `Y` is irreducible, and `0` otherwise. -/
theorem mangoldt_eq_of_squarefree {Y : K[X]} (hY : Y.Monic) (hsq : Squarefree Y)
    (hn : 0 < Y.natDegree) :
    CP20.Divisor.mangoldt Y = if Irreducible Y then Y.natDegree else 0 := by
  unfold CP20.Divisor.mangoldt
  by_cases hI : Irreducible Y
  · have hsing : CP20.Divisor.primes Y = {Y} :=
      (CP20.Divisor.singleton_primes_iff hY).mpr ⟨hI, hY, 1, one_ne_zero, (pow_one Y).symm⟩
    simp [hI, hsing, CP20.Divisor.weight]
  · have hne1 : (CP20.Divisor.primes Y).card ≠ 1 := by
      intro hcard
      obtain ⟨P, hP⟩ := Finset.card_eq_one.mp hcard
      obtain ⟨hP_irr, hP_mon, m, hm_ne, rfl⟩ := (CP20.Divisor.singleton_primes_iff hY).mp hP
      have hm1 : m = 1 := by
        by_contra hm_ne1
        have hm2 : 2 ≤ m := by omega
        have hdvd : P * P ∣ P ^ m := by
          rw [← pow_two]
          exact pow_dvd_pow P hm2
        exact hP_irr.not_isUnit (hsq P hdvd)
      subst hm1
      rw [pow_one] at hI
      exact hI hP_irr
    simp [hI, hne1]

/-- Integer opening identity derived directly from `CP20.Divisor.opening`. -/
theorem mangoldt_eq_sum_B {Y : K[X]} (hY : Y.Monic) (hn : 0 < Y.natDegree) :
    (CP20.Divisor.mangoldt Y : ℤ) =
      ∑ j ∈ Finset.range (Y.natDegree + 1),
        ((Y.natDegree : ℤ) - (j : ℤ)) * CP20.Divisor.B Y j := by
  have hop := CP20.Divisor.opening hY hn
  have hN0 : (Y.natDegree : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hq : (CP20.Divisor.mangoldt Y : ℚ) =
      ∑ j ∈ Finset.range (Y.natDegree + 1),
        ((Y.natDegree : ℚ) - (j : ℚ)) * (CP20.Divisor.B Y j : ℚ) := by
    have hmul := congrArg (fun x : ℚ => x * (Y.natDegree : ℚ)) hop
    rw [div_mul_cancel₀ _ hN0, Finset.sum_mul] at hmul
    rw [hmul]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp [hN0]
  exact_mod_cast hq

/-- **Pointwise symmetric folding identity (`CP20-Q4`, eq. (2)):**
For any squarefree monic polynomial `Y ∈ K[X]` of even degree `2 * n` (`n ≥ 1`),
`2 * n * 1_{Irreducible Y} = ∑_{d=1}^n d * (B Y (n - d) - μ(Y) * B Y (n - d))`. -/
theorem symmetric_folding_pointwise {Y : K[X]} {n : ℕ}
    (hY : Y.Monic) (hsq : Squarefree Y) (hdeg : Y.natDegree = 2 * n) (hn : 1 ≤ n) :
    (2 * (n : ℤ)) * (if Irreducible Y then (1 : ℤ) else 0) =
      ∑ d ∈ Finset.Icc 1 n,
        (d : ℤ) * (CP20.Divisor.B Y (n - d) - CP20.mobius Y * CP20.Divisor.B Y (n - d)) := by
  have hpos : 0 < Y.natDegree := by omega
  have hL : (2 * (n : ℤ)) * (if Irreducible Y then (1 : ℤ) else 0) =
      (CP20.Divisor.mangoldt Y : ℤ) := by
    rw [mangoldt_eq_of_squarefree hY hsq hpos, hdeg]
    split_ifs <;> push_cast <;> ring
  rw [hL, mangoldt_eq_sum_B hY hpos, hdeg]
  have htot : ∑ j ∈ Finset.range (2 * n + 1), CP20.Divisor.B Y j = 0 := by
    simpa [hdeg] using CP20.Divisor.B_total hY hpos
  have hshift :
      ∑ j ∈ Finset.range (2 * n + 1), ((2 * n : ℕ) - (j : ℤ)) * CP20.Divisor.B Y j =
        ∑ j ∈ Finset.range (2 * n + 1), ((n : ℤ) - (j : ℤ)) * CP20.Divisor.B Y j := by
    have hsub :
        (∑ j ∈ Finset.range (2 * n + 1), ((2 * n : ℕ) - (j : ℤ)) * CP20.Divisor.B Y j) -
        (∑ j ∈ Finset.range (2 * n + 1), ((n : ℤ) - (j : ℤ)) * CP20.Divisor.B Y j) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.range (2 * n + 1),
          ((2 * n : ℕ) - (j : ℤ)) * CP20.Divisor.B Y j -
            ((n : ℤ) - (j : ℤ)) * CP20.Divisor.B Y j = (n : ℤ) * CP20.Divisor.B Y j := by
        intro j _
        push_cast
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, htot, mul_zero]
    linarith
  rw [hshift]
  -- Split `range (2 * n + 1)` into `range n`, `{n}`, and `Icc (n + 1) (2 * n)`.
  have hsplit1 :
      ∑ j ∈ Finset.range (2 * n + 1), ((n : ℤ) - (j : ℤ)) * CP20.Divisor.B Y j =
        (∑ j ∈ Finset.range (n + 1), ((n : ℤ) - (j : ℤ)) * CP20.Divisor.B Y j) +
        (∑ d ∈ Finset.range n, ((n : ℤ) - ((n + 1 + d : ℕ) : ℤ)) * CP20.Divisor.B Y (n + 1 + d)) := by
    rw [show 2 * n + 1 = (n + 1) + n by omega, Finset.sum_range_add]
  rw [hsplit1, Finset.sum_range_succ]
  have hmid : ((n : ℤ) - (n : ℤ)) * CP20.Divisor.B Y n = 0 := by ring
  rw [hmid, add_zero]
  -- Reindex lower sum `j ∈ range n` by `d = n - j ∈ Icc 1 n`.
  have hlow :
      ∑ j ∈ Finset.range n, ((n : ℤ) - (j : ℤ)) * CP20.Divisor.B Y j =
        ∑ d ∈ Finset.Icc 1 n, (d : ℤ) * CP20.Divisor.B Y (n - d) := by
    refine Finset.sum_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_range] at hj₁ hj₂
      omega
    · intro d hd
      rw [Finset.mem_Icc] at hd
      exact ⟨n - d, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [show n - (n - j) = j by omega, Nat.cast_sub (le_of_lt hj)]
  -- Reindex upper sum `k ∈ range n` by `d = k + 1 ∈ Icc 1 n` and apply `B_complement`.
  have hhigh :
      ∑ k ∈ Finset.range n,
          ((n : ℤ) - ((n + 1 + k : ℕ) : ℤ)) * CP20.Divisor.B Y (n + 1 + k) =
        ∑ d ∈ Finset.Icc 1 n,
          -((d : ℤ) * (CP20.mobius Y * CP20.Divisor.B Y (n - d))) := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_range] at hk
      rw [Finset.mem_Icc]
      omega
    · intro k₁ _ k₂ _ heq
      omega
    · intro d hd
      rw [Finset.mem_Icc] at hd
      exact ⟨d - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      rw [Finset.mem_range] at hk
      have hcomp := CP20.Divisor.B_complement hY hsq (t := n - (k + 1)) (by omega)
      rw [hdeg, show 2 * n - (n - (k + 1)) = n + 1 + k by omega] at hcomp
      rw [hcomp]
      push_cast
      ring
  rw [hlow, hhigh, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => by ring

/-- Factored form of `symmetric_folding_pointwise`. -/
theorem symmetric_folding_pointwise_factored {Y : K[X]} {n : ℕ}
    (hY : Y.Monic) (hsq : Squarefree Y) (hdeg : Y.natDegree = 2 * n) (hn : 1 ≤ n) :
    (2 * (n : ℤ)) * (if Irreducible Y then (1 : ℤ) else 0) =
      (1 - CP20.mobius Y) * ∑ d ∈ Finset.Icc 1 n, (d : ℤ) * CP20.Divisor.B Y (n - d) := by
  rw [symmetric_folding_pointwise hY hsq hdeg hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => by ring

end SymmetricFolding

/-! ## Section 2: Combined-degree identity (`03-Roadmap §1`) -/

section EulerOperator

variable {R : Type*} [CommRing R]

/-- The Euler differential operator `θ(P) = X * P'` on `R[X]`. -/
def eulerOp (P : R[X]) : R[X] :=
  X * P.derivative

theorem eulerOp_add (P Q : R[X]) : eulerOp (P + Q) = eulerOp P + eulerOp Q := by
  simp [eulerOp, mul_add]

theorem eulerOp_smul (c : R) (P : R[X]) : eulerOp (c • P) = c • eulerOp P := by
  simp [eulerOp]

theorem eulerOp_mul (P Q : R[X]) : eulerOp (P * Q) = eulerOp P * Q + P * eulerOp Q := by
  unfold eulerOp
  rw [derivative_mul]
  ring

theorem eulerOp_coeff (P : R[X]) (j : ℕ) :
    (eulerOp P).coeff j = (j : R) * P.coeff j := by
  unfold eulerOp
  cases j with
  | zero => simp
  | succ m =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast
    ring

theorem eulerOp_iter_coeff (P : R[X]) (r j : ℕ) :
    (eulerOp^[r] P).coeff j = (j : R) ^ r * P.coeff j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', eulerOp_coeff, ih, pow_succ', mul_assoc]

theorem eulerOp_iter_eval_one (P : R[X]) (r : ℕ) {s : Finset ℕ} (hs : P.support ⊆ s) :
    (eulerOp^[r] P).eval 1 = ∑ j ∈ s, (j : R) ^ r * P.coeff j := by
  have hsupp : (eulerOp^[r] P).support ⊆ s := by
    intro j hj
    apply hs
    rw [mem_support_iff] at hj ⊢
    rw [eulerOp_iter_coeff] at hj
    intro h0
    rw [h0, mul_zero] at hj
    exact hj rfl
  rw [eval_eq_sum_range' (n := (s.sup id) + 1) ?_]
  · have hs_sub : s ⊆ Finset.range (s.sup id + 1) := by
      intro j hj
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
    rw [← Finset.sum_subset hs_sub]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one, eulerOp_iter_coeff]
    · intro j _ hj
      have hj' : j ∉ (eulerOp^[r] P).support := fun h => hj (hsupp h)
      rw [notMem_support_iff.mp hj', zero_mul]
  · by_cases hzero : eulerOp^[r] P = 0
    · rw [hzero, natDegree_zero]; omega
    · have hmem : (eulerOp^[r] P).natDegree ∈ s :=
        hsupp (mem_support_iff.mpr (leadingCoeff_ne_zero.mpr hzero))
      exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hmem)

/-- Leibniz rule for iterated Euler operator `θ^r(P * Q)`. -/
theorem eulerOp_iter_mul (P Q : R[X]) (r : ℕ) :
    eulerOp^[r] (P * Q) =
      ∑ s ∈ Finset.range (r + 1),
        (Nat.choose r s : R) • (eulerOp^[s] P * eulerOp^[r - s] Q) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    have hmap_sum : ∀ (t : Finset ℕ) (f : ℕ → R[X]),
        eulerOp (∑ i ∈ t, f i) = ∑ i ∈ t, eulerOp (f i) := by
      intro t f
      induction t using Finset.induction_on with
      | empty => simp [eulerOp]
      | insert a t ha ih_t =>
        rw [Finset.sum_insert ha, eulerOp_add, ih_t, Finset.sum_insert ha]
    rw [hmap_sum]
    have hstep :
        ∑ s ∈ Finset.range (r + 1),
            eulerOp ((Nat.choose r s : R) • (eulerOp^[s] P * eulerOp^[r - s] Q)) =
          (∑ s ∈ Finset.range (r + 1),
            (Nat.choose r s : R) • (eulerOp^[s + 1] P * eulerOp^[r - s] Q)) +
          (∑ s ∈ Finset.range (r + 1),
            (Nat.choose r s : R) • (eulerOp^[s] P * eulerOp^[r - s + 1] Q)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [eulerOp_smul, eulerOp_mul, smul_add,
        Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [hstep]
    -- Realign the two sums over `range (r + 2)` via Pascal's identity.
    have hsum1 :
        ∑ s ∈ Finset.range (r + 1),
            (Nat.choose r s : R) • (eulerOp^[s + 1] P * eulerOp^[r - s] Q) =
          ∑ s ∈ Finset.range (r + 2),
            if s = 0 then (0 : R[X])
            else (Nat.choose r (s - 1) : R) • (eulerOp^[s] P * eulerOp^[r + 1 - s] Q) := by
      symm
      rw [Finset.sum_range_succ']
      rw [ite_eq_left rfl, add_zero]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [ite_eq_right (Nat.succ_ne_zero s), Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub]
    have hsum2 :
        ∑ s ∈ Finset.range (r + 1),
            (Nat.choose r s : R) • (eulerOp^[s] P * eulerOp^[r - s + 1] Q) =
          ∑ s ∈ Finset.range (r + 2),
            if s = r + 1 then (0 : R[X])
            else (Nat.choose r s : R) • (eulerOp^[s] P * eulerOp^[r + 1 - s] Q) := by
      symm
      rw [Finset.sum_range_succ]
      rw [ite_eq_left rfl, add_zero]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      have hne : s ≠ r + 1 := by omega
      rw [ite_eq_right hne, show r + 1 - s = r - s + 1 by omega]
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    by_cases hs0 : s = 0
    · subst hs0
      rw [ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero r).symm, zero_add]
      simp [Nat.choose_zero_right]
    · by_cases hsr : s = r + 1
      · subst hsr
        rw [ite_eq_right (Nat.succ_ne_zero r), ite_eq_left rfl, add_zero, Nat.add_sub_cancel]
        simp [Nat.choose_self]
      · rw [ite_eq_right hs0, ite_eq_right hsr, ← add_smul]
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
        rw [Nat.succ_sub_one, Nat.choose_succ_succ, Nat.cast_add]

/-- Core vanishing + top-order evaluation for `θ^r (∏ i, F i)` at `z = 1`
whenever every `F i` vanishes at `1`. -/
theorem eulerOp_iter_prod_eval_one :
    ∀ (k : ℕ) (F : Fin k → R[X]), (∀ i, (F i).eval 1 = 0) →
      (∀ r < k, (eulerOp^[r] (∏ i, F i)).eval 1 = 0) ∧
      (eulerOp^[k] (∏ i, F i)).eval 1 = (k.factorial : R) * ∏ i, (F i).derivative.eval 1
  | 0, F, _ => by
    constructor
    · intro r hr; omega
    · simp
  | k + 1, F, h0 => by
    have ih := eulerOp_iter_prod_eval_one k (fun i => F i.castSucc) (fun i => h0 i.castSucc)
    have hprod : (∏ i : Fin (k + 1), F i) = (∏ i : Fin k, F i.castSucc) * F (Fin.last k) :=
      Fin.prod_univ_castSucc F
    set G : R[X] := ∏ i : Fin k, F i.castSucc
    set H : R[X] := F (Fin.last k)
    have hH0 : H.eval 1 = 0 := h0 (Fin.last k)
    have hH1 : (eulerOp^[1] H).eval 1 = H.derivative.eval 1 := by
      simp [eulerOp]
    have heval_leib : ∀ r : ℕ,
        (eulerOp^[r] (G * H)).eval 1 =
          ∑ s ∈ Finset.range (r + 1),
            (Nat.choose r s : R) * (eulerOp^[s] G).eval 1 * (eulerOp^[r - s] H).eval 1 := by
      intro r
      rw [eulerOp_iter_mul, eval_finsetSum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [eval_smul, smul_eq_mul, eval_mul, mul_assoc]
    constructor
    · intro r hr
      rw [hprod, heval_leib]
      refine Finset.sum_eq_zero fun s hs => ?_
      rw [Finset.mem_range] at hs
      by_cases hsk : s < k
      · rw [ih.1 s hsk, mul_zero, zero_mul]
      · have hsr : r - s = 0 := by omega
        rw [hsr, Function.iterate_zero_apply, hH0, mul_zero]
    · rw [hprod, heval_leib]
      rw [Finset.sum_eq_single k]
      · rw [ih.2, show k + 1 - k = 1 by omega, hH1, Nat.choose_succ_self_right,
          Nat.factorial_succ, Nat.cast_mul, Fin.prod_univ_castSucc]
        ring
      · intro s hs hsk
        rw [Finset.mem_range] at hs
        by_cases hlt : s < k
        · rw [ih.1 s hlt, mul_zero, zero_mul]
        · have hseq : s = k + 1 := by omega
          rw [hseq, Nat.sub_self, Function.iterate_zero_apply, hH0, mul_zero]
      · intro hk
        exact (hk (Finset.mem_range.mpr (by omega))).elim

/-- Shifted binomial power-sum identity over any commutative ring `R`:
if `F_i(1) = 0` for all `i : Fin k`, then for any `b : R` and any `s` covering the support
of `∏ i, F i`,
`∑ j ∈ s, (b - j)^k * (∏ i, F i).coeff j = k! * ∏ i, (-F_i'(1))`. -/
theorem shifted_power_sum_prod (k : ℕ) (F : Fin k → R[X]) (h0 : ∀ i, (F i).eval 1 = 0)
    (b : R) {s : Finset ℕ} (hs : (∏ i, F i).support ⊆ s) :
    ∑ j ∈ s, (b - (j : R)) ^ k * (∏ i, F i).coeff j =
      (k.factorial : R) * ∏ i, (-(F i).derivative.eval 1) := by
  have heul := eulerOp_iter_prod_eval_one k F h0
  calc
    ∑ j ∈ s, (b - (j : R)) ^ k * (∏ i, F i).coeff j
        = ∑ j ∈ s,
            (∑ r ∈ Finset.range (k + 1),
              (-(j : R)) ^ r * b ^ (k - r) * (Nat.choose k r : R)) * (∏ i, F i).coeff j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [sub_eq_neg_add, add_pow]
    _ = ∑ j ∈ s,
          ∑ r ∈ Finset.range (k + 1),
            (Nat.choose k r : R) * b ^ (k - r) * (-1 : R) ^ r *
              ((j : R) ^ r * (∏ i, F i).coeff j) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [neg_eq_neg_one_mul, mul_pow]
          ring
    _ = ∑ r ∈ Finset.range (k + 1),
          (Nat.choose k r : R) * b ^ (k - r) * (-1 : R) ^ r *
            ∑ j ∈ s, (j : R) ^ r * (∏ i, F i).coeff j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
    _ = ∑ r ∈ Finset.range (k + 1),
          (Nat.choose k r : R) * b ^ (k - r) * (-1 : R) ^ r *
            (eulerOp^[r] (∏ i, F i)).eval 1 := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [eulerOp_iter_eval_one (∏ i, F i) r hs]
    _ = (Nat.choose k k : R) * b ^ (k - k) * (-1 : R) ^ k *
          (eulerOp^[k] (∏ i, F i)).eval 1 := by
          rw [Finset.sum_eq_single k]
          · intro r hr hrk
            rw [Finset.mem_range] at hr
            rw [heul.1 r (by omega), mul_zero]
          · intro hk
            exact (hk (Finset.mem_range.mpr (Nat.lt_succ_self k))).elim
    _ = (k.factorial : R) * ∏ i, (-(F i).derivative.eval 1) := by
          rw [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, one_mul, heul.2]
          have hneg : ∏ i : Fin k, (-(F i).derivative.eval 1) =
              (-1 : R) ^ k * ∏ i : Fin k, (F i).derivative.eval 1 := by
            rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
          rw [hneg]
          ring

end EulerOperator

section CombinedDegree

variable {K : Type} [Field K]

/-- The divisor generating polynomial `D_Y(z) = ∏_{P ∈ primes Y} (1 - z^(deg P)) ∈ ℤ[X]`. -/
def divisorPoly (Y : K[X]) : ℤ[X] :=
  ∏ P ∈ CP20.Divisor.primes Y, (1 - X ^ P.natDegree)

/-- The squarefree von Mangoldt weight `Λ_sf(Y) = -D_Y'(1)`. -/
def lambdaSf (Y : K[X]) : ℤ :=
  -(divisorPoly Y).derivative.eval 1

theorem divisorPoly_eval_one {Y : K[X]} (hY : Y.Monic) (hn : 0 < Y.natDegree) :
    (divisorPoly Y).eval 1 = 0 := by
  obtain ⟨P, hP⟩ := CP20.Divisor.primes_nonempty hY hn
  rw [divisorPoly, eval_prod]
  exact Finset.prod_eq_zero hP (by simp)

/-- The `j`-th coefficient of `divisorPoly Y` equals `CP20.Divisor.B Y j`. -/
theorem divisorPoly_coeff_eq_B {Y : K[X]} (hY : Y.Monic) (j : ℕ) :
    (divisorPoly Y).coeff j = CP20.Divisor.B Y j := by
  have hexp : divisorPoly Y =
      ∑ S ∈ (CP20.Divisor.primes Y).powerset,
        C ((-1 : ℤ) ^ S.card) * X ^ (CP20.Divisor.weight S) := by
    have h1 : divisorPoly Y = ∏ P ∈ CP20.Divisor.primes Y, (1 + (-X ^ P.natDegree)) := by
      unfold divisorPoly
      refine Finset.prod_congr rfl fun P _ => by ring
    rw [h1, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun S _ => ?_
    calc
      ∏ P ∈ S, (-X ^ P.natDegree : ℤ[X])
          = ∏ P ∈ S, (C (-1 : ℤ) * X ^ P.natDegree) := by
            refine Finset.prod_congr rfl fun P _ => by simp
      _ = (∏ _P ∈ S, C (-1 : ℤ)) * (∏ P ∈ S, X ^ P.natDegree) := Finset.prod_mul_distrib
      _ = C ((-1 : ℤ) ^ S.card) * X ^ (CP20.Divisor.weight S) := by
            rw [Finset.prod_const, ← map_pow, Finset.prod_pow_eq_pow_sum]
            rfl
  rw [hexp, finsetSum_coeff, CP20.Divisor.B_eq hY j, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [coeff_C_mul, coeff_X_pow]
  by_cases h : CP20.Divisor.weight S = j
  · simp [h]
  · have h' : j ≠ CP20.Divisor.weight S := Ne.symm h
    simp [h, h']

/-- `-D_Y'(1)` coincides with `CP20.Divisor.mangoldt Y` for every polynomial `Y`. -/
theorem lambdaSf_eq_mangoldt (Y : K[X]) :
    lambdaSf Y = (CP20.Divisor.mangoldt Y : ℤ) := by
  have hderiv : ∀ (t : Finset K[X]),
      (∏ P ∈ t, (1 - X ^ P.natDegree : ℤ[X])).derivative.eval 1 =
        if t.card = 1 then -(CP20.Divisor.weight t : ℤ) else 0 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert P t hP ih =>
      rw [Finset.prod_insert hP, derivative_mul, eval_add, eval_mul, eval_mul]
      have hvalP : eval 1 (1 - X ^ P.natDegree : ℤ[X]) = 0 := by simp
      rw [hvalP, zero_mul, add_zero]
      have hdP : eval 1 (derivative (1 - X ^ P.natDegree : ℤ[X])) = -(P.natDegree : ℤ) := by
        simp [derivative_sub, derivative_X_pow]
      rw [hdP, Finset.card_insert_of_notMem hP]
      by_cases ht : t = ∅
      · subst ht
        simp [CP20.Divisor.weight]
      · obtain ⟨Q, hQ⟩ := Finset.nonempty_iff_ne_empty.mpr ht
        have hprod0 : eval 1 (∏ R ∈ t, (1 - X ^ R.natDegree : ℤ[X])) = 0 := by
          rw [eval_prod]
          exact Finset.prod_eq_zero hQ (by simp)
        have hcard_ne : t.card + 1 ≠ 1 := by
          have hpos : 0 < t.card := Finset.card_pos.mpr ⟨Q, hQ⟩
          omega
        rw [hprod0, mul_zero, ite_eq_right hcard_ne]
  rw [lambdaSf, divisorPoly, hderiv, CP20.Divisor.mangoldt]
  split_ifs <;> simp

theorem lambdaSf_eq_of_squarefree {Y : K[X]} (hY : Y.Monic) (hsq : Squarefree Y)
    (hn : 0 < Y.natDegree) :
    lambdaSf Y = if Irreducible Y then (Y.natDegree : ℤ) else 0 := by
  rw [lambdaSf_eq_mangoldt Y, mangoldt_eq_of_squarefree hY hsq hn]
  split_ifs <;> simp

/-- **Combined-degree identity (`03-Roadmap §1`, integer form):**
For any `k` nonconstant monic polynomials `Y : Fin k → K[X]`, any shift `b : ℤ`,
and any finite set `s` containing the support of `∏ i, divisorPoly (Y i)`:
`k! * ∏ i, Λ_sf(Y i) = ∑ j ∈ s, (b - j)^k * (∏ i, divisorPoly (Y i)).coeff j`. -/
theorem combined_degree_identity_int {k : ℕ}
    (Y : Fin k → K[X]) (hY : ∀ i, (Y i).Monic) (hn : ∀ i, 0 < (Y i).natDegree)
    (b : ℤ) {s : Finset ℕ} (hs : (∏ i, divisorPoly (Y i)).support ⊆ s) :
    (k.factorial : ℤ) * ∏ i, lambdaSf (Y i) =
      ∑ j ∈ s, (b - (j : ℤ)) ^ k * (∏ i, divisorPoly (Y i)).coeff j := by
  symm
  exact shifted_power_sum_prod k (fun i => divisorPoly (Y i))
    (fun i => divisorPoly_eval_one (hY i) (hn i)) b hs

/-- **Combined-degree identity (`03-Roadmap §1`, rational form):**
For any `k` nonconstant monic polynomials `Y : Fin k → K[X]`, any shift `b : ℚ`,
and any finite set `s` containing the support of `∏ i, divisorPoly (Y i)`:
`∏ i, Λ_sf(Y i) = (1 / k!) * ∑ j ∈ s, (b - j)^k * C_j`. -/
theorem combined_degree_identity {k : ℕ}
    (Y : Fin k → K[X]) (hY : ∀ i, (Y i).Monic) (hn : ∀ i, 0 < (Y i).natDegree)
    (b : ℚ) {s : Finset ℕ} (hs : (∏ i, divisorPoly (Y i)).support ⊆ s) :
    (∏ i, (lambdaSf (Y i) : ℚ)) =
      (1 / (k.factorial : ℚ)) *
        ∑ j ∈ s, (b - (j : ℚ)) ^ k * ((∏ i, divisorPoly (Y i)).coeff j : ℚ) := by
  let Fq : Fin k → ℚ[X] := fun i => (divisorPoly (Y i)).map (Int.castRingHom ℚ)
  have hprod_map : ∏ i, Fq i = (∏ i, divisorPoly (Y i)).map (Int.castRingHom ℚ) := by
    simp [Fq, Polynomial.map_prod]
  have h0 : ∀ i, (Fq i).eval 1 = 0 := by
    intro i
    simp [Fq, Polynomial.eval_map, divisorPoly_eval_one (hY i) (hn i)]
  have hsupp : (∏ i, Fq i).support ⊆ s := by
    rw [hprod_map]
    exact (Polynomial.support_map_subset _ _).trans hs
  have hmain := shifted_power_sum_prod k Fq h0 b hsupp
  have hcoeff : ∀ j : ℕ, (∏ i, Fq i).coeff j = ((∏ i, divisorPoly (Y i)).coeff j : ℚ) := by
    intro j
    rw [hprod_map, coeff_map]
    rfl
  have hderiv : ∀ i, -(Fq i).derivative.eval 1 = (lambdaSf (Y i) : ℚ) := by
    intro i
    simp only [Fq, lambdaSf, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_one,
      Int.cast_neg]
    rfl
  simp_rw [hcoeff, hderiv] at hmain
  have hfac : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hmain]
  field_simp [hfac]

/-- Range version of `combined_degree_identity` over `Finset.range (G.natDegree + 1)`. -/
theorem combined_degree_identity_range {k : ℕ}
    (Y : Fin k → K[X]) (hY : ∀ i, (Y i).Monic) (hn : ∀ i, 0 < (Y i).natDegree)
    (b : ℚ) :
    (∏ i, (lambdaSf (Y i) : ℚ)) =
      (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range ((∏ i, divisorPoly (Y i)).natDegree + 1),
          (b - (j : ℚ)) ^ k * ((∏ i, divisorPoly (Y i)).coeff j : ℚ) := by
  refine combined_degree_identity Y hY hn b ?_
  intro j hj
  rw [Finset.mem_range]
  exact Nat.lt_succ_of_le (le_natDegree_of_mem_supp j hj)

/-- Equivalent form directly in terms of `CP20.Divisor.mangoldt`. -/
theorem combined_degree_identity_mangoldt {k : ℕ}
    (Y : Fin k → K[X]) (hY : ∀ i, (Y i).Monic) (hn : ∀ i, 0 < (Y i).natDegree)
    (b : ℚ) :
    (∏ i, (CP20.Divisor.mangoldt (Y i) : ℚ)) =
      (1 / (k.factorial : ℚ)) *
        ∑ j ∈ Finset.range ((∏ i, divisorPoly (Y i)).natDegree + 1),
          (b - (j : ℚ)) ^ k * ((∏ i, divisorPoly (Y i)).coeff j : ℚ) := by
  have h := combined_degree_identity_range Y hY hn b
  convert h using 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [lambdaSf_eq_mangoldt (Y i)]
  simp

end CombinedDegree

end BHQ4

#print axioms BHQ4.symmetric_folding_pointwise
#print axioms BHQ4.symmetric_folding_pointwise_factored
#print axioms BHQ4.combined_degree_identity_int
#print axioms BHQ4.combined_degree_identity
#print axioms BHQ4.combined_degree_identity_range
#print axioms BHQ4.combined_degree_identity_mangoldt
