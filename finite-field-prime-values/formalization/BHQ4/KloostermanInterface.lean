import CP20.TraceSign
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Characteristic-2 additive character and Weil Kloosterman interface

This module defines the canonical absolute trace `absTrace : K → ZMod 2`,
the canonical `±1`-valued additive character `psi : K → ℤ`, and the classical
Kloosterman sum `kloosterman u v = ∑_{x ≠ 0} ψ(u x + v x⁻¹)` over a finite
field `K` of characteristic two.

All elementary properties—including Artin–Schreier telescoping, surjectivity of
the trace, character orthogonality, symmetry, scaling, and the degenerate
Ramanujan cases `u = 0` or `v = 0` (`Kl(u, 0) = Kl(0, v) = -1`)—are proved
unconditionally in Lean.

The structure `WeilKloostermanHyp K` expresses the non-degenerate bound
`|Kl(u, v)| ≤ 2 √q`. The companion module `BHQ4.WeilKloosterman` proves it.
-/

noncomputable section
open scoped Classical
open Polynomial

namespace BHQ4

section CharTwoTrace

/-- Characteristic-2 Frobenius linearity for 2-power exponents. -/
theorem add_pow_two_pow {R : Type*} [CommSemiring R] [CharP R 2] (a b : R) (n : ℕ) :
    (a + b) ^ (2 ^ n) = a ^ (2 ^ n) + b ^ (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, CharTwo.add_sq]

/-- Universal Artin–Schreier telescoping identity in characteristic two:
`s^(2^f) + s = ∑_{i=0}^{f-1} (s^2 + s)^(2^i)`. -/
theorem artin_schreier_iter_sum {R : Type*} [CommRing R] [CharP R 2] (s : R) (f : ℕ) :
    s ^ (2 ^ f) + s = ∑ i ∈ Finset.range f, (s ^ 2 + s) ^ (2 ^ i) := by
  induction f with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ f ih =>
    rw [Finset.sum_range_succ, ← ih, add_pow_two_pow, ← pow_mul, mul_comm 2 (2 ^ f),
      pow_mul, pow_succ, pow_mul]
    generalize s ^ (2 ^ f) = a
    rw [show a + s + (a ^ 2 + a) = a ^ 2 + s + (a + a) by ring,
      CharTwo.add_self_eq_zero, add_zero]

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- The extension degree `f = [K : 𝔽₂]`, so that `|K| = 2^f`. -/
def finrankTwo (K : Type) [Field K] [Fintype K] [CharP K 2] : ℕ :=
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  Module.finrank (ZMod 2) K

theorem card_eq_two_pow_finrank (K : Type) [Field K] [Fintype K] [CharP K 2] :
    Fintype.card K = 2 ^ finrankTwo K := by
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  simpa [finrankTwo, ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := K)

theorem finrankTwo_pos (K : Type) [Field K] [Fintype K] [CharP K 2] :
    0 < finrankTwo K := by
  have h1 : 1 < Fintype.card K := Fintype.one_lt_card
  rw [card_eq_two_pow_finrank] at h1
  by_contra h
  have h0 : finrankTwo K = 0 := by omega
  rw [h0, pow_zero] at h1
  omega

/-- Canonical absolute trace `Tr_{K/𝔽₂} : K → ZMod 2`. -/
def absTrace (x : K) : ZMod 2 :=
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  Algebra.trace (ZMod 2) K x

@[simp] theorem absTrace_zero : absTrace (0 : K) = 0 := by
  unfold absTrace
  exact map_zero _

theorem absTrace_add (x y : K) : absTrace (x + y) = absTrace x + absTrace y := by
  unfold absTrace
  exact map_add _ x y

theorem zmod_eq_iff_cast_eq (a b : ZMod 2) :
    a = b ↔ (a.val : K) = (b.val : K) := by
  rcases CP20.Parity.bit a with rfl | rfl <;> rcases CP20.Parity.bit b with rfl | rfl <;> simp [ZMod.val_zero, ZMod.val_one, zero_ne_one, one_ne_zero]

theorem absTrace_cast_eq_sum_pow (x : K) :
    ((absTrace x).val : K) = ∑ i ∈ Finset.range (finrankTwo K), x ^ (2 ^ i) := by
  letI : Algebra (ZMod 2) K := ZMod.algebra K 2
  have h := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) K x
  have hcard : Nat.card (ZMod 2) = 2 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  rw [hcard] at h
  have hcast : algebraMap (ZMod 2) K (Algebra.trace (ZMod 2) K x) =
      ((Algebra.trace (ZMod 2) K x).val : K) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val (Algebra.trace (ZMod 2) K x)]
    rw [map_natCast]
  rw [hcast] at h
  exact h

theorem absTrace_sq (x : K) : absTrace (x ^ 2) = absTrace x := by
  rw [zmod_eq_iff_cast_eq (K := K), absTrace_cast_eq_sum_pow, absTrace_cast_eq_sum_pow]
  have hpow : x ^ (2 ^ finrankTwo K) = x := by
    rw [← card_eq_two_pow_finrank]
    exact FiniteField.pow_card x
  have h1 : ∑ i ∈ Finset.range (finrankTwo K + 1), x ^ (2 ^ i) =
      (∑ i ∈ Finset.range (finrankTwo K), x ^ (2 ^ i)) + x ^ (2 ^ finrankTwo K) :=
    Finset.sum_range_succ (fun i => x ^ (2 ^ i)) (finrankTwo K)
  have h2 : ∑ i ∈ Finset.range (finrankTwo K + 1), x ^ (2 ^ i) =
      (∑ i ∈ Finset.range (finrankTwo K), x ^ (2 ^ (i + 1))) + x ^ (2 ^ 0) :=
    Finset.sum_range_succ' (fun i => x ^ (2 ^ i)) (finrankTwo K)
  have hshift :
      ∑ i ∈ Finset.range (finrankTwo K), (x ^ 2) ^ (2 ^ i) =
        ∑ i ∈ Finset.range (finrankTwo K), x ^ (2 ^ (i + 1)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_succ']
  rw [hshift]
  have heq := h2.symm.trans h1
  rw [hpow, pow_zero, pow_one] at heq
  exact add_right_cancel heq

/-- Additive Hilbert 90 (Artin–Schreier) in characteristic two:
`Tr_{K/𝔽₂}(a) = 0 ↔ ∃ x ∈ K, x^2 + x = a`. -/
theorem absTrace_eq_zero_iff_exists_as (a : K) :
    absTrace a = 0 ↔ ∃ x : K, x ^ 2 + x = a := by
  constructor
  · intro ha
    let L := AlgebraicClosure K
    let P : L[X] := X ^ 2 + (X + C (algebraMap K L a))
    have hdeg_tail : (X + C (algebraMap K L a) : L[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (by simp [natDegree_X, natDegree_C])
    have hdegP : P.natDegree = 2 := by
      dsimp only [P]
      rw [natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
        natDegree_X_pow]
    have hdeg_ne : P.degree ≠ 0 := by
      have hpos : (0 : WithBot ℕ) < P.degree :=
        natDegree_pos_iff_degree_pos.mp (by omega)
      exact hpos.ne'
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root P hdeg_ne
    have hs' : s ^ 2 + s = algebraMap K L a := by
      rw [IsRoot.def] at hs
      simp only [P, eval_add, eval_pow, eval_X, eval_C] at hs
      rw [← add_assoc] at hs
      exact CharTwo.add_eq_zero.mp hs
    have hfr : CP20.Roots.fr K L s + s = 0 := by
      rw [CP20.Roots.fr_apply, card_eq_two_pow_finrank K, artin_schreier_iter_sum]
      calc
        ∑ i ∈ Finset.range (finrankTwo K), (s ^ 2 + s) ^ (2 ^ i)
            = ∑ i ∈ Finset.range (finrankTwo K), algebraMap K L (a ^ (2 ^ i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hs', map_pow]
        _ = algebraMap K L (∑ i ∈ Finset.range (finrankTwo K), a ^ (2 ^ i)) := by
              rw [map_sum]
        _ = algebraMap K L ((absTrace a).val : K) := by
              rw [← absTrace_cast_eq_sum_pow]
        _ = 0 := by
              rw [ha, ZMod.val_zero, Nat.cast_zero, map_zero]
    obtain ⟨x, hx⟩ := CP20.Quadratic.fixed_in_base (CharTwo.add_eq_zero.mp hfr)
    refine ⟨x, (algebraMap K L).injective ?_⟩
    rw [map_add, map_pow, hx, hs']
  · rintro ⟨x, rfl⟩
    rw [zmod_eq_iff_cast_eq (K := K), absTrace_cast_eq_sum_pow,
      ← artin_schreier_iter_sum, ← card_eq_two_pow_finrank K,
      FiniteField.pow_card x, CharTwo.add_self_eq_zero, ZMod.val_zero, Nat.cast_zero]

theorem exists_absTrace_eq_one : ∃ a : K, absTrace a = 1 := by
  obtain ⟨a, ha⟩ := CP20.Quadratic.missing_as K
  refine ⟨a, ?_⟩
  rcases CP20.Parity.bit (absTrace a) with h0 | h1
  · obtain ⟨x, hx⟩ := (absTrace_eq_zero_iff_exists_as a).mp h0
    exact (ha x hx).elim
  · exact h1

theorem zmod_natCast_val_cast (n : ℕ) : ((((n : ZMod 2).val : ℕ) : K)) = (n : K) := by
  rw [ZMod.val_natCast]; exact (CharTwo.natCast_eq_mod n).symm

theorem absTrace_natCast (m : ℕ) : absTrace (m : K) = ((finrankTwo K * m : ℕ) : ZMod 2) := by
  rw [zmod_eq_iff_cast_eq (K := K), absTrace_cast_eq_sum_pow, zmod_natCast_val_cast]
  have hconst : ∀ i : ℕ, ((m : K)) ^ (2 ^ i) = (m : K) := by
    intro i
    rcases CharTwo.natCast_cases K m with hm | hm
    · rw [hm, zero_pow (pow_ne_zero i (by decide))]
    · rw [hm, one_pow]
  calc
    ∑ i ∈ Finset.range (finrankTwo K), ((m : K)) ^ (2 ^ i)
        = ∑ _i ∈ Finset.range (finrankTwo K), (m : K) :=
          Finset.sum_congr rfl fun i _ => hconst i
    _ = (finrankTwo K : K) * (m : K) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ((finrankTwo K * m : ℕ) : K) := by
          rw [Nat.cast_mul]

/-- Canonical `±1`-valued additive character `ψ(x) = (-1)^{Tr_{K/𝔽₂}(x)}` in characteristic two. -/
def psi (x : K) : ℤ := (-1 : ℤ) ^ (absTrace x).val

@[simp] theorem psi_zero : psi (0 : K) = 1 := by
  simp [psi]

theorem psi_add (x y : K) : psi (x + y) = psi x * psi y := by
  simp only [psi, absTrace_add, ZMod.val_add, ← pow_add]
  rw [← neg_one_pow_eq_pow_mod_two]

theorem psi_sq_arg (x : K) : psi (x ^ 2) = psi x := by
  rw [psi, psi, absTrace_sq]

theorem psi_sq_val (x : K) : psi x ^ 2 = 1 := by
  rw [psi, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

theorem psi_eq_one_or_neg_one (x : K) : psi x = 1 ∨ psi x = -1 :=
  sq_eq_one_iff.mp (psi_sq_val x)

theorem psi_eq_one_iff (x : K) : psi x = 1 ↔ absTrace x = 0 := by
  rcases CP20.Parity.bit (absTrace x) with h | h <;> simp [psi, h, ZMod.val_zero, ZMod.val_one]

theorem psi_eq_neg_one_iff (x : K) : psi x = -1 ↔ absTrace x = 1 := by
  rcases CP20.Parity.bit (absTrace x) with h | h <;> simp [psi, h, ZMod.val_zero, ZMod.val_one]

theorem psi_natCast (m : ℕ) : psi (m : K) = (-1 : ℤ) ^ (finrankTwo K * m) := by
  rw [psi, absTrace_natCast, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]

/-- Character orthogonality for the canonical additive character `ψ`. -/
theorem sum_psi_eq_zero : ∑ x : K, psi x = 0 := by
  obtain ⟨a, ha⟩ := exists_absTrace_eq_one (K := K)
  have hpa : psi a = -1 := (psi_eq_neg_one_iff a).mpr ha
  have hshift : ∑ x : K, psi (x + a) = ∑ x : K, psi x := by
    refine Finset.sum_bij (fun x _ => x + a) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => add_right_cancel h)
      (fun y _ => ⟨y - a, Finset.mem_univ _, sub_add_cancel y a⟩)
      (fun _ _ => rfl)
  have hmul : ∑ x : K, psi (x + a) = (∑ x : K, psi x) * psi a := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => psi_add x a
  rw [hmul, hpa] at hshift
  omega

theorem sum_psi_mul_eq_zero {u : K} (hu : u ≠ 0) : ∑ x : K, psi (u * x) = 0 := by
  rw [← sum_psi_eq_zero (K := K)]
  refine Finset.sum_bij (fun x _ => u * x) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => mul_left_cancel₀ hu h)
    (fun y _ => ⟨u⁻¹ * y, Finset.mem_univ _, mul_inv_cancel_left₀ hu y⟩)
    (fun _ _ => rfl)

end CharTwoTrace

section Kloosterman

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- The finite set of nonzero elements `Kˣ` inside `K`. -/
def nonzeroFinset (K : Type) [Field K] [Fintype K] : Finset K :=
  Finset.univ.filter fun x : K => x ≠ 0

theorem nonzeroFinset_eq_erase :
    nonzeroFinset K = (Finset.univ : Finset K).erase 0 := by
  ext x
  simp [nonzeroFinset]

/-- Classical characteristic-2 Kloosterman sum `Kl(u, v) = ∑_{x ∈ Kˣ} ψ(u x + v x⁻¹)`. -/
def kloosterman (u v : K) : ℤ :=
  ∑ x ∈ nonzeroFinset K, psi (u * x + v * x⁻¹)

/-- Symmetry `Kl(u, v) = Kl(v, u)` via the inversion bijection `x ↦ x⁻¹`. -/
theorem kloosterman_comm (u v : K) : kloosterman u v = kloosterman v u := by
  unfold kloosterman
  refine Finset.sum_bij (fun x _ => x⁻¹) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [nonzeroFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact inv_ne_zero hx
  · intro x₁ _ x₂ _ h
    exact inv_injective h
  · intro y hy
    simp only [nonzeroFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨y⁻¹, by simp [nonzeroFinset, inv_ne_zero hy], inv_inv y⟩
  · intro x _
    rw [inv_inv, add_comm]

/-- Scaling invariance `Kl(c u, c⁻¹ v) = Kl(u, v)` for `c ≠ 0`. -/
theorem kloosterman_scale {c : K} (hc : c ≠ 0) (u v : K) :
    kloosterman (c * u) (c⁻¹ * v) = kloosterman u v := by
  unfold kloosterman
  refine Finset.sum_bij (fun x _ => c * x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [nonzeroFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact mul_ne_zero hc hx
  · intro x₁ _ x₂ _ h
    exact mul_left_cancel₀ hc h
  · intro y hy
    simp only [nonzeroFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨c⁻¹ * y, by simp [nonzeroFinset, mul_ne_zero (inv_ne_zero hc) hy],
      mul_inv_cancel_left₀ hc y⟩
  · intro x _
    congr 1
    rw [mul_inv]
    ring

/-- Degenerate Kloosterman / Ramanujan sum (`v = 0`, `u ≠ 0`): `Kl(u, 0) = -1`. -/
theorem kloosterman_zero_right {u : K} (hu : u ≠ 0) : kloosterman u 0 = -1 := by
  have hsum : psi (u * 0) + ∑ x ∈ (Finset.univ : Finset K).erase 0, psi (u * x) =
      ∑ x : K, psi (u * x) :=
    Finset.add_sum_erase Finset.univ (fun x => psi (u * x)) (Finset.mem_univ 0)
  rw [mul_zero, psi_zero, sum_psi_mul_eq_zero hu] at hsum
  have hkl : kloosterman u 0 = ∑ x ∈ (Finset.univ : Finset K).erase 0, psi (u * x) := by
    rw [kloosterman, nonzeroFinset_eq_erase]
    exact Finset.sum_congr rfl fun x _ => by simp
  rw [hkl]
  omega

/-- Degenerate Kloosterman / Ramanujan sum (`u = 0`, `v ≠ 0`): `Kl(0, v) = -1`. -/
theorem kloosterman_zero_left {v : K} (hv : v ≠ 0) : kloosterman 0 v = -1 := by
  rw [kloosterman_comm, kloosterman_zero_right hv]

/-- Trivial Kloosterman sum (`u = v = 0`): `Kl(0, 0) = q - 1`. -/
theorem kloosterman_zero_zero : kloosterman (0 : K) 0 = (Fintype.card K : ℤ) - 1 := by
  have hpos : 0 < Fintype.card K := Fintype.card_pos
  rw [kloosterman, nonzeroFinset_eq_erase]
  have hconst : ∑ x ∈ (Finset.univ : Finset K).erase 0, psi ((0 : K) * x + 0 * x⁻¹) =
      ∑ _x ∈ (Finset.univ : Finset K).erase 0, (1 : ℤ) :=
    Finset.sum_congr rfl fun _ _ => by simp [psi_zero]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Nat.cast_sub (by omega : 1 ≤ Fintype.card K), Nat.cast_one]

/-- Unconditional bound `1 ≤ 2 √q` for every finite field `K`. -/
theorem one_le_two_sqrt_card (K : Type) [Field K] [Fintype K] :
    (1 : ℝ) ≤ 2 * Real.sqrt (Fintype.card K) := by
  have h1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := K))
  have h2 : (1 : ℝ) ≤ Real.sqrt (Fintype.card K) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1
  linarith

/-- Unconditional bound in the degenerate Ramanujan case `v = 0, u ≠ 0`. -/
theorem abs_kloosterman_zero_right_le {u : K} (hu : u ≠ 0) :
    |(kloosterman u 0 : ℝ)| ≤ 2 * Real.sqrt (Fintype.card K) := by
  rw [kloosterman_zero_right hu]
  simpa using one_le_two_sqrt_card K

/-- Unconditional bound in the degenerate Ramanujan case `u = 0, v ≠ 0`. -/
theorem abs_kloosterman_zero_left_le {v : K} (hv : v ≠ 0) :
    |(kloosterman 0 v : ℝ)| ≤ 2 * Real.sqrt (Fintype.card K) := by
  rw [kloosterman_zero_left hv]
  simpa using one_le_two_sqrt_card K

/--
Explicit interface isolating the classical Weil / Carlitz–Uchiyama bound for
characteristic-2 Kloosterman sums over a finite field `K`:
for every `u, v ∈ K` not both zero,
`|Kl(u, v)| ≤ 2 * √|K|`.

这是 Mathlib v4.34.1 唯一缺失的经典有限域解析输入；在此以显式 `Prop` 结构隔离，
避免使用额外公理。退化情形（`v = 0, u ≠ 0` 或 `u = 0, v ≠ 0`）
已由 `abs_kloosterman_zero_right_le` 与 `abs_kloosterman_zero_left_le` 无条件证明，
因此仅需对 `u ≠ 0 ∧ v ≠ 0` 提供输入即可通过 `WeilKloostermanHyp.of_nonzero` 构造本结构。
-/
structure WeilKloostermanHyp (K : Type) [Field K] [Fintype K] [CharP K 2] : Prop where
  bound : ∀ u v : K, (u ≠ 0 ∨ v ≠ 0) →
    |(kloosterman u v : ℝ)| ≤ 2 * Real.sqrt (Fintype.card K)

/-- Reducing `WeilKloostermanHyp K` to the non-degenerate case `u ≠ 0 ∧ v ≠ 0`,
discharging the degenerate Ramanujan cases `u = 0` or `v = 0` unconditionally. -/
theorem WeilKloostermanHyp.of_nonzero
    (h : ∀ u v : K, u ≠ 0 → v ≠ 0 →
      |(kloosterman u v : ℝ)| ≤ 2 * Real.sqrt (Fintype.card K)) :
    WeilKloostermanHyp K where
  bound := by
    intro u v huv
    by_cases hu : u = 0
    · subst hu
      have hv : v ≠ 0 := huv.resolve_left (not_not.mpr rfl)
      exact abs_kloosterman_zero_left_le hv
    · by_cases hv : v = 0
      · subst hv
        exact abs_kloosterman_zero_right_le hu
      · exact h u v hu hv

end Kloosterman

end BHQ4
