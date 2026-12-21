import BHQ4.KloostermanInterface
import BHQ4.SignLaw
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Higher-order same-parity finite differencing engine (CP20-Q4 §5B)

This module formalizes the four core pillars of the higher-order same-parity
differencing engine in CP20-Q4 §5B (equations (10)–(15)):

1. **Iterated finite difference operators & repeated Weyl–Cauchy–Schwarz**
   (`iter_cauchy_schwarz`, `iter_cauchy_schwarz_psi`,
   `iter_cauchy_schwarz_vanish_bound`):
   For any finite shift-invariant domain `A` in an additive commutative group `G`
   and finite subgroup-like direction sets `S_0, ..., S_{k-1}`,
   `|𝔼_{x ∈ A} φ(x)|^(2^k) ≤ 𝔼_{h ∈ ∏ S_i} 𝔼_{x ∈ A} [Δ_k φ(x; h)]`,
   and when `φ(x) = ψ(P(x))`, `Δ_k φ(x; h) = ψ(diffOp k P x h)`.

2. **Characteristic-2 `k`-fold differencing of `t ↦ t^r`, binary popcount
   cancellation, and the critical permanent formula**
   (`char2_pow_diff_eq_zero_of_popcount_lt`,
   `char2_pow_diff_eq_zero_of_lt_two_pow_sub_one`,
   `char2_pow_diff_critical`, eq. (14)):
   In any commutative ring `R` of characteristic two,
   - `diffOp k (fun t => t ^ r) x h = 0` whenever `popCount r < k`
     (in particular for all `r < 2^k - 1`);
   - at the critical exponent `r = 2^k - 1`,
     `diffOp k (fun t => t ^ (2^k - 1)) x h = ∑ π : Equiv.Perm (Fin k), ∏ i, (h (π i))^(2^i)`,
     which is independent of `x` and Frobenius-additive in each increment `h j`.

3. **Strict rearrangement inequality with unique leading term**
   (`strict_rearrangement_le`, `strict_rearrangement_lt_of_ne_one`,
   `strict_rearrangement_two_pow_eq_iff`):
   For any strictly decreasing `s : Fin k → ℕ` and any permutation `π`,
   `∑ i, 2^(i : ℕ) * s i ≤ ∑ i, 2^(i : ℕ) * s (π i)`,
   with equality if and only if `π = 1`.

4. **Shared logarithmic-derivative identity for same-parity basis vectors**
   (`char2_same_parity_deriv_rel`, `char2_same_parity_linear_comb_deriv_rel`,
   `char2_same_parity_cross_deriv`, `char2_odd_depth_basis_deriv_rel`):
   Over a characteristic-2 polynomial ring `R[X]`, all basis vectors `M * X^m`
   of the same parity `m % 2`—and every `R`-linear combination of them—satisfy
   the denominator-free differential relation
   `X * M * Y' = (X * M' + (m % 2) * M) * Y`.
-/

noncomputable section
open scoped Classical
open Polynomial

namespace BHQ4

/-! ### Section 1: Finite averages, iterated differences, and repeated Weyl–Cauchy–Schwarz -/

section IteratedCauchySchwarz

/-- Uniform finite average `(1 / |A|) ∑_{x ∈ A} f x` over a `Finset`. -/
def finAvg {α : Type*} (A : Finset α) (f : α → ℝ) : ℝ :=
  (∑ x ∈ A, f x) / (A.card : ℝ)

theorem finAvg_congr {α : Type*} {A : Finset α} {f g : α → ℝ}
    (h : ∀ x ∈ A, f x = g x) : finAvg A f = finAvg A g := by
  unfold finAvg
  rw [Finset.sum_congr rfl h]

theorem finAvg_const {α : Type*} {A : Finset α} (hA : A.Nonempty) (c : ℝ) :
    finAvg A (fun _ => c) = c := by
  unfold finAvg
  have hpos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne'
  rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ c hpos]

theorem finAvg_le_finAvg {α : Type*} {A : Finset α} {f g : α → ℝ}
    (h : ∀ x ∈ A, f x ≤ g x) : finAvg A f ≤ finAvg A g := by
  unfold finAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (Nat.cast_nonneg _)

theorem finAvg_comm {α β : Type*} (A : Finset α) (B : Finset β) (f : α → β → ℝ) :
    finAvg A (fun a => finAvg B (fun b => f a b)) =
      finAvg B (fun b => finAvg A (fun a => f a b)) := by
  unfold finAvg
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_assoc, mul_comm (B.card : ℝ)⁻¹ (A.card : ℝ)⁻¹]
  rw [Finset.sum_comm]

/-- Jensen / Cauchy–Schwarz inequality for finite averages: `(𝔼 f)^2 ≤ 𝔼 (f^2)`. -/
theorem sq_finAvg_le_finAvg_sq {α : Type*} (A : Finset α) (f : α → ℝ) :
    (finAvg A f) ^ 2 ≤ finAvg A (fun x => (f x) ^ 2) := by
  by_cases hA : A.Nonempty
  · have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hA)
    have hcs : (∑ x ∈ A, f x) ^ 2 ≤ (A.card : ℝ) * ∑ x ∈ A, (f x) ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := A) (f := f)
    unfold finAvg
    rw [div_pow, div_le_div_iff₀ (pow_pos hpos 2) hpos]
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp [finAvg]

/-- Shift invariance of a finite sum along a bijection `x ↦ x + h` preserving `A`. -/
theorem sum_shift_eq {G : Type*} [AddCommGroup G] {A : Finset G} {h : G}
    (hshift : ∀ x, x ∈ A ↔ x + h ∈ A) (f : G → ℝ) :
    ∑ x ∈ A, f (x + h) = ∑ x ∈ A, f x := by
  refine Finset.sum_bij (fun x _ => x + h)
    (fun x hx => (hshift x).mp hx)
    (fun _ _ _ _ heq => add_right_cancel heq)
    (fun y hy => ⟨y - h, (hshift (y - h)).mpr (by simpa using hy), sub_add_cancel y h⟩)
    (fun _ _ => rfl)

theorem finAvg_shift_eq {G : Type*} [AddCommGroup G] {A : Finset G} {h : G}
    (hshift : ∀ x, x ∈ A ↔ x + h ∈ A) (f : G → ℝ) :
    finAvg A (fun x => f (x + h)) = finAvg A f := by
  unfold finAvg
  rw [sum_shift_eq hshift]

/-- **Single-step Weyl–Cauchy–Schwarz inequality** on a shift-invariant finite set `A`
with a subgroup-like direction set `S`. -/
theorem step_weyl_cauchy_schwarz {G : Type*} [AddCommGroup G]
    {A S : Finset G} (hS : S.Nonempty)
    (hA_shift : ∀ h ∈ S, ∀ x, x ∈ A ↔ x + h ∈ A)
    (hS_sub : ∀ h₁ ∈ S, ∀ h₂, h₂ ∈ S ↔ h₂ + h₁ ∈ S)
    (φ : G → ℝ) :
    (finAvg A φ) ^ 2 ≤ finAvg S (fun h => finAvg A (fun x => φ x * φ (x + h))) := by
  have havg_eq : finAvg A φ = finAvg A (fun x => finAvg S (fun h => φ (x + h))) := by
    rw [finAvg_comm]
    have hconst : finAvg S (fun h => finAvg A (fun x => φ (x + h))) =
        finAvg S (fun _ => finAvg A φ) :=
      finAvg_congr fun h hh => finAvg_shift_eq (hA_shift h hh) φ
    rw [hconst, finAvg_const hS]
  rw [havg_eq]
  have h1 : (finAvg A (fun x => finAvg S (fun h => φ (x + h)))) ^ 2 ≤
      finAvg A (fun x => (finAvg S (fun h => φ (x + h))) ^ 2) :=
    sq_finAvg_le_finAvg_sq A _
  refine h1.trans (le_of_eq ?_)
  have hsq : ∀ x : G, (finAvg S (fun h => φ (x + h))) ^ 2 =
      finAvg S (fun h₁ => finAvg S (fun h₂ => φ (x + h₁) * φ (x + h₂))) := by
    intro x
    unfold finAvg
    rw [sq, div_mul_div_comm, Finset.sum_mul_sum]
    simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_assoc, mul_inv]
  calc
    finAvg A (fun x => (finAvg S (fun h => φ (x + h))) ^ 2)
        = finAvg A (fun x => finAvg S (fun h₁ => finAvg S (fun h₂ => φ (x + h₁) * φ (x + h₂)))) :=
          finAvg_congr fun x _ => hsq x
    _ = finAvg S (fun h₁ => finAvg A (fun x => finAvg S (fun h₂ => φ (x + h₁) * φ (x + h₂)))) :=
          finAvg_comm A S _
    _ = finAvg S (fun h₁ => finAvg S (fun h₂ => finAvg A (fun x => φ (x + h₁) * φ (x + h₂)))) :=
          finAvg_congr fun h₁ _ => finAvg_comm A S _
    _ = finAvg S (fun h₁ => finAvg S (fun h => finAvg A (fun y => φ y * φ (y + h)))) := by
          refine finAvg_congr fun h₁ hh₁ => ?_
          have hsub : finAvg S (fun h₂ => finAvg A (fun x => φ (x + h₁) * φ (x + h₂))) =
              finAvg S (fun h => finAvg A (fun x => φ (x + h₁) * φ (x + (h + h₁)))) :=
            (finAvg_shift_eq (hS_sub h₁ hh₁)
              (fun h₂ => finAvg A (fun x => φ (x + h₁) * φ (x + h₂)))).symm
          rw [hsub]
          refine finAvg_congr fun h _ => ?_
          have hinner : finAvg A (fun x => φ (x + h₁) * φ (x + (h + h₁))) =
              finAvg A (fun x => φ (x + h₁) * φ ((x + h₁) + h)) :=
            finAvg_congr fun x _ => by rw [show x + (h + h₁) = (x + h₁) + h by abel]
          rw [hinner]
          exact finAvg_shift_eq (hA_shift h₁ hh₁) (fun y => φ y * φ (y + h))
    _ = finAvg S (fun h => finAvg A (fun y => φ y * φ (y + h))) :=
          finAvg_const hS _

/-- `k`-fold multiplicative finite difference operator:
`Δ_k φ(x; h_0, ..., h_{k-1}) = ∏_{I ⊆ Fin k} φ(x + ∑_{i ∈ I} h_i)`. -/
def mulDiffOp {G : Type*} [AddCommMonoid G] (k : ℕ) (φ : G → ℝ) (x : G) (h : Fin k → G) : ℝ :=
  ∏ I : Finset (Fin k), φ (x + ∑ i ∈ I, h i)

theorem mulDiffOp_zero {G : Type*} [AddCommMonoid G] (φ : G → ℝ) (x : G) (h : Fin 0 → G) :
    mulDiffOp 0 φ x h = φ x := by
  unfold mulDiffOp
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext I
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Finset.eq_empty_of_isEmpty I
  rw [huniv, Finset.prod_singleton, Finset.sum_empty, add_zero]

theorem mulDiffOp_succ {G : Type*} [AddCommMonoid G] (k : ℕ) (φ : G → ℝ)
    (x : G) (h : Fin (k + 1) → G) :
    mulDiffOp (k + 1) φ x h =
      mulDiffOp k φ x (fun i => h i.castSucc) *
        mulDiffOp k φ (x + h (Fin.last k)) (fun i => h i.castSucc) := by
  unfold mulDiffOp
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Finset (Fin (k + 1))))
    (fun I => Fin.last k ∉ I)]
  congr 1
  · refine Finset.prod_bij (fun I _ => I.preimage Fin.castSucc (Fin.castSucc_injective k).injOn)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro I₁ hI₁ I₂ hI₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI₁ hI₂
      ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [hI₁, hI₂]
      · have hmem := Finset.ext_iff.mp heq i
        simpa only [Finset.mem_preimage] using hmem
    · intro J _
      refine ⟨J.map Fin.castSuccEmb, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castSuccEmb_apply]
        rintro ⟨i, _, hi⟩
        exact Fin.castSucc_ne_last i hi
      · ext i
        simp [Fin.castSucc_inj]
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      congr 1
      have hmap : (I.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).map
          Fin.castSuccEmb = I := by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Finset.mem_map, Fin.castSuccEmb_apply, hI, iff_false]
          rintro ⟨i, _, hi⟩
          exact Fin.castSucc_ne_last i hi
        · simp [Fin.castSucc_inj]
      conv_lhs => rw [← hmap]
      rw [Finset.sum_map]
      rfl
  · refine Finset.prod_bij (fun I _ => I.preimage Fin.castSucc (Fin.castSucc_injective k).injOn)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro I₁ hI₁ I₂ hI₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hI₁ hI₂
      ext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [hI₁, hI₂]
      · have hmem := Finset.ext_iff.mp heq i
        simpa only [Finset.mem_preimage] using hmem
    · intro J _
      refine ⟨insert (Fin.last k) (J.map Fin.castSuccEmb), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_insert,
          true_or]
      · ext i
        simp only [Finset.mem_preimage, Finset.mem_insert, Finset.mem_map,
          Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
        exact ⟨fun h => h.resolve_left (Fin.castSucc_ne_last i), Or.inr⟩
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hI
      congr 1
      have hmap : insert (Fin.last k)
          ((I.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).map Fin.castSuccEmb) = I := by
        ext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [hI]
        · simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_preimage,
            Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]
          exact ⟨fun h => h.resolve_left (Fin.castSucc_ne_last i), Or.inr⟩
      have hnotmem : Fin.last k ∉
          (I.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).map Fin.castSuccEmb := by
        simp only [Finset.mem_map, Fin.castSuccEmb_apply]
        rintro ⟨i, _, hi⟩
        exact Fin.castSucc_ne_last i hi
      conv_lhs => rw [← hmap]
      rw [Finset.sum_insert hnotmem, Finset.sum_map, ← add_assoc]
      rfl

/-- Splitting a finite average over `Fintype.piFinset S` on `Fin (k + 1)` into
the `Fin k` prefix and the last coordinate. -/
theorem finAvg_piFinset_succ {G : Type*} (k : ℕ) (S : Fin (k + 1) → Finset G)
    (F : (Fin (k + 1) → G) → ℝ) :
    finAvg (Fintype.piFinset S) F =
      finAvg (Fintype.piFinset (fun i : Fin k => S i.castSucc))
        (fun h' => finAvg (S (Fin.last k)) (fun a => F (Fin.snoc h' a))) := by
  unfold finAvg
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_assoc]
  have hcard : ((Fintype.piFinset S).card : ℝ) =
      ((S (Fin.last k)).card : ℝ) *
        ((Fintype.piFinset (fun i : Fin k => S i.castSucc)).card : ℝ) := by
    rw [Fintype.card_piFinset, Fintype.card_piFinset, Fin.prod_univ_castSucc]
    push_cast
    ring
  rw [hcard, mul_inv]
  congr 1
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun h _ => (Fin.init h, h (Fin.last k))) ?_ ?_ ?_ ?_
  · intro h hh
    rw [Fintype.mem_piFinset] at hh
    rw [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨fun i => hh i.castSucc, hh (Fin.last k)⟩
  · intro h₁ _ h₂ _ heq
    rw [Prod.mk.injEq] at heq
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · exact heq.2
    · exact congrFun heq.1 i
  · intro p hp
    rw [Finset.mem_product, Fintype.mem_piFinset] at hp
    refine ⟨Fin.snoc p.1 p.2, ?_, ?_⟩
    · rw [Fintype.mem_piFinset]
      intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa using hp.2
      · simpa using hp.1 i
    · ext
      · simp
      · simp
  · intro h _
    congr 1
    exact (Fin.snoc_init_self h).symm

/-- **Iterated Weyl–Cauchy–Schwarz inequality** (raw form, valid for all `k : ℕ`):
`(𝔼_{x ∈ A} φ(x))^(2^k) ≤ 𝔼_{h ∈ ∏ S_i} 𝔼_{x ∈ A} [Δ_k φ(x; h)]`. -/
theorem iter_cauchy_schwarz_raw {G : Type*} [AddCommGroup G]
    {A : Finset G} :
    ∀ (k : ℕ) (S : Fin k → Finset G)
      (_hS : ∀ i, (S i).Nonempty)
      (_hA_shift : ∀ i, ∀ h ∈ S i, ∀ x, x ∈ A ↔ x + h ∈ A)
      (_hS_sub : ∀ i, ∀ h₁ ∈ S i, ∀ h₂, h₂ ∈ S i ↔ h₂ + h₁ ∈ S i)
      (φ : G → ℝ),
      (finAvg A φ) ^ (2 ^ k) ≤
        finAvg (Fintype.piFinset S) (fun h => finAvg A (fun x => mulDiffOp k φ x h))
  | 0, S, _, _, _, φ => by
      have huniv : Fintype.piFinset S = {Fin.elim0} := by
        ext h
        simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
      rw [pow_zero, pow_one, huniv]
      change finAvg A φ ≤ (∑ h ∈ ({Fin.elim0} : Finset (Fin 0 → G)),
        finAvg A (fun x => mulDiffOp 0 φ x h)) / (({Fin.elim0} : Finset (Fin 0 → G)).card : ℝ)
      rw [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
      exact le_of_eq (finAvg_congr fun x _ => (mulDiffOp_zero φ x Fin.elim0).symm)
  | 1, S, hS, hA_shift, hS_sub, φ => by
      have hstep := step_weyl_cauchy_schwarz (hS 0) (hA_shift 0) (hS_sub 0) φ
      rw [pow_one]
      refine hstep.trans (le_of_eq ?_)
      rw [finAvg_piFinset_succ 0 S]
      have huniv0 : Fintype.piFinset (fun i : Fin 0 => S i.castSucc) = {Fin.elim0} := by
        ext h
        simp only [Fintype.mem_piFinset, Finset.mem_singleton]
        exact ⟨fun _ => funext fun i => i.elim0, fun _ i => i.elim0⟩
      rw [huniv0]
      change finAvg (S 0) (fun h => finAvg A (fun x => φ x * φ (x + h))) =
        (∑ h' ∈ ({Fin.elim0} : Finset (Fin 0 → G)),
          finAvg (S (Fin.last 0)) (fun a => finAvg A (fun x => mulDiffOp 1 φ x (Fin.snoc h' a)))) /
          (({Fin.elim0} : Finset (Fin 0 → G)).card : ℝ)
      rw [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, div_one]
      refine finAvg_congr fun a _ => finAvg_congr fun x _ => ?_
      rw [mulDiffOp_succ 0 φ x (Fin.snoc Fin.elim0 a), mulDiffOp_zero, mulDiffOp_zero,
        Fin.snoc_last]
  | k + 2, S, hS, hA_shift, hS_sub, φ => by
      let S' : Fin (k + 1) → Finset G := fun i => S i.castSucc
      have ih := iter_cauchy_schwarz_raw (k + 1) S'
        (fun i => hS i.castSucc)
        (fun i => hA_shift i.castSucc)
        (fun i => hS_sub i.castSucc) φ
      have hnonneg : 0 ≤ (finAvg A φ) ^ (2 ^ (k + 1)) := by
        rw [pow_succ', pow_mul]
        exact pow_nonneg (sq_nonneg _) _
      have hsq : (finAvg A φ) ^ (2 ^ (k + 2)) ≤
          (finAvg (Fintype.piFinset S') (fun h' => finAvg A (fun x => mulDiffOp (k + 1) φ x h'))) ^ 2 := by
        rw [pow_succ, pow_mul]
        exact pow_le_pow_left₀ hnonneg ih 2
      have hjensen :
          (finAvg (Fintype.piFinset S') (fun h' => finAvg A (fun x => mulDiffOp (k + 1) φ x h'))) ^ 2 ≤
            finAvg (Fintype.piFinset S')
              (fun h' => (finAvg A (fun x => mulDiffOp (k + 1) φ x h')) ^ 2) :=
        sq_finAvg_le_finAvg_sq _ _
      have hstep :
          finAvg (Fintype.piFinset S')
              (fun h' => (finAvg A (fun x => mulDiffOp (k + 1) φ x h')) ^ 2) ≤
            finAvg (Fintype.piFinset S')
              (fun h' => finAvg (S (Fin.last (k + 1)))
                (fun a => finAvg A (fun x =>
                  mulDiffOp (k + 1) φ x h' * mulDiffOp (k + 1) φ (x + a) h'))) :=
        finAvg_le_finAvg fun h' _ =>
          step_weyl_cauchy_schwarz (hS (Fin.last (k + 1)))
            (hA_shift (Fin.last (k + 1))) (hS_sub (Fin.last (k + 1)))
            (fun x => mulDiffOp (k + 1) φ x h')
      refine (hsq.trans hjensen).trans (hstep.trans (le_of_eq ?_))
      rw [finAvg_piFinset_succ (k + 1) S]
      refine finAvg_congr fun h' _ => finAvg_congr fun a _ => finAvg_congr fun x _ => ?_
      rw [mulDiffOp_succ (k + 1) φ x (Fin.snoc h' a)]
      simp

/-- **Repeated Weyl–Cauchy–Schwarz inequality** (CP20-Q4 §5B):
for every `k ≥ 1`,
`|𝔼_{x ∈ A} φ(x)|^(2^k) ≤ 𝔼_{h ∈ ∏ S_i} 𝔼_{x ∈ A} [Δ_k φ(x; h)]`. -/
theorem iter_cauchy_schwarz {G : Type*} [AddCommGroup G]
    {A : Finset G} {k : ℕ} (hk : 1 ≤ k) (S : Fin k → Finset G)
    (hS : ∀ i, (S i).Nonempty)
    (hA_shift : ∀ i, ∀ h ∈ S i, ∀ x, x ∈ A ↔ x + h ∈ A)
    (hS_sub : ∀ i, ∀ h₁ ∈ S i, ∀ h₂, h₂ ∈ S i ↔ h₂ + h₁ ∈ S i)
    (φ : G → ℝ) :
    |finAvg A φ| ^ (2 ^ k) ≤
      finAvg (Fintype.piFinset S) (fun h => finAvg A (fun x => mulDiffOp k φ x h)) := by
  have heven : Even (2 ^ k) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [add_comm, pow_succ']
    exact even_two_mul (2 ^ m)
  rw [heven.pow_abs]
  exact iter_cauchy_schwarz_raw k S hS hA_shift hS_sub φ

/-- Specialization of `iter_cauchy_schwarz` to finite additive subgroups `H_i` acting on
a translate-invariant finite set `A` (such as an affine subspace `G₀ + W` with `H_i ≤ W`). -/
theorem iter_cauchy_schwarz_subgroups {G : Type*} [AddCommGroup G] [Fintype G]
    {A : Finset G} {k : ℕ} (hk : 1 ≤ k) (H : Fin k → AddSubgroup G)
    (hA_shift : ∀ i, ∀ h ∈ H i, ∀ x, x ∈ A ↔ x + h ∈ A)
    (φ : G → ℝ) :
    |finAvg A φ| ^ (2 ^ k) ≤
      finAvg (Fintype.piFinset (fun i => (H i : Set G).toFinset))
        (fun h => finAvg A (fun x => mulDiffOp k φ x h)) := by
  refine iter_cauchy_schwarz hk (fun i => (H i : Set G).toFinset) ?_ ?_ ?_ φ
  · intro i
    exact ⟨0, by simp⟩
  · intro i h hh
    simp only [Set.mem_toFinset, SetLike.mem_coe] at hh
    exact hA_shift i h hh
  · intro i h₁ hh₁ h₂
    simp only [Set.mem_toFinset, SetLike.mem_coe] at hh₁ ⊢
    exact ⟨fun hh₂ => (H i).add_mem hh₂ hh₁,
      fun hadd => by simpa using (H i).sub_mem hadd hh₁⟩

/-- General `k`-fold additive finite difference operator
`diffOp k f x h = ∑_{I ⊆ Fin k} f(x + ∑_{i ∈ I} h_i)`.
In characteristic two, addition and subtraction coincide, so this is the exact
`k`-fold finite difference. -/
def diffOp {G R : Type*} [AddCommMonoid G] [AddCommMonoid R]
    (k : ℕ) (f : G → R) (x : G) (h : Fin k → G) : R :=
  ∑ I : Finset (Fin k), f (x + ∑ i ∈ I, h i)

theorem diffOp_zero {G R : Type*} [AddCommMonoid G] [AddCommMonoid R]
    (f : G → R) (x : G) (h : Fin 0 → G) :
    diffOp 0 f x h = f x := by
  unfold diffOp
  have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext I
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Finset.eq_empty_of_isEmpty I
  rw [huniv, Finset.sum_singleton, Finset.sum_empty, add_zero]

/-- Multiplicative `k`-fold difference of `ψ ∘ P` equals `ψ` of the additive `k`-fold
difference `diffOp k P`. -/
theorem mulDiffOp_psi_eq {G : Type*} {K : Type} [AddCommMonoid G]
    [Field K] [Fintype K] [CharP K 2]
    (k : ℕ) (P : G → K) (x : G) (h : Fin k → G) :
    mulDiffOp k (fun y => (psi (P y) : ℝ)) x h = (psi (diffOp k P x h) : ℝ) := by
  unfold mulDiffOp diffOp
  have hprod : ∀ (T : Finset (Finset (Fin k))),
      ∏ I ∈ T, psi (P (x + ∑ i ∈ I, h i)) = psi (∑ I ∈ T, P (x + ∑ i ∈ I, h i)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [psi_zero]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, psi_add, ih]
  rw [← Int.cast_prod, hprod]

/-- Repeated Weyl–Cauchy–Schwarz specialized to the canonical characteristic-2
additive character `ψ ∘ P`. -/
theorem iter_cauchy_schwarz_psi {G : Type*} {K : Type} [AddCommGroup G]
    [Field K] [Fintype K] [CharP K 2]
    {A : Finset G} {k : ℕ} (hk : 1 ≤ k) (S : Fin k → Finset G)
    (hS : ∀ i, (S i).Nonempty)
    (hA_shift : ∀ i, ∀ h ∈ S i, ∀ x, x ∈ A ↔ x + h ∈ A)
    (hS_sub : ∀ i, ∀ h₁ ∈ S i, ∀ h₂, h₂ ∈ S i ↔ h₂ + h₁ ∈ S i)
    (P : G → K) :
    |finAvg A (fun x => (psi (P x) : ℝ))| ^ (2 ^ k) ≤
      finAvg (Fintype.piFinset S)
        (fun h => finAvg A (fun x => (psi (diffOp k P x h) : ℝ))) := by
  have h := iter_cauchy_schwarz hk S hS hA_shift hS_sub (fun x => (psi (P x) : ℝ))
  refine h.trans (le_of_eq ?_)
  exact finAvg_congr fun h' _ => finAvg_congr fun x _ => mulDiffOp_psi_eq k P x h'

/-- Abstract averaging bound (CP20-Q4 §5B "Averaging"):
if `|φ x| ≤ 1` for all `x`, and the average over the first direction `S 0`
vanishes whenever all remaining increments `h i` (`i ≠ 0`) are nonzero, then
`|𝔼_{x ∈ A} φ(x)|^(2^k) ≤ ∑_{i ≠ 0} (1 / |S_i|)`. -/
theorem iter_cauchy_schwarz_vanish_bound {G : Type*} [AddCommGroup G]
    {A : Finset G} {k : ℕ} (S : Fin (k + 1) → Finset G)
    (hS : ∀ i, (S i).Nonempty)
    (hA_shift : ∀ i, ∀ h ∈ S i, ∀ x, x ∈ A ↔ x + h ∈ A)
    (hS_sub : ∀ i, ∀ h₁ ∈ S i, ∀ h₂, h₂ ∈ S i ↔ h₂ + h₁ ∈ S i)
    (φ : G → ℝ) (hφ : ∀ x, |φ x| ≤ 1)
    (hvanish : ∀ h' : Fin k → G, (∀ i, h' i ∈ S i.succ) → (∀ i, h' i ≠ 0) →
      finAvg (S 0) (fun h₀ => finAvg A (fun x => mulDiffOp (k + 1) φ x (Fin.cons h₀ h'))) = 0) :
    |finAvg A φ| ^ (2 ^ (k + 1)) ≤ ∑ i : Fin k, (1 : ℝ) / ((S i.succ).card : ℝ) := by
  have hcs := iter_cauchy_schwarz (Nat.succ_pos k) S hS hA_shift hS_sub φ
  refine hcs.trans ?_
  -- Re-index `Fin (k + 1) → G` as `G × (Fin k → G)` via `(h 0, fun i => h i.succ)`.
  let S' : Fin k → Finset G := fun i => S i.succ
  let innerAvg : (Fin (k + 1) → G) → ℝ :=
    fun h => finAvg A (fun x => mulDiffOp (k + 1) φ x h)
  have hsplit : finAvg (Fintype.piFinset S) innerAvg =
      finAvg (Fintype.piFinset S')
        (fun h' => finAvg (S 0) (fun h₀ => innerAvg (Fin.cons h₀ h'))) := by
    unfold finAvg
    simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_assoc]
    have hcard : ((Fintype.piFinset S).card : ℝ) =
        ((S 0).card : ℝ) * ((Fintype.piFinset S').card : ℝ) := by
      rw [Fintype.card_piFinset, Fintype.card_piFinset, Fin.prod_univ_succ]
      push_cast
      rfl
    rw [hcard, mul_inv]
    congr 1
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun h _ => (Fin.tail h, h 0)) ?_ ?_ ?_ ?_
    · intro h hh
      rw [Fintype.mem_piFinset] at hh
      rw [Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨fun i => hh i.succ, hh 0⟩
    · intro h₁ _ h₂ _ heq
      rw [Prod.mk.injEq] at heq
      funext j
      refine Fin.cases heq.2 (fun i => congrFun heq.1 i) j
    · intro p hp
      rw [Finset.mem_product, Fintype.mem_piFinset] at hp
      refine ⟨Fin.cons p.2 p.1, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro j
        refine Fin.cases hp.2 (fun i => hp.1 i) j
      · ext
        · simp
        · simp
    · intro h _
      congr 1
      exact (Fin.cons_self_tail h).symm
  change finAvg (Fintype.piFinset S) innerAvg ≤ _
  rw [hsplit]
  -- Pointwise bound by indicator `∃ i, h' i = 0`.
  have hterm_le : ∀ h' ∈ Fintype.piFinset S',
      finAvg (S 0) (fun h₀ => finAvg A (fun x => mulDiffOp (k + 1) φ x (Fin.cons h₀ h'))) ≤
        ∑ i : Fin k, if h' i = 0 then (1 : ℝ) else 0 := by
    intro h' hh'
    by_cases hnz : ∀ i : Fin k, h' i ≠ 0
    · rw [hvanish h' (Fintype.mem_piFinset.mp hh') hnz]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    · push Not at hnz
      obtain ⟨i₀, hi₀⟩ := hnz
      have hmul_le : ∀ h₀ x, mulDiffOp (k + 1) φ x (Fin.cons h₀ h') ≤ 1 := by
        intro h₀ x
        have habs : |mulDiffOp (k + 1) φ x (Fin.cons h₀ h')| ≤ 1 := by
          unfold mulDiffOp
          rw [Finset.abs_prod]
          have hprod_le : ∀ T : Finset (Finset (Fin (k + 1))),
              ∏ I ∈ T, |φ (x + ∑ i ∈ I, Fin.cons h₀ h' i)| ≤ 1 := by
            intro T
            induction T using Finset.induction_on with
            | empty => simp
            | insert a s ha ih =>
              rw [Finset.prod_insert ha]
              calc
                |φ (x + ∑ i ∈ a, Fin.cons h₀ h' i)| * ∏ I ∈ s, |φ (x + ∑ i ∈ I, Fin.cons h₀ h' i)|
                    ≤ 1 * 1 := mul_le_mul (hφ _) ih (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                      zero_le_one
                _ = 1 := one_mul 1
          exact hprod_le Finset.univ
        exact (le_abs_self _).trans habs
      have havg_le1 :
          finAvg (S 0) (fun h₀ => finAvg A (fun x => mulDiffOp (k + 1) φ x (Fin.cons h₀ h'))) ≤ 1 := by
        have h1 : finAvg (S 0)
            (fun h₀ => finAvg A (fun x => mulDiffOp (k + 1) φ x (Fin.cons h₀ h'))) ≤
            finAvg (S 0) (fun _ => (1 : ℝ)) := by
          refine finAvg_le_finAvg fun h₀ _ => ?_
          by_cases hA : A.Nonempty
          · exact (finAvg_le_finAvg fun x _ => hmul_le h₀ x).trans (le_of_eq (finAvg_const hA 1))
          · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
            simp [finAvg]
        exact h1.trans (le_of_eq (finAvg_const (hS 0) 1))
      have hone_le : (1 : ℝ) ≤ ∑ i : Fin k, if h' i = 0 then (1 : ℝ) else 0 := by
        calc
          (1 : ℝ) = if h' i₀ = 0 then (1 : ℝ) else 0 := by simp [hi₀]
          _ ≤ ∑ i : Fin k, if h' i = 0 then (1 : ℝ) else 0 :=
            Finset.single_le_sum (f := fun i => if h' i = 0 then (1 : ℝ) else 0)
              (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i₀)
      exact havg_le1.trans hone_le
  refine (finAvg_le_finAvg hterm_le).trans ?_
  unfold finAvg
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← div_eq_mul_inv]
  -- Count `h' ∈ piFinset S'` with `h' i = 0`: at most `∏_{j ≠ i} |S' j|`.
  have hcard_pos : ∀ j : Fin k, 0 < (S' j).card := fun j => Finset.card_pos.mpr (hS j.succ)
  have hpi_card : (Fintype.piFinset S').card =
      (S' i).card * ∏ j ∈ Finset.univ.erase i, (S' j).card := by
    rw [Fintype.card_piFinset, Finset.mul_prod_erase Finset.univ (fun j => (S' j).card)
      (Finset.mem_univ i)]
  have hcount :
      (∑ h' ∈ Fintype.piFinset S', if h' i = 0 then (1 : ℝ) else 0) ≤
        ((∏ j ∈ Finset.univ.erase i, (S' j).card : ℕ) : ℝ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    exact_mod_cast (show ((Fintype.piFinset S').filter (fun h' => h' i = 0)).card ≤
        ∏ j ∈ Finset.univ.erase i, (S' j).card by
      let T : Finset (Fin k → G) := Fintype.piFinset (Function.update S' i {0})
      have hsub : (Fintype.piFinset S').filter (fun h' => h' i = 0) ⊆ T := by
        intro h' hh'
        rw [Finset.mem_filter, Fintype.mem_piFinset] at hh'
        rw [Fintype.mem_piFinset]
        intro j
        by_cases hji : j = i
        · subst hji
          simp [hh'.2]
        · rw [Function.update_of_ne hji]
          exact hh'.1 j
      refine (Finset.card_le_card hsub).trans (le_of_eq ?_)
      rw [Fintype.card_piFinset,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        Function.update_self, Finset.card_singleton, one_mul]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])
  have hpos_i : (0 : ℝ) < ((S' i).card : ℝ) := Nat.cast_pos.mpr (hcard_pos i)
  have hpos_rest : (0 : ℝ) < ((∏ j ∈ Finset.univ.erase i, (S' j).card : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun j _ => hcard_pos j
  rw [hpi_card, Nat.cast_mul, div_le_div_iff₀ (mul_pos hpos_i hpos_rest) hpos_i]
  nlinarith

end IteratedCauchySchwarz

/-! ### Section 2: Characteristic-2 `k`-fold differences, popcount cancellation, and eq. (14) -/

section CharTwoHighDiff

/-- Characteristic-2 Frobenius linearity for finite sums and 2-power exponents. -/
theorem sum_pow_two_pow {ι R : Type*} [CommSemiring R] [CharP R 2]
    (s : Finset ι) (f : ι → R) (b : ℕ) :
    (∑ i ∈ s, f i) ^ (2 ^ b) = ∑ i ∈ s, (f i) ^ (2 ^ b) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (pow_ne_zero b (by decide : (2 : ℕ) ≠ 0))]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two_pow, ih]

/-- **Missing-coordinate cancellation in characteristic two**:
if `F : Finset (Fin k) → R` is independent of membership of some coordinate `j : Fin k`,
then `∑ S : Finset (Fin k), F S = 0`. -/
theorem char2_sum_finset_eq_zero_of_indep {R : Type*} [CommRing R] [CharP R 2]
    {k : ℕ} (j : Fin k) (F : Finset (Fin k) → R)
    (hindep : ∀ S : Finset (Fin k), j ∉ S → F (insert j S) = F S) :
    ∑ S : Finset (Fin k), F S = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset (Fin k)))
    (fun S => j ∈ S)]
  have hpair : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => j ∈ S), F S =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => j ∉ S), F S := by
    refine Finset.sum_bij (fun S _ => S.erase j) ?_ ?_ ?_ ?_
    · intro S _
      simp
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁, ← Finset.insert_erase hS₂, heq]
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      exact ⟨insert j T, by simp, Finset.erase_insert hT⟩
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      conv_lhs => rw [← Finset.insert_erase hS]
      exact hindep (S.erase j) (Finset.notMem_erase j S)
  rw [hpair, CharTwo.add_self_eq_zero]

/-- The finite set of active binary bit positions of `r : ℕ`. -/
def bitSupport (r : ℕ) : Finset ℕ :=
  (Finset.range r).filter fun b => r.testBit b = true

/-- Binary popcount (Hamming weight) of `r : ℕ`. -/
def popCount (r : ℕ) : ℕ :=
  (bitSupport r).card

theorem mem_bitSupport_iff (r b : ℕ) : b ∈ bitSupport r ↔ r.testBit b = true := by
  unfold bitSupport
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_contra hge
  have hlt : r < 2 ^ b :=
    lt_of_lt_of_le (Nat.lt_two_pow_self (n := r)) (Nat.pow_le_pow_right (by decide) (by omega))
  have hf : r.testBit b = false := Nat.testBit_eq_false_of_lt hlt
  rw [hf] at h
  exact Bool.false_ne_true h

theorem bitSupport_zero : bitSupport 0 = ∅ := by
  ext b
  simp [mem_bitSupport_iff]

/-- Exact binary reconstruction: `∑ b ∈ bitSupport r, 2 ^ b = r`. -/
theorem sum_two_pow_bitSupport (r : ℕ) : ∑ b ∈ bitSupport r, 2 ^ b = r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hr : r = 0
    · subst hr
      simp [bitSupport_zero]
    · set q := r / 2
      have hq_lt : q < r := Nat.div_lt_self (Nat.pos_of_ne_zero hr) (by decide)
      have hih := ih q hq_lt
      have htest_succ : ∀ i : ℕ, r.testBit (i + 1) = q.testBit i := by
        intro i
        rw [Nat.testBit_succ]
      have htest_zero : r.testBit 0 = true ↔ r % 2 = 1 := by
        simp [Nat.testBit_zero]
      have hsplit : bitSupport r =
          (if r % 2 = 1 then {0} else ∅) ∪ (bitSupport q).image (· + 1) := by
        ext b
        cases b with
        | zero =>
          simp only [mem_bitSupport_iff, Finset.mem_union, Finset.mem_image,
            Nat.succ_ne_zero, and_false, exists_false, or_false]
          split_ifs with hmod
          · simp [htest_zero.mpr hmod]
          · simp only [Finset.notMem_empty, iff_false]
            intro ht
            exact hmod (htest_zero.mp ht)
        | succ i =>
          simp only [mem_bitSupport_iff, htest_succ, Finset.mem_union, Finset.mem_image,
            Nat.succ.injEq, exists_eq_right]
          split_ifs with hmod
          · simp
          · simp
      have hdisj : Disjoint (if r % 2 = 1 then ({0} : Finset ℕ) else ∅)
          ((bitSupport q).image (· + 1)) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        rw [Finset.mem_image] at hb2
        obtain ⟨i, _, rfl⟩ := hb2
        split_ifs at hb1 with hmod
        · simp at hb1
        · simp at hb1
      rw [hsplit, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => Nat.succ.inj h)]
      have himg : ∑ i ∈ bitSupport q, 2 ^ (i + 1) = 2 * ∑ i ∈ bitSupport q, 2 ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_succ']
      rw [himg, hih]
      split_ifs with hmod
      · simp only [Finset.sum_singleton, pow_zero]
        omega
      · simp only [Finset.sum_empty, zero_add]
        omega

/-- Binary power factorization: `t^r = ∏ b ∈ bitSupport r, t^(2^b)`. -/
theorem pow_eq_prod_bitSupport {R : Type*} [CommMonoid R] (t : R) (r : ℕ) :
    t ^ r = ∏ b ∈ bitSupport r, t ^ (2 ^ b) := by
  rw [Finset.prod_pow_eq_pow_sum, sum_two_pow_bitSupport]

theorem sum_two_pow_range (k : ℕ) : ∑ b ∈ Finset.range k, 2 ^ b = 2 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

theorem bitSupport_subset_range_of_lt {r k : ℕ} (hr : r < 2 ^ k) :
    bitSupport r ⊆ Finset.range k := by
  intro b hb
  rw [mem_bitSupport_iff] at hb
  rw [Finset.mem_range]
  by_contra hge
  have hlt : r < 2 ^ b := lt_of_lt_of_le hr (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Nat.testBit_eq_false_of_lt hlt] at hb
  exact Bool.false_ne_true hb

/-- If `r < 2^k - 1`, then `popCount r < k`. -/
theorem popCount_lt_of_lt_two_pow_sub_one {r k : ℕ} (hr : r < 2 ^ k - 1) :
    popCount r < k := by
  have hlt : r < 2 ^ k := lt_of_lt_of_le hr (Nat.sub_le _ _)
  have hsub : bitSupport r ⊆ Finset.range k := bitSupport_subset_range_of_lt hlt
  have hne : bitSupport r ≠ Finset.range k := by
    intro heq
    have hsum := sum_two_pow_bitSupport r
    rw [heq, sum_two_pow_range] at hsum
    omega
  have hssub : bitSupport r ⊂ Finset.range k := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  simpa [popCount] using Finset.card_lt_card hssub

/-- At the critical exponent `2^k - 1`, all `k` low bits are active: `bitSupport (2^k - 1) = range k`. -/
theorem bitSupport_two_pow_sub_one (k : ℕ) :
    bitSupport (2 ^ k - 1) = Finset.range k := by
  have hlt : 2 ^ k - 1 < 2 ^ k := Nat.sub_lt (Nat.pos_of_ne_zero (by positivity)) (by decide)
  have hsub : bitSupport (2 ^ k - 1) ⊆ Finset.range k := bitSupport_subset_range_of_lt hlt
  by_contra hne
  have hssub : bitSupport (2 ^ k - 1) ⊂ Finset.range k := ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
  obtain ⟨c, hc_mem, hc_notmem⟩ := Finset.exists_of_ssubset hssub
  have hle : ∑ b ∈ bitSupport (2 ^ k - 1), 2 ^ b + 2 ^ c ≤ ∑ b ∈ Finset.range k, 2 ^ b := by
    have hsub' : insert c (bitSupport (2 ^ k - 1)) ⊆ Finset.range k :=
      Finset.insert_subset hc_mem hsub
    have hsum_le := Finset.sum_le_sum_of_subset (f := fun b => 2 ^ b) hsub'
    rw [Finset.sum_insert hc_notmem, add_comm] at hsum_le
    exact hsum_le
  rw [sum_two_pow_bitSupport, sum_two_pow_range] at hle
  have hpos : 0 < 2 ^ c := by positivity
  omega

theorem popCount_two_pow_sub_one (k : ℕ) : popCount (2 ^ k - 1) = k := by
  simp [popCount, bitSupport_two_pow_sub_one]

/-- Helper value map `Option (Fin k) → R`: `none ↦ x`, `some i ↦ h i`. -/
private def optVal {R : Type*} {k : ℕ} (x : R) (h : Fin k → R) : Option (Fin k) → R
  | none => x
  | some i => h i

/-- Helper predicate: `none` is always active, `some i` is active iff `i ∈ S`. -/
private def optMem {k : ℕ} (S : Finset (Fin k)) : Option (Fin k) → Prop
  | none => True
  | some i => i ∈ S

/-- Support of `g : B → Option (Fin k)` inside `Fin k`: all `i` hit by `some i = g b`. -/
private def optSupp {B : Type*} [Fintype B] {k : ℕ} (g : B → Option (Fin k)) : Finset (Fin k) :=
  Finset.univ.filter fun i => ∃ b : B, g b = some i

private theorem forall_optMem_iff_optSupp_subset {B : Type*} [Fintype B] {k : ℕ}
    (g : B → Option (Fin k)) (S : Finset (Fin k)) :
    (∀ b : B, optMem S (g b)) ↔ optSupp g ⊆ S := by
  constructor
  · intro h i hi
    simp only [optSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨b, hb⟩ := hi
    have hmb := h b
    rw [hb] at hmb
    exact hmb
  · intro hsub b
    cases hg : g b with
    | none => trivial
    | some i =>
      exact hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, hg⟩)

/-- **Master multilinear expansion of `diffOp k` on `t ↦ ∏_{b ∈ B} t^(2^b)`** in characteristic 2:
every assignment `g : B → Option (Fin k)` whose support misses some coordinate `j : Fin k`
cancels to `0`, leaving only assignments with `optSupp g = Finset.univ`. -/
theorem char2_prod_two_pow_diffOp {R : Type*} [CommRing R] [CharP R 2]
    (k : ℕ) (B : Finset ℕ) (x : R) (h : Fin k → R) :
    diffOp k (fun t => ∏ b ∈ B, t ^ (2 ^ b)) x h =
      ∑ g : ↥B → Option (Fin k),
        if optSupp g = Finset.univ then ∏ b : ↥B, (optVal x h (g b)) ^ (2 ^ (b : ℕ)) else 0 := by
  unfold diffOp
  have hfactor : ∀ (S : Finset (Fin k)) (b : ℕ),
      (x + ∑ i ∈ S, h i) ^ (2 ^ b) =
        ∑ o : Option (Fin k), if optMem S o then (optVal x h o) ^ (2 ^ b) else 0 := by
    intro S b
    rw [add_pow_two_pow, sum_pow_two_pow, Fintype.sum_option]
    simp only [optMem, optVal, ↓reduceIte]
    congr 1
    rw [← Finset.univ_inter S, ← Finset.sum_ite_mem]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S <;> simp [hi]
  have hterm : ∀ S : Finset (Fin k),
      (∏ b ∈ B, (x + ∑ i ∈ S, h i) ^ (2 ^ b)) =
        ∑ g : ↥B → Option (Fin k),
          if optSupp g ⊆ S then ∏ b : ↥B, (optVal x h (g b)) ^ (2 ^ (b : ℕ)) else 0 := by
    intro S
    rw [← Finset.prod_coe_sort B (fun b => (x + ∑ i ∈ S, h i) ^ (2 ^ b))]
    simp_rw [hfactor S]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases hall : ∀ b : ↥B, optMem S (g b)
    · have hsub : optSupp g ⊆ S := (forall_optMem_iff_optSupp_subset g S).mp hall
      rw [ite_eq_left hsub]
      exact Finset.prod_congr rfl fun b _ => ite_eq_left (hall b)
    · have hnsub : ¬ optSupp g ⊆ S := fun hs => hall ((forall_optMem_iff_optSupp_subset g S).mpr hs)
      rw [ite_eq_right hnsub]
      push Not at hall
      obtain ⟨b₀, hb₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ b₀) (ite_eq_right hb₀)
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hfull : optSupp g = Finset.univ
  · rw [ite_eq_left hfull, hfull]
    rw [Finset.sum_eq_single (Finset.univ : Finset (Fin k))]
    · simp
    · intro S _ hSne
      have hnsub : ¬ (Finset.univ : Finset (Fin k)) ⊆ S := fun hs =>
        hSne (Finset.eq_univ_iff_forall.mpr fun i => hs (Finset.mem_univ i))
      exact ite_eq_right hnsub
    · intro h
      exact (h (Finset.mem_univ _)).elim
  · rw [ite_eq_right hfull]
    have hex : ∃ j : Fin k, j ∉ optSupp g := by
      by_contra hall
      push Not at hall
      exact hfull (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨j, hj⟩ := hex
    refine char2_sum_finset_eq_zero_of_indep j _ fun S _ => ?_
    have hiff : optSupp g ⊆ insert j S ↔ optSupp g ⊆ S := by
      constructor
      · intro hsub i hi
        have hmem := hsub hi
        rw [Finset.mem_insert] at hmem
        exact hmem.resolve_left fun hji => hj (hji ▸ hi)
      · exact fun hsub => hsub.trans (Finset.subset_insert j S)
    simp [hiff]

/-- **Binary popcount cancellation theorem (CP20-Q4 §5B)**:
in any commutative ring `R` of characteristic two, if `popCount r < k`, then
`diffOp k (fun t => t ^ r) x h = 0`. -/
theorem char2_pow_diff_eq_zero_of_popcount_lt {R : Type*} [CommRing R] [CharP R 2]
    {k r : ℕ} (hr : popCount r < k) (x : R) (h : Fin k → R) :
    diffOp k (fun t => t ^ r) x h = 0 := by
  have hfun : (fun t : R => t ^ r) = fun t => ∏ b ∈ bitSupport r, t ^ (2 ^ b) :=
    funext fun t => pow_eq_prod_bitSupport t r
  rw [hfun, char2_prod_two_pow_diffOp]
  refine Finset.sum_eq_zero fun g _ => ?_
  have hne : optSupp g ≠ Finset.univ := by
    intro heq
    have hcard_le : (optSupp g).card ≤ (bitSupport r).card := by
      have hsub : optSupp g ⊆ Finset.univ.image (fun b : ↥(bitSupport r) =>
          (g b).getD ⟨0, by omega⟩) := by
        intro i hi
        simp only [optSupp, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨b, hb⟩ := hi
        exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, by simp [hb]⟩
      refine (Finset.card_le_card hsub).trans ?_
      refine Finset.card_image_le.trans ?_
      simp
    rw [heq, Finset.card_univ, Fintype.card_fin] at hcard_le
    exact (not_le_of_gt hr) hcard_le
  exact ite_eq_right hne

/-- Corollary: every exponent `r < 2^k - 1` is annihilated by the `k`-fold characteristic-2
difference operator. -/
theorem char2_pow_diff_eq_zero_of_lt_two_pow_sub_one {R : Type*} [CommRing R] [CharP R 2]
    {k r : ℕ} (hr : r < 2 ^ k - 1) (x : R) (h : Fin k → R) :
    diffOp k (fun t => t ^ r) x h = 0 :=
  char2_pow_diff_eq_zero_of_popcount_lt (popCount_lt_of_lt_two_pow_sub_one hr) x h

/-- **Critical-exponent permanent formula (CP20-Q4, eq. (14))**:
at `r = 2^k - 1`, the `k`-fold characteristic-2 difference of `t ↦ t^(2^k - 1)` is
`∑ π : Equiv.Perm (Fin k), ∏ i : Fin k, (h (π i)) ^ (2 ^ (i : ℕ))`. -/
theorem char2_pow_diff_critical {R : Type*} [CommRing R] [CharP R 2]
    (k : ℕ) (x : R) (h : Fin k → R) :
    diffOp k (fun t => t ^ (2 ^ k - 1)) x h =
      ∑ π : Equiv.Perm (Fin k), ∏ i : Fin k, (h (π i)) ^ (2 ^ (i : ℕ)) := by
  have hfun : (fun t : R => t ^ (2 ^ k - 1)) =
      fun t => ∏ b ∈ Finset.range k, t ^ (2 ^ b) := by
    funext t
    rw [pow_eq_prod_bitSupport, bitSupport_two_pow_sub_one]
  rw [hfun, char2_prod_two_pow_diffOp]
  rw [← Finset.sum_filter]
  -- Bijection between `{g : ↥(range k) → Option (Fin k) | optSupp g = univ}` and `Equiv.Perm (Fin k)`.
  let e : ↥(Finset.range k) ≃ Fin k :=
    { toFun := fun b => ⟨b.1, Finset.mem_range.mp b.2⟩
      invFun := fun i => ⟨i.1, Finset.mem_range.mpr i.2⟩
      left_inv := fun b => by ext; rfl
      right_inv := fun i => by ext; rfl }
  symm
  refine Finset.sum_bij (fun (π : Equiv.Perm (Fin k)) _ => fun b : ↥(Finset.range k) => some (π (e b)))
    ?_ ?_ ?_ ?_
  · intro π _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    ext i
    simp only [optSupp, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Option.some.injEq]
    exact ⟨e.symm (π.symm i), by simp⟩
  · intro π₁ _ π₂ _ heq
    ext i
    have hi := congrFun heq (e.symm i)
    simp only [Equiv.apply_symm_apply, Option.some.injEq] at hi
    exact congrArg Fin.val hi
  · intro g hg
    rw [Finset.mem_filter] at hg
    have hsupp := hg.2
    -- Every `i : Fin k` has a preimage `b` with `g b = some i`.
    have hhit : ∀ i : Fin k, ∃ b : ↥(Finset.range k), g b = some i := by
      intro i
      have hi : i ∈ optSupp g := hsupp ▸ Finset.mem_univ i
      simpa [optSupp] using hi
    -- Hence `g b` is never `none`, because the fiber of `some` already has size `k = |range k|`.
    choose pre hpre using hhit
    have hpre_inj : Function.Injective pre := by
      intro i₁ i₂ heq
      have h1 := hpre i₁
      rw [heq, hpre i₂] at h1
      exact Option.some.inj h1.symm
    have hpre_bij : Function.Bijective pre := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨hpre_inj, by simp⟩
    let preEquiv : Fin k ≃ ↥(Finset.range k) := Equiv.ofBijective pre hpre_bij
    let π : Equiv.Perm (Fin k) := e.symm.trans preEquiv.symm
    refine ⟨π, Finset.mem_univ _, ?_⟩
    funext b
    change some (preEquiv.symm (e.symm (e b))) = g b
    rw [Equiv.symm_apply_apply]
    have hpb := hpre (preEquiv.symm b)
    have hpre_eq : pre (preEquiv.symm b) = b := preEquiv.apply_symm_apply b
    rw [hpre_eq] at hpb
    exact hpb.symm
  · intro π _
    refine Fintype.prod_equiv e.symm _ _ fun i => ?_
    simp only [e, optVal, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]

/-- The critical `k`-fold difference is independent of the base point `x`. -/
theorem char2_pow_diff_critical_indep_x {R : Type*} [CommRing R] [CharP R 2]
    (k : ℕ) (x₁ x₂ : R) (h : Fin k → R) :
    diffOp k (fun t => t ^ (2 ^ k - 1)) x₁ h = diffOp k (fun t => t ^ (2 ^ k - 1)) x₂ h := by
  rw [char2_pow_diff_critical, char2_pow_diff_critical]

/-- The critical `k`-fold difference is additive in each increment `h j` (CP20-Q4 §5B). -/
theorem char2_pow_diff_critical_add_update {R : Type*} [CommRing R] [CharP R 2]
    (k : ℕ) (x : R) (h : Fin k → R) (j : Fin k) (a b : R) :
    diffOp k (fun t => t ^ (2 ^ k - 1)) x (Function.update h j (a + b)) =
      diffOp k (fun t => t ^ (2 ^ k - 1)) x (Function.update h j a) +
        diffOp k (fun t => t ^ (2 ^ k - 1)) x (Function.update h j b) := by
  simp_rw [char2_pow_diff_critical]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  let i₀ : Fin k := π.symm j
  have hi₀ : π i₀ = j := π.apply_symm_apply j
  have hsplit : ∀ c : R,
      ∏ i : Fin k, (Function.update h j c (π i)) ^ (2 ^ (i : ℕ)) =
        c ^ (2 ^ (i₀ : ℕ)) * ∏ i ∈ Finset.univ.erase i₀, (h (π i)) ^ (2 ^ (i : ℕ)) := by
    intro c
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hi₀, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    have hne : π i ≠ j := fun hpi =>
      Finset.ne_of_mem_erase hi (π.injective (hpi.trans hi₀.symm))
    rw [Function.update_of_ne hne]
  rw [hsplit (a + b), hsplit a, hsplit b, add_pow_two_pow, add_mul]

/-- The critical `k`-fold difference vanishes if any increment `h j` is `0`. -/
theorem char2_pow_diff_critical_zero_update {R : Type*} [CommRing R] [CharP R 2]
    (k : ℕ) (x : R) (h : Fin k → R) (j : Fin k) :
    diffOp k (fun t => t ^ (2 ^ k - 1)) x (Function.update h j 0) = 0 := by
  rw [char2_pow_diff_critical]
  refine Finset.sum_eq_zero fun π _ => ?_
  refine Finset.prod_eq_zero (Finset.mem_univ (π.symm j)) ?_
  rw [π.apply_symm_apply, Function.update_self,
    zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]

end CharTwoHighDiff

/-! ### Section 3: Strict rearrangement inequality with unique leading term -/

section StrictRearrangement

/-- Restrict a permutation `σ` of `Fin (k + 1)` fixing `Fin.last k` to `Fin k`. -/
private def permRestrictLast {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (hσ : σ (Fin.last k) = Fin.last k) : Equiv.Perm (Fin k) where
  toFun i := ⟨(σ i.castSucc).val, by
    have hne : σ i.castSucc ≠ Fin.last k := fun heq =>
      Fin.castSucc_ne_last i (σ.injective (heq.trans hσ.symm))
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ i.castSucc).isLt) (fun h => hne (Fin.ext h))⟩
  invFun i := ⟨(σ.symm i.castSucc).val, by
    have hsymm : σ.symm (Fin.last k) = Fin.last k := by
      exact σ.injective (by rw [σ.apply_symm_apply, hσ])
    have hne : σ.symm i.castSucc ≠ Fin.last k := fun heq =>
      Fin.castSucc_ne_last i (σ.symm.injective (heq.trans hsymm.symm))
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ.symm i.castSucc).isLt)
      (fun h => hne (Fin.ext h))⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have h1 : Fin.castSucc (⟨(σ i.castSucc).val, by
        have hne : σ i.castSucc ≠ Fin.last k := fun heq =>
          Fin.castSucc_ne_last i (σ.injective (heq.trans hσ.symm))
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ i.castSucc).isLt)
          (fun h => hne (Fin.ext h))⟩ : Fin k) = σ i.castSucc :=
      Fin.ext rfl
    rw [h1, σ.symm_apply_apply]
    rfl
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hsymm : σ.symm (Fin.last k) = Fin.last k :=
      σ.injective (by rw [σ.apply_symm_apply, hσ])
    have h1 : Fin.castSucc (⟨(σ.symm i.castSucc).val, by
        have hne : σ.symm i.castSucc ≠ Fin.last k := fun heq =>
          Fin.castSucc_ne_last i (σ.symm.injective (heq.trans hsymm.symm))
        exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ.symm i.castSucc).isLt)
          (fun h => hne (Fin.ext h))⟩ : Fin k) = σ.symm i.castSucc :=
      Fin.ext rfl
    rw [h1, σ.apply_symm_apply]
    rfl

private theorem permRestrictLast_castSucc {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (hσ : σ (Fin.last k) = Fin.last k) (i : Fin k) :
    (permRestrictLast σ hσ i).castSucc = σ i.castSucc :=
  Fin.ext rfl

private theorem permRestrictLast_eq_one_iff {k : ℕ} (σ : Equiv.Perm (Fin (k + 1)))
    (hσ : σ (Fin.last k) = Fin.last k) :
    permRestrictLast σ hσ = 1 ↔ σ = 1 := by
  constructor
  · intro h1
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [hσ]
    · have hi := congrArg (fun f : Equiv.Perm (Fin k) => (f i).val) h1
      simpa [permRestrictLast] using hi
  · intro h1
    ext i
    simp [permRestrictLast, h1]

/-- **General strict rearrangement inequality (weak + strict equality characterization)**:
for strictly increasing weights `w : Fin k → ℕ` and strictly decreasing values
`s : Fin k → ℕ`, every permutation `π : Equiv.Perm (Fin k)` satisfies
`∑ i, w i * s i ≤ ∑ i, w i * s (π i)`, with strict inequality whenever `π ≠ 1`. -/
theorem strict_rearrangement_aux :
    ∀ (k : ℕ) (w s : Fin k → ℕ)
      (_hw : ∀ i j : Fin k, i < j → w i < w j)
      (_hs : ∀ i j : Fin k, i < j → s j < s i)
      (π : Equiv.Perm (Fin k)),
      (∑ i : Fin k, w i * s i ≤ ∑ i : Fin k, w i * s (π i)) ∧
        (π ≠ 1 → ∑ i : Fin k, w i * s i < ∑ i : Fin k, w i * s (π i))
  | 0, _, _, _, _, π => by
      refine ⟨by simp, fun hne => ?_⟩
      exact (hne (by ext i; exact i.elim0)).elim
  | k + 1, w, s, hw, hs, π => by
      let last : Fin (k + 1) := Fin.last k
      by_cases hfix : π last = last
      · -- Case 1: `π` fixes the largest index; reduce to `Fin k`.
        let π' := permRestrictLast π hfix
        have hih := strict_rearrangement_aux k
          (fun i => w i.castSucc) (fun i => s i.castSucc)
          (fun i j hij => hw i.castSucc j.castSucc hij)
          (fun i j hij => hs i.castSucc j.castSucc hij) π'
        have hsum_id : ∑ i : Fin (k + 1), w i * s i =
            (∑ i : Fin k, w i.castSucc * s i.castSucc) + w last * s last :=
          Fin.sum_univ_castSucc _
        have hsum_pi : ∑ i : Fin (k + 1), w i * s (π i) =
            (∑ i : Fin k, w i.castSucc * s (π' i).castSucc) + w last * s last := by
          rw [Fin.sum_univ_castSucc, hfix]
          rfl
        rw [hsum_id, hsum_pi]
        refine ⟨Nat.add_le_add_right hih.1 _, fun hne => ?_⟩
        have hne' : π' ≠ 1 := fun h1 => hne ((permRestrictLast_eq_one_iff π hfix).mp h1)
        exact Nat.add_lt_add_right (hih.2 hne') _
      · -- Case 2: `π last ≠ last`; swap `a = π⁻¹ last` with `last` for a strict decrease.
        let a : Fin (k + 1) := π.symm last
        let b : Fin (k + 1) := π last
        have hπ_a : π a = last := π.apply_symm_apply last
        have ha_ne : a ≠ last := fun h => hfix (by rwa [h] at hπ_a)
        have ha_lt : a < last := lt_of_le_of_ne (Fin.le_last a) ha_ne
        have hb_lt : b < last := lt_of_le_of_ne (Fin.le_last b) hfix
        let σ : Equiv.Perm (Fin (k + 1)) := π * Equiv.swap a last
        have hσ_last : σ last = last := by
          simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, a]
        have hσ_a : σ a = b := by
          simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, b]
        have hσ_other : ∀ i : Fin (k + 1), i ≠ a → i ≠ last → σ i = π i := by
          intro i hia hil
          simp [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hia hil]
        -- Compare sums at `σ` and `π`: they agree everywhere except `a` and `last`.
        have hlt_swap : ∑ i : Fin (k + 1), w i * s (σ i) < ∑ i : Fin (k + 1), w i * s (π i) := by
          have hpair : w a * s b + w last * s last < w a * s last + w last * s b := by
            have hwa : w a < w last := hw a last ha_lt
            have hsb : s last < s b := hs b last hb_lt
            nlinarith
          have hsum_split : ∀ (f : Fin (k + 1) → ℕ),
              ∑ i : Fin (k + 1), f i =
                f a + f last + ∑ i ∈ (Finset.univ.erase last).erase a, f i := by
            intro f
            have hmem_a : a ∈ Finset.univ.erase last :=
              Finset.mem_erase.mpr ⟨ha_ne, Finset.mem_univ a⟩
            rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ last),
              ← Finset.add_sum_erase (Finset.univ.erase last) f hmem_a]
            ring
          rw [hsum_split (fun i => w i * s (σ i)), hsum_split (fun i => w i * s (π i)),
            hσ_a, hσ_last, hπ_a]
          have hrest : ∑ i ∈ (Finset.univ.erase last).erase a, w i * s (σ i) =
              ∑ i ∈ (Finset.univ.erase last).erase a, w i * s (π i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hia : i ≠ a := Finset.ne_of_mem_erase hi
            have hil : i ≠ last := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
            rw [hσ_other i hia hil]
          rw [hrest]
          exact Nat.add_lt_add_right hpair _
        -- Now apply the inductive hypothesis to `σ` (which fixes `last`).
        let σ' := permRestrictLast σ hσ_last
        have hih := (strict_rearrangement_aux k
          (fun i => w i.castSucc) (fun i => s i.castSucc)
          (fun i j hij => hw i.castSucc j.castSucc hij)
          (fun i j hij => hs i.castSucc j.castSucc hij) σ').1
        have hle_σ : ∑ i : Fin (k + 1), w i * s i ≤ ∑ i : Fin (k + 1), w i * s (σ i) := by
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hσ_last]
          refine Nat.add_le_add_right (hih.trans (le_of_eq ?_)) _
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [permRestrictLast_castSucc]
        have hlt_total : ∑ i : Fin (k + 1), w i * s i < ∑ i : Fin (k + 1), w i * s (π i) :=
          lt_of_le_of_lt hle_σ hlt_swap
        exact ⟨le_of_lt hlt_total, fun _ => hlt_total⟩

theorem strict_rearrangement_le {k : ℕ} {w s : Fin k → ℕ}
    (hw : ∀ i j : Fin k, i < j → w i < w j)
    (hs : ∀ i j : Fin k, i < j → s j < s i)
    (π : Equiv.Perm (Fin k)) :
    ∑ i : Fin k, w i * s i ≤ ∑ i : Fin k, w i * s (π i) :=
  (strict_rearrangement_aux k w s hw hs π).1

theorem strict_rearrangement_lt_of_ne_one {k : ℕ} {w s : Fin k → ℕ}
    (hw : ∀ i j : Fin k, i < j → w i < w j)
    (hs : ∀ i j : Fin k, i < j → s j < s i)
    {π : Equiv.Perm (Fin k)} (hπ : π ≠ 1) :
    ∑ i : Fin k, w i * s i < ∑ i : Fin k, w i * s (π i) :=
  (strict_rearrangement_aux k w s hw hs π).2 hπ

theorem strict_rearrangement_eq_iff {k : ℕ} {w s : Fin k → ℕ}
    (hw : ∀ i j : Fin k, i < j → w i < w j)
    (hs : ∀ i j : Fin k, i < j → s j < s i)
    (π : Equiv.Perm (Fin k)) :
    ∑ i : Fin k, w i * s (π i) = ∑ i : Fin k, w i * s i ↔ π = 1 := by
  constructor
  · intro heq
    by_contra hne
    have hlt := strict_rearrangement_lt_of_ne_one hw hs hne
    omega
  · rintro rfl
    rfl

/-- **Strict rearrangement for binary-power weights `2^i` (CP20-Q4 §5B)**:
for strictly decreasing depths `s_0 > s_1 > ⋯ > s_{k-1}` and any `π : Equiv.Perm (Fin k)`,
`∑ i, 2^(i : ℕ) * s (π i) ≥ ∑ i, 2^(i : ℕ) * s i`. -/
theorem strict_rearrangement_two_pow_le {k : ℕ} {s : Fin k → ℕ}
    (hs : ∀ i j : Fin k, i < j → s j < s i)
    (π : Equiv.Perm (Fin k)) :
    ∑ i : Fin k, 2 ^ (i : ℕ) * s i ≤ ∑ i : Fin k, 2 ^ (i : ℕ) * s (π i) :=
  strict_rearrangement_le (fun _ _ hij => Nat.pow_lt_pow_right (by decide) hij) hs π

/-- Strict inequality for every non-identity permutation `π ≠ 1` with binary-power weights. -/
theorem strict_rearrangement_two_pow_lt_of_ne_one {k : ℕ} {s : Fin k → ℕ}
    (hs : ∀ i j : Fin k, i < j → s j < s i)
    {π : Equiv.Perm (Fin k)} (hπ : π ≠ 1) :
    ∑ i : Fin k, 2 ^ (i : ℕ) * s i < ∑ i : Fin k, 2 ^ (i : ℕ) * s (π i) :=
  strict_rearrangement_lt_of_ne_one (fun _ _ hij => Nat.pow_lt_pow_right (by decide) hij) hs hπ

/-- **Uniqueness of the leading term (CP20-Q4 §5B)**:
`∑ i, 2^(i : ℕ) * s (π i) = ∑ i, 2^(i : ℕ) * s i ↔ π = 1`. -/
theorem strict_rearrangement_two_pow_eq_iff {k : ℕ} {s : Fin k → ℕ}
    (hs : ∀ i j : Fin k, i < j → s j < s i)
    (π : Equiv.Perm (Fin k)) :
    ∑ i : Fin k, 2 ^ (i : ℕ) * s (π i) = ∑ i : Fin k, 2 ^ (i : ℕ) * s i ↔ π = 1 :=
  strict_rearrangement_eq_iff (fun _ _ hij => Nat.pow_lt_pow_right (by decide) hij) hs π

end StrictRearrangement

/-! ### Section 4: Same-parity basis vectors and shared logarithmic derivative (CP20-Q4 §5B) -/

section SameParityLogDeriv

/-- **Denominator-free logarithmic-derivative identity in characteristic two**:
for any polynomial `M : R[X]` over a characteristic-2 commutative ring `R` and any `m : ℕ`,
`X_m = M * X^m` satisfies
`X * M * X_m' = (X * M' + (m % 2) * M) * X_m`. -/
theorem char2_same_parity_deriv_rel {R : Type*} [CommRing R] [CharP R 2]
    (M : R[X]) (m : ℕ) :
    X * M * (M * X ^ m).derivative =
      (X * M.derivative + ((m % 2 : ℕ) : R[X]) * M) * (M * X ^ m) := by
  cases m with
  | zero =>
    simp only [pow_zero, mul_one, Nat.zero_mod, Nat.cast_zero, zero_mul, add_zero]
    ring
  | succ n =>
    rw [derivative_mul, derivative_X_pow]
    simp only [Nat.add_sub_cancel, map_natCast]
    have hcast : (((n + 1 : ℕ) : R[X])) = (((n + 1) % 2 : ℕ) : R[X]) :=
      CharTwo.natCast_eq_mod (n + 1)
    rw [hcast, pow_succ]
    ring

/-- **Shared differential relation for same-parity linear combinations (CP20-Q4 §5B)**:
every `R`-linear combination `Y = ∑ m ∈ S, C (c m) * (M * X^m)` of basis vectors
having common parity `m % 2 = p % 2` satisfies the exact same differential relation
`X * M * Y' = (X * M' + (p % 2) * M) * Y`. -/
theorem char2_same_parity_linear_comb_deriv_rel {R : Type*} [CommRing R] [CharP R 2]
    (M : R[X]) (p : ℕ) (S : Finset ℕ) (hpar : ∀ m ∈ S, m % 2 = p % 2) (c : ℕ → R) :
    X * M * (∑ m ∈ S, C (c m) * (M * X ^ m)).derivative =
      (X * M.derivative + ((p % 2 : ℕ) : R[X]) * M) *
        (∑ m ∈ S, C (c m) * (M * X ^ m)) := by
  rw [Polynomial.derivative_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [derivative_C_mul, mul_left_comm (X * M) (C (c m)), char2_same_parity_deriv_rel,
    hpar m hm, mul_left_comm]

/-- **Cross-ratio logarithmic derivative equality** (no division or domain assumption required):
over any characteristic-2 commutative ring `R`, if `m₁ % 2 = m₂ % 2`,
then `X₁ = M * X^m₁` and `X₂ = M * X^m₂` satisfy `X₂ * X₁' = X₁ * X₂'`. -/
theorem char2_same_parity_cross_deriv {R : Type*} [CommRing R] [CharP R 2]
    (M : R[X]) {m₁ m₂ : ℕ} (hpar : m₁ % 2 = m₂ % 2) :
    (M * X ^ m₂) * (M * X ^ m₁).derivative = (M * X ^ m₁) * (M * X ^ m₂).derivative := by
  have hderiv_even : ∀ m : ℕ, m % 2 = 0 → (M * X ^ m).derivative = M.derivative * X ^ m := by
    intro m hm
    cases m with
    | zero => simp
    | succ n =>
      rw [derivative_mul, derivative_X_pow]
      simp only [Nat.add_sub_cancel, map_natCast]
      have h0 : (((n + 1 : ℕ) : R[X])) = 0 := by
        rw [CharTwo.natCast_eq_mod, hm, Nat.cast_zero]
      rw [h0, zero_mul, mul_zero, add_zero]
  have hderiv_odd : ∀ n : ℕ, (n + 1) % 2 = 1 →
      (M * X ^ (n + 1)).derivative = M.derivative * X ^ (n + 1) + M * X ^ n := by
    intro n hn
    rw [derivative_mul, derivative_X_pow]
    simp only [Nat.add_sub_cancel, map_natCast]
    have h1 : (((n + 1 : ℕ) : R[X])) = 1 := by
      rw [CharTwo.natCast_eq_mod, hn, Nat.cast_one]
    rw [h1, one_mul]
  rcases Nat.mod_two_eq_zero_or_one m₁ with hm1 | hm1
  · have hm2 : m₂ % 2 = 0 := hpar.symm.trans hm1
    rw [hderiv_even m₁ hm1, hderiv_even m₂ hm2]
    generalize M.derivative = dM
    ring
  · have hm2 : m₂ % 2 = 1 := hpar.symm.trans hm1
    obtain ⟨n₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₁ ≠ 0)
    obtain ⟨n₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m₂ ≠ 0)
    rw [hderiv_odd n₁ hm1, hderiv_odd n₂ hm2]
    generalize M.derivative = dM
    rw [pow_succ (X : R[X]) n₁, pow_succ (X : R[X]) n₂]
    ring

/-- **CP20-Q4 §5B "Directions" specialization**:
for odd depths `s ≤ n - b`, the basis vectors `X_s = M * X^(n - b - s)` all share the
same exponent parity `(n - b - 1) % 2`, hence every `R`-linear combination of them
satisfies `X * M * Y' = (X * M' + ((n - b - 1) % 2) * M) * Y`. -/
theorem char2_odd_depth_basis_deriv_rel {R : Type*} [CommRing R] [CharP R 2]
    (M : R[X]) (n b : ℕ) (S : Finset ℕ)
    (hodd : ∀ s ∈ S, s % 2 = 1 ∧ s ≤ n - b) (c : ℕ → R) :
    X * M * (∑ s ∈ S, C (c s) * (M * X ^ (n - b - s))).derivative =
      (X * M.derivative + (((n - b - 1) % 2 : ℕ) : R[X]) * M) *
        (∑ s ∈ S, C (c s) * (M * X ^ (n - b - s))) := by
  rw [Polynomial.derivative_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨hs_odd, hs_le⟩ := hodd s hs
  have hpar : (n - b - s) % 2 = (n - b - 1) % 2 := by omega
  rw [derivative_C_mul, mul_left_comm (X * M) (C (c s)), char2_same_parity_deriv_rel,
    hpar, mul_left_comm]

end SameParityLogDeriv

end BHQ4

#print axioms BHQ4.iter_cauchy_schwarz
#print axioms BHQ4.iter_cauchy_schwarz_psi
#print axioms BHQ4.iter_cauchy_schwarz_vanish_bound
#print axioms BHQ4.char2_pow_diff_eq_zero_of_popcount_lt
#print axioms BHQ4.char2_pow_diff_eq_zero_of_lt_two_pow_sub_one
#print axioms BHQ4.char2_pow_diff_critical
#print axioms BHQ4.strict_rearrangement_two_pow_le
#print axioms BHQ4.strict_rearrangement_two_pow_eq_iff
#print axioms BHQ4.char2_same_parity_deriv_rel
#print axioms BHQ4.char2_same_parity_linear_comb_deriv_rel
#print axioms BHQ4.char2_same_parity_cross_deriv
#print axioms BHQ4.char2_odd_depth_basis_deriv_rel
