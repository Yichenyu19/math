import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Zero-Weil Unconditional Simultaneous Irreducibility over `𝔽₂[T]` (HQ §5 + Reciprocal Pairing)

This module proves that the two fixed nonlinear (quadratic in `B`), non-isotrivial polynomials over `𝔽₂[T]`:
- `Gamma0 B = 1 + (X + 1) * B + X * (X + 1)^2 * B^2`
- `Gamma1 B = 1 + X * B + X^2 * (X + 1) * B^2`

simultaneously take irreducible values for infinitely many monic `B ∈ (ZMod 2)[X]`, and in fact
for EVERY odd integer `a ≥ 3` there are at least `φ(2^a - 1) / (2 * a) ≥ 1` distinct monic
polynomials `B` of exact degree `2^(a - 1) - 2` such that BOTH `Gamma0 B` and `Gamma1 B`
are irreducible of degree `2^a - 1`.

## Structure
1. **Section 1** — Definitions of `Gamma0`, `Gamma1` and basic `𝔽₂[X]` algebra.
2. **Section 2** — Ore `2`-linearized polynomials `lin2` and Ore's irreducibility theorem over `𝔽₂`.
3. **Section 3** — HQ §5 exact parametrization linking primitive `ℓ` with `(X + 1)^2 ∣ (ℓ + 1)`
   to `B` with `Gamma0 B = F` and `Gamma1 B = F(X + 1)`.
4. **Section 4** — Zero-Weil Reciprocal Pairing Theorem (`ℓ'(1) + ℓ̃'(1) = a · ℓ(1)`),
   exact count `2 * a * |GoodPrim(a)| = φ(2^a - 1)` for every odd `a ≥ 3`, and
   unconditional infinitude of simultaneous irreducible pairs `(Gamma0 B, Gamma1 B)`.
-/

noncomputable section
open scoped Classical
open Polynomial Finset

namespace BHFF.HQF2ZeroWeil

/-! ## Section 1: The Two Fixed Quadratic Polynomials `Gamma0`, `Gamma1` & `𝔽₂[X]` Helpers -/

/-- First fixed quadratic polynomial over `𝔽₂[T]`:
`Γ₀(T, B) = 1 + (T + 1) B + T (T + 1)^2 B^2`. -/
def Gamma0 (B : (ZMod 2)[X]) : (ZMod 2)[X] :=
  1 + (X + 1) * B + X * (X + 1) ^ 2 * B ^ 2

/-- Second fixed quadratic polynomial over `𝔽₂[T]`:
`Γ₁(T, B) = 1 + T B + T^2 (T + 1) B^2`. -/
def Gamma1 (B : (ZMod 2)[X]) : (ZMod 2)[X] :=
  1 + X * B + X ^ 2 * (X + 1) * B ^ 2

lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

lemma zmod2_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl
  · exact (hc rfl).elim
  · rfl

lemma zmod2_monic_of_ne_zero {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.Monic :=
  zmod2_eq_one_of_ne_zero (leadingCoeff_ne_zero.mpr hp)

lemma zmod2_isUnit_iff {p : (ZMod 2)[X]} : IsUnit p ↔ p = 1 := by
  constructor
  · intro hp
    obtain ⟨c, hc⟩ := Polynomial.isUnit_iff.mp hp
    have hc1 : c = 1 := zmod2_eq_one_of_ne_zero hc.1.ne_zero
    rw [← hc.2, hc1, map_one]
  · rintro rfl; exact isUnit_one

lemma zmod2_associated_eq {p q : (ZMod 2)[X]} (h : Associated p q) : p = q := by
  obtain ⟨u, hu⟩ := h
  rw [zmod2_isUnit_iff.mp u.isUnit, mul_one] at hu
  exact hu

lemma zmod2_irred_eval_zero {p : (ZMod 2)[X]} (hp : Irreducible p) (hdeg : 2 ≤ p.natDegree) :
    p.eval 0 = 1 := by
  refine zmod2_eq_one_of_ne_zero fun h0 => ?_
  have hdvd : X ∣ p := by
    have := Polynomial.dvd_iff_isRoot.mpr h0
    simpa using this
  have hXirred : Irreducible (X : (ZMod 2)[X]) := Polynomial.irreducible_X
  rcases hp.dvd_iff.mp hdvd with hu | hassoc
  · exact hXirred.not_isUnit hu
  · have hpX : p = X := zmod2_associated_eq hassoc
    rw [hpX, natDegree_X] at hdeg
    omega

lemma zmod2_irred_eval_one {p : (ZMod 2)[X]} (hp : Irreducible p) (hdeg : 2 ≤ p.natDegree) :
    p.eval 1 = 1 := by
  refine zmod2_eq_one_of_ne_zero fun h1 => ?_
  have hdvd : X - C (1 : ZMod 2) ∣ p := Polynomial.dvd_iff_isRoot.mpr h1
  have hX1irred : Irreducible (X - C (1 : ZMod 2)) :=
    Polynomial.irreducible_of_degree_eq_one (by rw [degree_X_sub_C])
  rcases hp.dvd_iff.mp hdvd with hu | hassoc
  · exact hX1irred.not_isUnit hu
  · have hpX1 : p = X - C 1 := zmod2_associated_eq hassoc
    rw [hpX1, natDegree_X_sub_C] at hdeg
    omega

/-- In `(ZMod 2)[X]`, `X + 1 = X - C 1`. -/
lemma X_add_one_eq_X_sub_C_one : (X + 1 : (ZMod 2)[X]) = X - C 1 := by
  rw [C_1, CharTwo.sub_eq_add]

/-- Composition with `X + 1` is an involution on `(ZMod 2)[X]`. -/
lemma comp_X_add_one_invol (p : (ZMod 2)[X]) : (p.comp (X + 1)).comp (X + 1) = p := by
  rw [comp_assoc, add_comp, X_comp, one_comp, add_assoc, CharTwo.add_self_eq_zero, add_zero,
    comp_X]

/-- The ring automorphism `p ↦ p.comp (X + 1)` on `(ZMod 2)[X]`. -/
def shiftOneEquiv : (ZMod 2)[X] ≃+* (ZMod 2)[X] where
  toFun p := p.comp (X + 1)
  invFun p := p.comp (X + 1)
  left_inv := comp_X_add_one_invol
  right_inv := comp_X_add_one_invol
  map_mul' p q := mul_comp p q (X + 1)
  map_add' _ _ := add_comp

theorem irreducible_comp_X_add_one {p : (ZMod 2)[X]} (hp : Irreducible p) :
    Irreducible (p.comp (X + 1)) := by
  refine ⟨fun hu => hp.not_isUnit ?_, fun u v huv => ?_⟩
  · have h1 := zmod2_isUnit_iff.mp hu
    have hp1 : p = 1 := by
      have := congrArg (fun f => f.comp (X + 1)) h1
      simpa [comp_X_add_one_invol] using this
    rw [hp1]; exact isUnit_one
  · have hfac : p = u.comp (X + 1) * v.comp (X + 1) := by
      have := congrArg (fun f => f.comp (X + 1)) huv
      rw [comp_X_add_one_invol, mul_comp] at this
      exact this
    rcases hp.isUnit_or_isUnit hfac with hu | hv
    · left
      have h1 := zmod2_isUnit_iff.mp hu
      have hu1 : u = 1 := by
        have := congrArg (fun f => f.comp (X + 1)) h1
        simpa [comp_X_add_one_invol] using this
      rw [hu1]; exact isUnit_one
    · right
      have h1 := zmod2_isUnit_iff.mp hv
      have hv1 : v = 1 := by
        have := congrArg (fun f => f.comp (X + 1)) h1
        simpa [comp_X_add_one_invol] using this
      rw [hv1]; exact isUnit_one

lemma natDegree_X_add_one : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by
  rw [← C_1, natDegree_X_add_C]

theorem natDegree_comp_X_add_one (p : (ZMod 2)[X]) :
    (p.comp (X + 1)).natDegree = p.natDegree := by
  rw [natDegree_comp, natDegree_X_add_one, mul_one]

/-- Exact Artin–Schreier factorization identity for `Gamma0`:
`X * Gamma0 B = X + J^2 + J` where `J = X * (X + 1) * B`. -/
theorem X_mul_Gamma0 (B : (ZMod 2)[X]) :
    X * Gamma0 B = X + (X * (X + 1) * B) ^ 2 + X * (X + 1) * B := by
  unfold Gamma0; ring

/-- Exact Artin–Schreier factorization identity for `Gamma1`:
`(X + 1) * Gamma1 B = (X + 1) + J^2 + J` where `J = X * (X + 1) * B`. -/
theorem X_add_one_mul_Gamma1 (B : (ZMod 2)[X]) :
    (X + 1) * Gamma1 B = (X + 1) + (X * (X + 1) * B) ^ 2 + X * (X + 1) * B := by
  unfold Gamma1; ring

/-- For any nonzero `B`, `Gamma0 B ≠ Gamma1 B` (the two polynomials give distinct outputs). -/
theorem Gamma0_ne_Gamma1 {B : (ZMod 2)[X]} (hB : B ≠ 0) : Gamma0 B ≠ Gamma1 B := by
  intro heq
  have hsum : Gamma0 B + Gamma1 B = 0 := by rw [heq, CharTwo.add_self_eq_zero]
  have hdiff : Gamma0 B + Gamma1 B = B * (1 + X * (X + 1) * B) := by
    unfold Gamma0 Gamma1
    have h2 : ∀ z : (ZMod 2)[X], z + z = 0 := CharTwo.add_self_eq_zero
    calc
      1 + (X + 1) * B + X * (X + 1) ^ 2 * B ^ 2 + (1 + X * B + X ^ 2 * (X + 1) * B ^ 2)
          = (1 + 1) + (X * B + X * B) + B + (X ^ 2 * B ^ 2 + X ^ 2 * B ^ 2) +
            (X ^ 3 * B ^ 2 + X ^ 3 * B ^ 2) + X * (X + 1) * B ^ 2 := by ring
      _ = B * (1 + X * (X + 1) * B) := by simp only [h2, zero_add]; ring
  rw [hdiff] at hsum
  rcases mul_eq_zero.mp hsum with h0 | h1
  · exact hB h0
  · have hev := congrArg (eval 0) h1
    simp at hev

/-! ## Section 2: Ore `2`-Linearized Polynomials & Ore's Irreducibility Theorem over `𝔽₂` -/

/-- The Ore `2`-linearized polynomial `lin2 (∑ c_i Z^i) = ∑ c_i X^{2^i}` over `𝔽₂`. -/
def lin2 (p : (ZMod 2)[X]) : (ZMod 2)[X] :=
  p.sum fun i c => C c * X ^ (2 ^ i)

lemma lin2_zero : lin2 0 = 0 := by simp [lin2]

lemma lin2_C_mul_X_pow (c : ZMod 2) (n : ℕ) :
    lin2 (C c * X ^ n) = C c * X ^ (2 ^ n) := by
  rw [C_mul_X_pow_eq_monomial, lin2, sum_monomial_index]
  simp

lemma lin2_one : lin2 1 = X := by
  have h := lin2_C_mul_X_pow 1 0
  simpa using h

lemma lin2_X : lin2 X = X ^ 2 := by
  have h := lin2_C_mul_X_pow 1 1
  simpa using h

lemma lin2_X_pow (n : ℕ) : lin2 (X ^ n) = X ^ (2 ^ n) := by
  have h := lin2_C_mul_X_pow 1 n
  simpa using h

lemma lin2_add (p q : (ZMod 2)[X]) : lin2 (p + q) = lin2 p + lin2 q := by
  unfold lin2
  rw [Polynomial.sum_add_index]
  · intro i; simp
  · intro i a b; rw [map_add, add_mul]

lemma lin2_eq_sum_range (p : (ZMod 2)[X]) {N : ℕ} (hN : p.natDegree < N) :
    lin2 p = ∑ i ∈ Finset.range N, C (p.coeff i) * X ^ (2 ^ i) := by
  unfold lin2
  rw [Polynomial.sum_def]
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    rw [Finset.mem_range]
    exact lt_of_le_of_lt (Polynomial.le_natDegree_of_mem_supp i hi) hN
  · intro i _ hi
    rw [Polynomial.notMem_support_iff.mp hi, C_0, zero_mul]

lemma add_pow_two_pow {R : Type*} [CommRing R] [CharP R 2] (a b : R) (k : ℕ) :
    (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, CharTwo.add_sq, ← pow_mul, ← pow_mul]

lemma zmod2_pow_two_pow (c : ZMod 2) (k : ℕ) : c ^ (2 ^ k) = c := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

lemma lin2_comp_add (p f g : (ZMod 2)[X]) :
    (lin2 p).comp (f + g) = (lin2 p).comp f + (lin2 p).comp g := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [lin2_add, add_comp, add_comp, add_comp, ih₁, ih₂]; ring
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, lin2_C_mul_X_pow, mul_comp, C_comp, pow_comp, X_comp,
      mul_comp, C_comp, pow_comp, X_comp, mul_comp, C_comp, pow_comp, X_comp,
      add_pow_two_pow, mul_add]

/-- **Ore Composition Law:** `lin2 (p * q) = (lin2 p).comp (lin2 q)`. -/
theorem lin2_mul (p q : (ZMod 2)[X]) : lin2 (p * q) = (lin2 p).comp (lin2 q) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, lin2_add, lin2_add, add_comp, ih₁, ih₂]
  | monomial m a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [mul_add, lin2_add, lin2_add, lin2_comp_add, ih₁, ih₂]
    | monomial n b =>
      rw [monomial_mul_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial,
        ← C_mul_X_pow_eq_monomial, lin2_C_mul_X_pow, lin2_C_mul_X_pow, lin2_C_mul_X_pow,
        mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, zmod2_pow_two_pow,
        ← pow_mul, ← pow_add, ← mul_assoc, ← C_mul, add_comm n m]

lemma lin2_coeff_two_pow (p : (ZMod 2)[X]) (k : ℕ) : (lin2 p).coeff (2 ^ k) = p.coeff k := by
  rw [lin2_eq_sum_range p (Nat.lt_succ_of_le (le_max_left p.natDegree k))]
  rw [finsetSum_coeff]
  rw [Finset.sum_eq_single k]
  · simp [coeff_C_mul, coeff_X_pow]
  · intro i _ hik
    rw [coeff_C_mul, coeff_X_pow]
    have hne : (2 : ℕ) ^ k ≠ 2 ^ i := fun h =>
      hik (Nat.pow_right_injective (by norm_num : 1 < 2) h.symm)
    simp [hne]
  · intro hk
    exfalso; apply hk
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (le_max_right p.natDegree k)

theorem lin2_injective : Function.Injective lin2 := by
  intro p q h
  ext k
  rw [← lin2_coeff_two_pow p k, ← lin2_coeff_two_pow q k, h]

lemma lin2_natDegree_le (p : (ZMod 2)[X]) : (lin2 p).natDegree ≤ 2 ^ p.natDegree := by
  rw [lin2_eq_sum_range p (Nat.lt_succ_self p.natDegree)]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i hi => ?_⟩
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_X_pow]
  exact Nat.pow_le_pow_right (by norm_num) hi

theorem lin2_natDegree {p : (ZMod 2)[X]} (hp : p ≠ 0) :
    (lin2 p).natDegree = 2 ^ p.natDegree := by
  refine le_antisymm (lin2_natDegree_le p) ?_
  refine Polynomial.le_natDegree_of_ne_zero ?_
  rw [lin2_coeff_two_pow]
  exact leadingCoeff_ne_zero.mpr hp

theorem lin2_ne_zero {p : (ZMod 2)[X]} (hp : p ≠ 0) : lin2 p ≠ 0 := by
  intro h0
  have := lin2_coeff_two_pow p p.natDegree
  rw [h0, coeff_zero] at this
  exact leadingCoeff_ne_zero.mpr hp this.symm

theorem lin2_monic {p : (ZMod 2)[X]} (hp : p ≠ 0) : (lin2 p).Monic :=
  zmod2_monic_of_ne_zero (lin2_ne_zero hp)

@[simp]
lemma lin2_eval_zero (p : (ZMod 2)[X]) : (lin2 p).eval 0 = 0 := by
  unfold lin2
  rw [Polynomial.sum_def, eval_finsetSum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, zero_pow (pow_ne_zero i (by norm_num)), mul_zero]

lemma X_dvd_lin2 (p : (ZMod 2)[X]) : X ∣ lin2 p := by
  have := Polynomial.dvd_iff_isRoot.mpr (lin2_eval_zero p)
  simpa using this

@[simp]
lemma lin2_eval_one (p : (ZMod 2)[X]) : (lin2 p).eval 1 = p.eval 1 := by
  rw [lin2_eq_sum_range p (Nat.lt_succ_self p.natDegree), eval_finsetSum,
    Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => by simp

/-- Translation of `lin2 p` by `1`: `(lin2 p)(X + 1) = (lin2 p)(X) + p(1)`. -/
theorem lin2_comp_X_add_one (p : (ZMod 2)[X]) :
    (lin2 p).comp (X + 1) = lin2 p + C (p.eval 1) := by
  rw [lin2_comp_add, comp_X, ← C_1, comp_C, lin2_eval_one]

theorem lin2_derivative (p : (ZMod 2)[X]) : (lin2 p).derivative = C (p.coeff 0) := by
  rw [lin2_eq_sum_range p (Nat.lt_succ_self p.natDegree), map_sum]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi
    rw [derivative_C_mul, derivative_X_pow]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    have hcast : ((2 ^ (k + 1) : ℕ) : (ZMod 2)[X]) = 0 := by
      rw [pow_succ, Nat.cast_mul]
      have h2 : ((2 : ℕ) : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
      rw [h2, mul_zero]
    rw [C_eq_natCast, hcast, zero_mul, mul_zero]
  · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos _))

lemma aeval_lin2_zero {E : Type*} [CommRing E] [Algebra (ZMod 2) E] (p : (ZMod 2)[X]) :
    aeval (0 : E) (lin2 p) = 0 := by
  unfold lin2
  rw [Polynomial.sum_def, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_mul, map_pow, aeval_X, zero_pow (pow_ne_zero i (by norm_num)), mul_zero]

/-- A polynomial `ℓ ∈ (ZMod 2)[X]` is primitive if it is irreducible and its canonical root
`AdjoinRoot.root ℓ` has maximal multiplicative order `2 ^ ℓ.natDegree - 1`. -/
def IsPrimitivePoly (ℓ : (ZMod 2)[X]) : Prop :=
  Irreducible ℓ ∧ orderOf (AdjoinRoot.root ℓ) = 2 ^ ℓ.natDegree - 1

/-- Construct a `Fintype` instance on `AdjoinRoot p` via its `PowerBasis` over `ZMod 2`. -/
@[instance_reducible]
def adjoinRootFintype {p : (ZMod 2)[X]} (hp : p ≠ 0) : Fintype (AdjoinRoot p) :=
  Fintype.ofEquiv (Fin (AdjoinRoot.powerBasis hp).dim → ZMod 2)
    (AdjoinRoot.powerBasis hp).basis.equivFun.toEquiv.symm

/-- Cardinality of `AdjoinRoot p` for nonzero `p : (ZMod 2)[X]`. -/
lemma adjoinRoot_card {p : (ZMod 2)[X]} (hp : p ≠ 0) :
    @Fintype.card (AdjoinRoot p) (adjoinRootFintype hp) = 2 ^ p.natDegree := by
  let : Fintype (AdjoinRoot p) := adjoinRootFintype hp
  have h1 : Fintype.card (AdjoinRoot p) =
      Fintype.card (Fin (AdjoinRoot.powerBasis hp).dim → ZMod 2) :=
    Fintype.card_congr (AdjoinRoot.powerBasis hp).basis.equivFun.toEquiv
  rw [h1, Fintype.card_fun, Fintype.card_fin, ZMod.card, AdjoinRoot.powerBasis_dim]

/-- **Ore's Irreducibility Theorem over `𝔽₂`:**
If `ℓ ∈ (ZMod 2)[X]` is primitive of degree `a ≥ 2`, then writing `lin2 ℓ = X * F`,
the polynomial `F` is monic and **irreducible** of degree `2^a - 1`! -/
theorem ore_lin2_div_X_irreducible {ℓ F : (ZMod 2)[X]}
    (hprim : IsPrimitivePoly ℓ) (hdeg : 2 ≤ ℓ.natDegree) (hF : lin2 ℓ = X * F) :
    Irreducible F ∧ F.natDegree = 2 ^ ℓ.natDegree - 1 ∧ F.Monic := by
  rcases hprim with ⟨hℓ_irred, hℓ_ord⟩
  have hL_ne : lin2 ℓ ≠ 0 := lin2_ne_zero hℓ_irred.ne_zero
  have hF_ne : F ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hF; exact hL_ne hF
  have hF_mon : F.Monic := zmod2_monic_of_ne_zero hF_ne
  have hF_deg : F.natDegree = 2 ^ ℓ.natDegree - 1 := by
    have h1 := congrArg Polynomial.natDegree hF
    rw [lin2_natDegree hℓ_irred.ne_zero, natDegree_X_mul hF_ne] at h1
    omega
  have hF_not_unit : ¬ IsUnit F := by
    intro hu
    have h0 := (zmod2_isUnit_iff.mp hu)
    rw [h0, natDegree_one] at hF_deg
    have h4 : 4 ≤ 2 ^ ℓ.natDegree :=
      le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hdeg)
    omega
  -- `F.eval 0 = 1` (from `(lin2 ℓ)' = C (ℓ.coeff 0) = 1`).
  have hF_eval0 : F.eval 0 = 1 := by
    have hd := congrArg Polynomial.derivative hF
    rw [lin2_derivative, derivative_mul, derivative_X, one_mul] at hd
    have hev := congrArg (eval 0) hd
    simp only [eval_C, eval_add, eval_mul, eval_X, zero_mul, add_zero] at hev
    rw [← hev, coeff_zero_eq_eval_zero, zmod2_irred_eval_zero hℓ_irred hdeg]
  -- Every irreducible divisor `p` of `F` must have `p.natDegree = F.natDegree`!
  have hF_irred : Irreducible F := by
    obtain ⟨p, hp_irred, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hF_not_unit hF_ne
    have hp_deg_pos : 0 < p.natDegree := hp_irred.natDegree_pos
    -- Work in the finite field `E = AdjoinRoot p` with canonical root `α = AdjoinRoot.root p`.
    let : Fact (Irreducible p) := ⟨hp_irred⟩
    let : Fintype (AdjoinRoot p) := adjoinRootFintype hp_irred.ne_zero
    have : CharP (AdjoinRoot p) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot p)).injective 2
    set α : AdjoinRoot p := AdjoinRoot.root p
    have hα_ne0 : α ≠ 0 := by
      intro h0
      have hpX : p ∣ X := by
        have hmk : AdjoinRoot.mk p X = 0 := by simpa [α] using h0
        exact AdjoinRoot.mk_eq_zero.mp hmk
      have hXF : X ∣ F := by
        rcases Polynomial.irreducible_X.dvd_iff.mp hpX with hu | hassoc
        · exact (hp_irred.not_isUnit hu).elim
        · have hp_eq : p = X := (zmod2_associated_eq hassoc).symm
          exact hp_eq ▸ hp_dvd
      obtain ⟨q, hq⟩ := hXF
      have := congrArg (eval 0) hq
      simp [hF_eval0] at this
    -- `aeval α (lin2 ℓ) = 0`.
    have haeval_L : aeval α (lin2 ℓ) = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero, hF]
      exact dvd_mul_of_dvd_right hp_dvd X
    -- In `AdjoinRoot p` of size `2 ^ p.natDegree`, `α ^ (2 ^ p.natDegree) = α`.
    have hα_frob : α ^ (2 ^ p.natDegree) = α := by
      have hcard := adjoinRoot_card hp_irred.ne_zero
      simpa [hcard] using FiniteField.pow_card α
    have haeval_frob : aeval α (lin2 (X ^ p.natDegree + 1)) = 0 := by
      rw [lin2_add, lin2_X_pow, lin2_one, map_add, map_pow, aeval_X, hα_frob,
        CharTwo.add_self_eq_zero]
    -- Apply Bézout to `g = gcd ℓ (X ^ p.natDegree + 1)`!
    set q₀ : (ZMod 2)[X] := X ^ p.natDegree + 1
    set g : (ZMod 2)[X] := EuclideanDomain.gcd ℓ q₀
    have hbez : g = EuclideanDomain.gcdA ℓ q₀ * ℓ + EuclideanDomain.gcdB ℓ q₀ * q₀ := by
      have := EuclideanDomain.gcd_eq_gcd_ab ℓ q₀
      linear_combination this
    have haeval_g : aeval α (lin2 g) = 0 := by
      rw [hbez, lin2_add, lin2_mul, lin2_mul, map_add,
        aeval_comp, haeval_L, aeval_lin2_zero,
        aeval_comp, haeval_frob, aeval_lin2_zero, add_zero]
    -- Since `g ∣ ℓ` and `Irreducible ℓ`, either `IsUnit g` (impossible!) or `ℓ ∣ g`.
    have hg_dvd_ℓ : g ∣ ℓ := EuclideanDomain.gcd_dvd_left ℓ q₀
    have hℓ_dvd_q₀ : ℓ ∣ q₀ := by
      rcases hℓ_irred.dvd_iff.mp hg_dvd_ℓ with hgu | hassoc
      · exfalso
        have hg1 : g = 1 := zmod2_isUnit_iff.mp hgu
        rw [hg1, lin2_one, aeval_X] at haeval_g
        exact hα_ne0 haeval_g
      · exact hassoc.dvd.trans (EuclideanDomain.gcd_dvd_right ℓ q₀)
    -- Therefore `(AdjoinRoot.root ℓ) ^ p.natDegree = 1`, so `2 ^ ℓ.natDegree - 1 ∣ p.natDegree`!
    let : Fact (Irreducible ℓ) := ⟨hℓ_irred⟩
    have : CharP (AdjoinRoot ℓ) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot ℓ)).injective 2
    have hpow1 : (AdjoinRoot.root ℓ) ^ p.natDegree = 1 := by
      have hmk : AdjoinRoot.mk ℓ q₀ = 0 := AdjoinRoot.mk_eq_zero.mpr hℓ_dvd_q₀
      dsimp only [q₀] at hmk
      rw [map_add, map_pow, map_one] at hmk
      exact CharTwo.add_eq_zero.mp hmk
    have hord_dvd : 2 ^ ℓ.natDegree - 1 ∣ p.natDegree := by
      rw [← hℓ_ord]
      exact orderOf_dvd_of_pow_eq_one hpow1
    have hp_deg_ge : 2 ^ ℓ.natDegree - 1 ≤ p.natDegree :=
      Nat.le_of_dvd hp_deg_pos hord_dvd
    have hp_deg_le : p.natDegree ≤ F.natDegree :=
      Polynomial.natDegree_le_of_dvd hp_dvd hF_ne
    have hp_deg_eq : p.natDegree = F.natDegree := le_antisymm hp_deg_le (hF_deg ▸ hp_deg_ge)
    obtain ⟨r, hr⟩ := hp_dvd
    have hr_ne : r ≠ 0 := by intro h0; rw [h0, mul_zero] at hr; exact hF_ne hr
    have hr_deg0 : r.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hr
      rw [natDegree_mul hp_irred.ne_zero hr_ne, hp_deg_eq] at h1
      omega
    have hr_eq1 : r = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg0]
      have hc : r.coeff 0 = 1 := zmod2_eq_one_of_ne_zero fun h0 => by
        apply hr_ne
        rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg0, h0, C_0]
      rw [hc, C_1]
    rw [hr, hr_eq1, mul_one]
    exact hp_irred
  exact ⟨hF_irred, hF_deg, hF_mon⟩

/-! ## Section 3: HQ §5 Exact Parametrization `ℓ ↦ B` -/

lemma X_add_one_sq_dvd_of_eval_one_and_deriv {ℓ : (ZMod 2)[X]}
    (h1 : ℓ.eval 1 = 1) (hd1 : ℓ.derivative.eval 1 = 0) :
    (X + 1) ^ 2 ∣ (ℓ + 1) := by
  have hq1 : (ℓ + 1).eval 1 = 0 := by simp [h1, CharTwo.add_self_eq_zero]
  have hdvd1 : X + 1 ∣ ℓ + 1 := by
    rw [X_add_one_eq_X_sub_C_one]
    exact Polynomial.dvd_iff_isRoot.mpr hq1
  obtain ⟨j, hj⟩ := hdvd1
  have hderiv := congrArg Polynomial.derivative hj
  rw [map_add, derivative_one, add_zero, derivative_mul, map_add, derivative_X, derivative_one,
    add_zero, one_mul] at hderiv
  have hj1 : j.eval 1 = 0 := by
    have hev := congrArg (eval 1) hderiv
    simp [hd1, CharTwo.add_self_eq_zero] at hev
    exact hev.symm
  have hdvd2 : X + 1 ∣ j := by
    rw [X_add_one_eq_X_sub_C_one]
    exact Polynomial.dvd_iff_isRoot.mpr hj1
  obtain ⟨k, hk⟩ := hdvd2
  refine ⟨k, ?_⟩
  rw [hj, hk]; ring

/-- Given `ℓ ∈ (ZMod 2)[X]` satisfying `ℓ(1) = 1` and `ℓ'(1) = 0`, construct the exact input
`B ∈ (ZMod 2)[X]` such that `lin2 ℓ = X * Gamma0 B` and `Gamma1 B = (Gamma0 B)(X + 1)`. -/
def hqInputB (ℓ : (ZMod 2)[X]) : (ZMod 2)[X] :=
  lin2 ((ℓ + 1) / (X + 1)) / (X * (X + 1))

/-- **HQ §5 Exact Algebraic Parametrization Theorem:**
For any `ℓ ∈ (ZMod 2)[X]` of degree `a ≥ 3` with `ℓ(1) = 1` and `ℓ'(1) = 0`, letting
`B = hqInputB ℓ`:
1. `lin2 ℓ = X * Gamma0 B`,
2. `Gamma1 B = (Gamma0 B).comp (X + 1)`,
3. `B.Monic` and `B.natDegree = 2 ^ (a - 1) - 2`. -/
theorem hq_f2_exact_parametrization {ℓ : (ZMod 2)[X]}
    (hdeg : 3 ≤ ℓ.natDegree) (h1 : ℓ.eval 1 = 1) (hd1 : ℓ.derivative.eval 1 = 0) :
    let B := hqInputB ℓ
    lin2 ℓ = X * Gamma0 B ∧
    Gamma1 B = (Gamma0 B).comp (X + 1) ∧
    B.Monic ∧
    B.natDegree = 2 ^ (ℓ.natDegree - 1) - 2 := by
  intro B
  have hX1_ne : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
    intro h0; have := congrArg (eval 0) h0; simp at this
  have hsq_dvd : (X + 1) ^ 2 ∣ (ℓ + 1) := X_add_one_sq_dvd_of_eval_one_and_deriv h1 hd1
  have h1_dvd : X + 1 ∣ (ℓ + 1) := dvd_trans (dvd_pow_self _ (by norm_num)) hsq_dvd
  set j : (ZMod 2)[X] := (ℓ + 1) / (X + 1)
  have hj_mul : (X + 1) * j = ℓ + 1 := EuclideanDomain.mul_div_cancel' hX1_ne h1_dvd
  have hj_dvd : X + 1 ∣ j := by
    obtain ⟨k, hk⟩ := hsq_dvd
    have hk' : (X + 1) * j = (X + 1) * ((X + 1) * k) := by
      rw [hj_mul, hk]; ring
    exact ⟨k, mul_left_cancel₀ hX1_ne hk'⟩
  have hj_eval1 : j.eval 1 = 0 := by
    obtain ⟨k, hk⟩ := hj_dvd
    rw [hk, eval_mul, eval_add, eval_X, eval_one, CharTwo.add_self_eq_zero, zero_mul]
  -- Compute `lin2 ℓ = X + J^2 + J` where `J = lin2 j`.
  set J : (ZMod 2)[X] := lin2 j
  have hL_eq : lin2 ℓ = X + J ^ 2 + J := by
    have hsum : lin2 (ℓ + 1) = J ^ 2 + J := by
      rw [← hj_mul, lin2_mul, lin2_add, lin2_X, lin2_one, add_comp, pow_comp, X_comp]
    rw [lin2_add, lin2_one] at hsum
    calc
      lin2 ℓ = (lin2 ℓ + X) + X := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      _ = (J ^ 2 + J) + X := by rw [hsum]
      _ = X + J ^ 2 + J := by ring
  -- Show `X * (X + 1) ∣ J`, so `X * (X + 1) * B = J`.
  have hJ_eval0 : J.eval 0 = 0 := lin2_eval_zero j
  have hJ_eval1 : J.eval 1 = 0 := by rw [lin2_eval_one, hj_eval1]
  have hX_dvd_J : X ∣ J := X_dvd_lin2 j
  have hX1_dvd_J : X + 1 ∣ J := by
    rw [X_add_one_eq_X_sub_C_one]
    exact Polynomial.dvd_iff_isRoot.mpr hJ_eval1
  have hcop : IsCoprime (X : (ZMod 2)[X]) (X + 1) := ⟨1, 1, by
    rw [one_mul, one_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]⟩
  have hXX1_dvd_J : X * (X + 1) ∣ J := hcop.mul_dvd hX_dvd_J hX1_dvd_J
  have hXX1_ne : X * (X + 1 : (ZMod 2)[X]) ≠ 0 := mul_ne_zero X_ne_zero hX1_ne
  have hB_mul : X * (X + 1) * B = J := by
    dsimp only [B, hqInputB]
    exact EuclideanDomain.mul_div_cancel' hXX1_ne hXX1_dvd_J
  -- Identity 1: `lin2 ℓ = X * Gamma0 B`.
  have hid1 : lin2 ℓ = X * Gamma0 B := by
    rw [hL_eq, ← hB_mul, X_mul_Gamma0]
  -- Identity 2: `Gamma1 B = (Gamma0 B).comp (X + 1)`.
  have hJ_shift : J.comp (X + 1) = J := by
    dsimp only [J]
    rw [lin2_comp_X_add_one, hj_eval1, C_0, add_zero]
  have hid2 : Gamma1 B = (Gamma0 B).comp (X + 1) := by
    apply mul_left_cancel₀ hX1_ne
    rw [X_add_one_mul_Gamma1, hB_mul]
    have hcomp := congrArg (fun f => f.comp (X + 1)) hid1
    rw [hL_eq, add_comp, add_comp, X_comp, pow_comp, hJ_shift, mul_comp, X_comp] at hcomp
    exact hcomp
  -- Degree and monicity of `B`.
  have hℓ1_ne : ℓ + 1 ≠ 0 := by
    intro h0
    have hℓeq : ℓ = 1 := CharTwo.add_eq_zero.mp h0
    rw [hℓeq, natDegree_one] at hdeg; omega
  have hℓ1_deg : (ℓ + 1).natDegree = ℓ.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    rw [natDegree_one]; omega
  have hj_ne : j ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hj_mul; exact hℓ1_ne hj_mul.symm
  have hj_deg : j.natDegree = ℓ.natDegree - 1 := by
    have h := congrArg Polynomial.natDegree hj_mul
    rw [natDegree_mul hX1_ne hj_ne, natDegree_X_add_one, hℓ1_deg] at h
    omega
  have hJ_ne : J ≠ 0 := lin2_ne_zero hj_ne
  have hJ_deg : J.natDegree = 2 ^ (ℓ.natDegree - 1) := by
    dsimp only [J]; rw [lin2_natDegree hj_ne, hj_deg]
  have hB_ne : B ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hB_mul; exact hJ_ne hB_mul.symm
  have hB_mon : B.Monic := zmod2_monic_of_ne_zero hB_ne
  have hXX1_deg : (X * (X + 1 : (ZMod 2)[X])).natDegree = 2 := by
    rw [natDegree_mul X_ne_zero hX1_ne, natDegree_X, natDegree_X_add_one]
  have hB_deg : B.natDegree = 2 ^ (ℓ.natDegree - 1) - 2 := by
    have h := congrArg Polynomial.natDegree hB_mul
    rw [natDegree_mul hXX1_ne hB_ne, hXX1_deg, hJ_deg] at h
    omega
  exact ⟨hid1, hid2, hB_mon, hB_deg⟩

/-- **HQ §5 Simultaneous Irreducibility Transfer:**
If `ℓ` is primitive of degree `a ≥ 3` with `ℓ(1) = 1` and `ℓ'(1) = 0`, then `B = hqInputB ℓ`
is monic of exact degree `2^(a - 1) - 2`, and BOTH `Gamma0 B` and `Gamma1 B` are irreducible
of degree `2^a - 1`! -/
theorem hq_f2_simultaneous_irred_of_good_primitive {ℓ : (ZMod 2)[X]}
    (hprim : IsPrimitivePoly ℓ) (hdeg : 3 ≤ ℓ.natDegree)
    (hd1 : ℓ.derivative.eval 1 = 0) :
    let B := hqInputB ℓ
    B.Monic ∧ B.natDegree = 2 ^ (ℓ.natDegree - 1) - 2 ∧
    Irreducible (Gamma0 B) ∧ Irreducible (Gamma1 B) ∧
    (Gamma0 B).natDegree = 2 ^ ℓ.natDegree - 1 ∧
    (Gamma1 B).natDegree = 2 ^ ℓ.natDegree - 1 := by
  intro B
  have h1 : ℓ.eval 1 = 1 := zmod2_irred_eval_one hprim.1 (by omega)
  obtain ⟨hid1, hid2, hB_mon, hB_deg⟩ := hq_f2_exact_parametrization hdeg h1 hd1
  obtain ⟨hG0_irred, hG0_deg, _⟩ := ore_lin2_div_X_irreducible hprim (by omega) hid1
  have hG1_irred : Irreducible (Gamma1 B) := by
    rw [hid2]; exact irreducible_comp_X_add_one hG0_irred
  have hG1_deg : (Gamma1 B).natDegree = 2 ^ ℓ.natDegree - 1 := by
    rw [hid2, natDegree_comp_X_add_one, hG0_deg]
  exact ⟨hB_mon, hB_deg, hG0_irred, hG1_irred, hG0_deg, hG1_deg⟩

/-- **Injectivity of `ℓ ↦ hqInputB ℓ`** on valid seeds: distinct good `ℓ` produce distinct `B`! -/
theorem hqInputB_injOn {ℓ₁ ℓ₂ : (ZMod 2)[X]}
    (hdeg₁ : 3 ≤ ℓ₁.natDegree) (h1₁ : ℓ₁.eval 1 = 1) (hd1₁ : ℓ₁.derivative.eval 1 = 0)
    (hdeg₂ : 3 ≤ ℓ₂.natDegree) (h1₂ : ℓ₂.eval 1 = 1) (hd1₂ : ℓ₂.derivative.eval 1 = 0)
    (heq : hqInputB ℓ₁ = hqInputB ℓ₂) : ℓ₁ = ℓ₂ := by
  have hL₁ := (hq_f2_exact_parametrization hdeg₁ h1₁ hd1₁).1
  have hL₂ := (hq_f2_exact_parametrization hdeg₂ h1₂ hd1₂).1
  apply lin2_injective
  rw [hL₁, hL₂, heq]

/-! ## Section 4: Zero-Weil Reciprocal Pairing, Exact Count & Unconditional Infinitude -/

lemma reverse_natDegree_eq_of_eval_zero_one {p : (ZMod 2)[X]} (h0 : p.eval 0 = 1) :
    p.reverse.natDegree = p.natDegree := by
  have ht : p.natTrailingDegree = 0 := by
    rw [natTrailingDegree_eq_zero]
    right
    rw [coeff_zero_eq_eval_zero, h0]
    exact one_ne_zero
  rw [reverse_natDegree, ht, Nat.sub_zero]

lemma reverse_reverse_of_eval_zero_one {p : (ZMod 2)[X]} (h0 : p.eval 0 = 1) :
    p.reverse.reverse = p := by
  have hd := reverse_natDegree_eq_of_eval_zero_one h0
  ext i
  rw [coeff_reverse, hd, coeff_reverse, revAt_invol]

lemma reverse_eval_zero_of_ne_zero {p : (ZMod 2)[X]} (hp : p ≠ 0) :
    p.reverse.eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_zero_reverse]
  exact (zmod2_monic_of_ne_zero hp).leadingCoeff

/-- The reciprocal of an irreducible polynomial of degree `≥ 2` over `𝔽₂` is irreducible. -/
theorem reverse_irreducible {ℓ : (ZMod 2)[X]} (hℓ : Irreducible ℓ) (hdeg : 2 ≤ ℓ.natDegree) :
    Irreducible ℓ.reverse := by
  have h0 : ℓ.eval 0 = 1 := zmod2_irred_eval_zero hℓ hdeg
  have hr_deg : ℓ.reverse.natDegree = ℓ.natDegree := reverse_natDegree_eq_of_eval_zero_one h0
  have hr_not_unit : ¬ IsUnit ℓ.reverse := by
    intro hu
    have h1 := zmod2_isUnit_iff.mp hu
    rw [h1, natDegree_one] at hr_deg
    omega
  refine ⟨hr_not_unit, fun u v huv => ?_⟩
  have hr0 : ℓ.reverse.eval 0 = 1 := reverse_eval_zero_of_ne_zero hℓ.ne_zero
  have huv0 : u.eval 0 * v.eval 0 = 1 := by rw [← eval_mul, ← huv, hr0]
  have hu0 : u.eval 0 = 1 := zmod2_eq_one_of_ne_zero fun h => by simp [h] at huv0
  have hv0 : v.eval 0 = 1 := zmod2_eq_one_of_ne_zero fun h => by simp [h] at huv0
  have hℓ_fac : ℓ = u.reverse * v.reverse := by
    rw [← reverse_mul_of_domain, ← huv, reverse_reverse_of_eval_zero_one h0]
  rcases hℓ.isUnit_or_isUnit hℓ_fac with hu_rev | hv_rev
  · left
    have h1 := zmod2_isUnit_iff.mp hu_rev
    have hdeg_u : u.natDegree = 0 := by
      have := reverse_natDegree_eq_of_eval_zero_one hu0
      rw [h1, natDegree_one] at this; exact this.symm
    have hu_eq1 : u = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_u, coeff_zero_eq_eval_zero, hu0, C_1]
    rw [hu_eq1]; exact isUnit_one
  · right
    have h1 := zmod2_isUnit_iff.mp hv_rev
    have hdeg_v : v.natDegree = 0 := by
      have := reverse_natDegree_eq_of_eval_zero_one hv0
      rw [h1, natDegree_one] at this; exact this.symm
    have hv_eq1 : v = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg_v, coeff_zero_eq_eval_zero, hv0, C_1]
    rw [hv_eq1]; exact isUnit_one

/-- The reciprocal of a primitive polynomial of degree `≥ 2` over `𝔽₂` is primitive of the same degree. -/
theorem reverse_isPrimitivePoly {ℓ : (ZMod 2)[X]}
    (hprim : IsPrimitivePoly ℓ) (hdeg : 2 ≤ ℓ.natDegree) :
    IsPrimitivePoly ℓ.reverse ∧ ℓ.reverse.natDegree = ℓ.natDegree := by
  rcases hprim with ⟨hℓ_irred, hℓ_ord⟩
  have h0 : ℓ.eval 0 = 1 := zmod2_irred_eval_zero hℓ_irred hdeg
  have hr_deg : ℓ.reverse.natDegree = ℓ.natDegree := reverse_natDegree_eq_of_eval_zero_one h0
  have hr_irred : Irreducible ℓ.reverse := reverse_irreducible hℓ_irred hdeg
  -- Embed `AdjoinRoot ℓ.reverse` into `AdjoinRoot ℓ` sending `root ℓ.reverse ↦ (root ℓ)⁻¹`.
  let : Fact (Irreducible ℓ) := ⟨hℓ_irred⟩
  let : Fact (Irreducible ℓ.reverse) := ⟨hr_irred⟩
  set ζ : AdjoinRoot ℓ := AdjoinRoot.root ℓ
  have hζ_ne0 : ζ ≠ 0 := by
    intro h0'
    have hd : ℓ ∣ X := AdjoinRoot.mk_eq_zero.mp (by simpa [ζ] using h0')
    rcases Polynomial.irreducible_X.dvd_iff.mp hd with hu | hassoc
    · exact hℓ_irred.not_isUnit hu
    · have hℓX : ℓ = X := (zmod2_associated_eq hassoc).symm
      rw [hℓX, natDegree_X] at hdeg; omega
  let : Invertible ζ := invertibleOfNonzero hζ_ne0
  have hinv_root : aeval ζ⁻¹ ℓ.reverse = 0 := by
    have hev := Polynomial.eval₂_reflect_eq_zero_iff (algebraMap (ZMod 2) (AdjoinRoot ℓ)) ζ
      ℓ.natDegree ℓ le_rfl
    have hinv_eq : ⅟ζ = ζ⁻¹ := invOf_eq_inv ζ
    rw [hinv_eq] at hev
    change eval₂ (algebraMap (ZMod 2) (AdjoinRoot ℓ)) ζ⁻¹ ℓ.reverse = 0
    rw [reverse, hev]
    change aeval ζ ℓ = 0
    exact AdjoinRoot.aeval_eq ℓ ▸ AdjoinRoot.mk_self
  let φ : AdjoinRoot ℓ.reverse →+* AdjoinRoot ℓ :=
    AdjoinRoot.lift (algebraMap (ZMod 2) (AdjoinRoot ℓ)) ζ⁻¹ (by simpa [aeval_def] using hinv_root)
  have hφ_inj : Function.Injective φ := φ.injective
  have hφ_root : φ (AdjoinRoot.root ℓ.reverse) = ζ⁻¹ := AdjoinRoot.lift_root _
  have hord_eq : orderOf (AdjoinRoot.root ℓ.reverse) = orderOf ζ⁻¹ := by
    rw [← hφ_root]
    exact (orderOf_injective φ.toMonoidHom hφ_inj (AdjoinRoot.root ℓ.reverse)).symm
  -- In `(AdjoinRoot ℓ)ˣ`, `orderOf (ζ⁻¹) = orderOf ζ`.
  let u : (AdjoinRoot ℓ)ˣ := Units.mk0 ζ hζ_ne0
  have hord_inv : orderOf ζ⁻¹ = orderOf ζ := by
    have h1 : orderOf (u : AdjoinRoot ℓ) = orderOf u := orderOf_units
    have h2 : orderOf ((u⁻¹ : (AdjoinRoot ℓ)ˣ) : AdjoinRoot ℓ) = orderOf u⁻¹ := orderOf_units
    change orderOf ((u⁻¹ : (AdjoinRoot ℓ)ˣ) : AdjoinRoot ℓ) = orderOf (u : AdjoinRoot ℓ)
    rw [h1, h2, orderOf_inv]
  refine ⟨⟨hr_irred, ?_⟩, hr_deg⟩
  rw [hord_eq, hord_inv, hr_deg, hℓ_ord]

/-- **THE ZERO-WEIL RECIPROCAL DERIVATIVE IDENTITY:**
For any `p ∈ (ZMod 2)[X]` with `p(0) = 1`:
`p'(1) + (p.reverse)'(1) = (p.natDegree : ZMod 2) * p(1)`. -/
theorem deriv_eval_one_add_reverse_deriv_eval_one {p : (ZMod 2)[X]} (h0 : p.eval 0 = 1) :
    p.derivative.eval 1 + p.reverse.derivative.eval 1 =
      (p.natDegree : ZMod 2) * p.eval 1 := by
  set a := p.natDegree
  have hr_deg : p.reverse.natDegree = a := reverse_natDegree_eq_of_eval_zero_one h0
  have hderiv_sum : ∀ q : (ZMod 2)[X], q.natDegree ≤ a →
      q.derivative.eval 1 = ∑ i ∈ Finset.range (a + 1), (i : ZMod 2) * q.coeff i := by
    intro q hq
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (Polynomial.natDegree_derivative_le q)
      (Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) hq)))]
    have hshift :
        ∑ i ∈ Finset.range (a + 1), (i : ZMod 2) * q.coeff i =
        ∑ i ∈ Finset.range a, ((i + 1 : ℕ) : ZMod 2) * q.coeff (i + 1) := by
      rw [Finset.sum_range_succ']
      simp
    rw [hshift, Finset.sum_range_succ]
    have hlast : q.derivative.coeff a = 0 := by
      rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < a + 1), zero_mul]
    rw [hlast, one_pow, mul_one, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_derivative, one_pow, mul_one, mul_comm, Nat.cast_add, Nat.cast_one]
  rw [hderiv_sum p le_rfl, hderiv_sum p.reverse hr_deg.le]
  -- Re-index the second sum via `i ↦ a - i` using `Finset.sum_range_reflect`.
  have hrev_sum :
      ∑ i ∈ Finset.range (a + 1), (i : ZMod 2) * p.reverse.coeff i =
      ∑ j ∈ Finset.range (a + 1), ((a - j : ℕ) : ZMod 2) * p.coeff j := by
    have h1 := Finset.sum_range_reflect (fun j => ((a - j : ℕ) : ZMod 2) * p.coeff j) (a + 1)
    rw [← h1]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hi
    rw [coeff_reverse, revAt_le hi]
    have hsub : a - (a + 1 - 1 - i) = i := by omega
    have hsub2 : a + 1 - 1 - i = a - i := by omega
    rw [hsub, hsub2]
  rw [hrev_sum, ← Finset.sum_add_distrib, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hj
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hj, one_pow, mul_one]

/-- **Reciprocal Pairing Corollary for Odd Degree `a ≥ 3`:**
For EVERY primitive `ℓ` of odd degree `a ≥ 3`,
`ℓ'(1) + (ℓ.reverse)'(1) = 1` in `ZMod 2`,
so `ℓ ≠ ℓ.reverse` and **EXACTLY ONE** of `ℓ` and `ℓ.reverse` satisfies `derivative.eval 1 = 0`! -/
theorem reciprocal_pairing_odd {ℓ : (ZMod 2)[X]}
    (hprim : IsPrimitivePoly ℓ) (hdeg : 3 ≤ ℓ.natDegree) (hodd : Odd ℓ.natDegree) :
    ℓ.derivative.eval 1 + ℓ.reverse.derivative.eval 1 = 1 ∧
    ℓ ≠ ℓ.reverse ∧
    (ℓ.derivative.eval 1 = 0 ∨ ℓ.reverse.derivative.eval 1 = 0) := by
  have h0 : ℓ.eval 0 = 1 := zmod2_irred_eval_zero hprim.1 (by omega)
  have h1 : ℓ.eval 1 = 1 := zmod2_irred_eval_one hprim.1 (by omega)
  have hodd2 : (ℓ.natDegree : ZMod 2) = 1 := by
    rcases hodd with ⟨k, hk⟩
    rw [hk, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod 2) 2, zero_mul, zero_add,
      Nat.cast_one]
  have hsum : ℓ.derivative.eval 1 + ℓ.reverse.derivative.eval 1 = 1 := by
    rw [deriv_eval_one_add_reverse_deriv_eval_one h0, hodd2, h1, mul_one]
  have hne : ℓ ≠ ℓ.reverse := by
    intro heq
    rw [← heq, CharTwo.add_self_eq_zero] at hsum
    exact zero_ne_one hsum
  have hor : ℓ.derivative.eval 1 = 0 ∨ ℓ.reverse.derivative.eval 1 = 0 := by
    rcases zmod2_eq_zero_or_one (ℓ.derivative.eval 1) with h | h
    · exact Or.inl h
    · right
      rw [h] at hsum
      have := congrArg (· + (1 : ZMod 2)) hsum
      simpa using this
  exact ⟨hsum, hne, hor⟩

/-! ### Existence & Exact Count of Primitive Polynomials via `GaloisField 2 a` -/

lemma zmod2_char_prime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Every element `ζ ∈ GaloisField 2 a` of maximal multiplicative order `2^a - 1` has
a primitive minimal polynomial `minpoly (ZMod 2) ζ` of exact degree `a`. -/
lemma minpoly_isPrimitivePoly_of_orderOf {a : ℕ} (ha : 1 ≤ a)
    {ζ : GaloisField 2 a} (hord : orderOf ζ = 2 ^ a - 1) :
    let : Fact (Nat.Prime 2) := zmod2_char_prime
    IsPrimitivePoly (minpoly (ZMod 2) ζ) ∧ (minpoly (ZMod 2) ζ).natDegree = a := by
  let : Fact (Nat.Prime 2) := zmod2_char_prime
  have ha0 : a ≠ 0 := by omega
  set ℓ := minpoly (ZMod 2) ζ
  have hint : IsIntegral (ZMod 2) ζ := Algebra.IsIntegral.isIntegral ζ
  have hℓ_irred : Irreducible ℓ := minpoly.irreducible hint
  let : Fact (Irreducible ℓ) := ⟨hℓ_irred⟩
  let : Fintype (AdjoinRoot ℓ) := adjoinRootFintype hℓ_irred.ne_zero
  -- Embed `AdjoinRoot ℓ` into `GaloisField 2 a` sending `root ℓ ↦ ζ`.
  let φ : AdjoinRoot ℓ →+* GaloisField 2 a :=
    AdjoinRoot.lift (algebraMap (ZMod 2) (GaloisField 2 a)) ζ (minpoly.aeval (ZMod 2) ζ)
  have hφ_root : φ (AdjoinRoot.root ℓ) = ζ := AdjoinRoot.lift_root _
  have hord_root : orderOf (AdjoinRoot.root ℓ) = 2 ^ a - 1 := by
    rw [← hord, ← hφ_root]
    exact (orderOf_injective φ.toMonoidHom φ.injective (AdjoinRoot.root ℓ)).symm
  -- Prove `ℓ.natDegree = a`.
  have hdeg_le : ℓ.natDegree ≤ a := by
    have hfr_K : Module.finrank (ZMod 2) (GaloisField 2 a) = a := GaloisField.finrank 2 ha0
    let φa : AdjoinRoot ℓ →ₐ[ZMod 2] GaloisField 2 a :=
      { toRingHom := φ
        commutes' := fun r => AdjoinRoot.lift_of _ }
    have h1 : Module.finrank (ZMod 2) (AdjoinRoot ℓ) ≤ Module.finrank (ZMod 2) (GaloisField 2 a) :=
      LinearMap.finrank_le_finrank_of_injective (f := φa.toLinearMap) φa.injective
    rw [(AdjoinRoot.powerBasis hℓ_irred.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hfr_K] at h1
    exact h1
  have hdeg_ge : a ≤ ℓ.natDegree := by
    have hcard := adjoinRoot_card hℓ_irred.ne_zero
    have hroot_ne0 : AdjoinRoot.root ℓ ≠ 0 := by
      intro h0
      rw [h0, orderOf_zero] at hord_root
      have : 1 ≤ 2 ^ a - 1 := by
        have : 2 ≤ 2 ^ a := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) ha)
        omega
      omega
    have hpow1 : (AdjoinRoot.root ℓ) ^ (2 ^ ℓ.natDegree - 1) = 1 := by
      rw [← hcard]
      exact FiniteField.pow_card_sub_one_eq_one (AdjoinRoot.root ℓ) hroot_ne0
    have hdvd : 2 ^ a - 1 ∣ 2 ^ ℓ.natDegree - 1 := by
      rw [← hord_root]
      exact orderOf_dvd_of_pow_eq_one hpow1
    have hd_pos : 0 < ℓ.natDegree := hℓ_irred.natDegree_pos
    have hpos : 0 < 2 ^ ℓ.natDegree - 1 := by
      have : 2 ≤ 2 ^ ℓ.natDegree :=
        le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hd_pos)
      omega
    have hle : 2 ^ a - 1 ≤ 2 ^ ℓ.natDegree - 1 := Nat.le_of_dvd hpos hdvd
    have hpow_le : 2 ^ a ≤ 2 ^ ℓ.natDegree := by omega
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow_le
  have hdeg_eq : ℓ.natDegree = a := le_antisymm hdeg_le hdeg_ge
  exact ⟨⟨hℓ_irred, hdeg_eq ▸ hord_root⟩, hdeg_eq⟩

/-- **Unconditional Existence of a Primitive Polynomial of Every Degree `a ≥ 1` over `𝔽₂`:** -/
theorem exists_isPrimitivePoly (a : ℕ) (ha : 1 ≤ a) :
    ∃ ℓ : (ZMod 2)[X], IsPrimitivePoly ℓ ∧ ℓ.natDegree = a := by
  let : Fact (Nat.Prime 2) := zmod2_char_prime
  have ha0 : a ≠ 0 := by omega
  let : Fintype (GaloisField 2 a) := Fintype.ofFinite (GaloisField 2 a)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField 2 a)ˣ)
  have hcardK : Fintype.card (GaloisField 2 a) = 2 ^ a := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 a ha0
  have hcardU : Fintype.card (GaloisField 2 a)ˣ = 2 ^ a - 1 := by
    rw [Fintype.card_units, hcardK]
  have hord_g : orderOf g = 2 ^ a - 1 := by
    rw [← hcardU, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hord_val : orderOf (g : GaloisField 2 a) = 2 ^ a - 1 := by
    rw [orderOf_units, hord_g]
  exact ⟨minpoly (ZMod 2) (g : GaloisField 2 a),
    minpoly_isPrimitivePoly_of_orderOf ha hord_val⟩

/-- **Zero-Weil Existence of a Good Primitive Seed for Every Odd `a ≥ 3`:**
For EVERY odd integer `a ≥ 3`, there exists a primitive polynomial `ℓ ∈ (ZMod 2)[X]` of degree `a`
with `ℓ(1) = 1` and `ℓ'(1) = 0`. -/
theorem exists_good_isPrimitivePoly_odd (a : ℕ) (ha : 3 ≤ a) (hodd : Odd a) :
    ∃ ℓ : (ZMod 2)[X], IsPrimitivePoly ℓ ∧ ℓ.natDegree = a ∧
      ℓ.eval 1 = 1 ∧ ℓ.derivative.eval 1 = 0 := by
  obtain ⟨ℓ, hprim, hdeg⟩ := exists_isPrimitivePoly a (by omega)
  have hpair := reciprocal_pairing_odd hprim (hdeg.symm ▸ ha) (hdeg.symm ▸ hodd)
  rcases hpair.2.2 with h0 | h0
  · exact ⟨ℓ, hprim, hdeg, zmod2_irred_eval_one hprim.1 (by omega), h0⟩
  · obtain ⟨hr_prim, hr_deg⟩ := reverse_isPrimitivePoly hprim (by omega)
    exact ⟨ℓ.reverse, hr_prim, hr_deg.trans hdeg,
      zmod2_irred_eval_one hr_prim.1 (by omega), h0⟩

/-! ### Exact Counting Formula: `2 * a * |GoodPrim(a)| = φ(2^a - 1)` for Every Odd `a ≥ 3` -/

/-- The finite set of all polynomials in `(ZMod 2)[X]` of degree `< d` (explicitly constructed
via `Finsupp` / `Fin d → ZMod 2`). -/
def polysOfDegLt (d : ℕ) : Finset (ZMod 2)[X] :=
  (Finset.univ : Finset (Fin d → ZMod 2)).image fun c =>
    ∑ i : Fin d, C (c i) * X ^ (i : ℕ)

lemma mem_polysOfDegLt {d : ℕ} {p : (ZMod 2)[X]} :
    p ∈ polysOfDegLt d ↔ p = 0 ∨ p.natDegree < d := by
  unfold polysOfDegLt
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, _, rfl⟩
    by_cases h0 : (∑ i : Fin d, C (c i) * X ^ (i : ℕ)) = 0
    · exact Or.inl h0
    · right
      by_contra hlt
      have hge : d ≤ (∑ j : Fin d, C (c j) * X ^ (j : ℕ)).natDegree := Nat.le_of_not_lt hlt
      have hne := leadingCoeff_ne_zero.mpr h0
      rw [leadingCoeff, finsetSum_coeff] at hne
      apply hne
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne' : (∑ j : Fin d, C (c j) * X ^ (j : ℕ)).natDegree ≠ (i : ℕ) := by omega
      simp [coeff_C_mul, coeff_X_pow, hne']
  · intro hp
    refine ⟨fun i => p.coeff (i : ℕ), Finset.mem_univ _, ?_⟩
    ext n
    rw [finsetSum_coeff]
    by_cases hn : n < d
    · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin d)]
      · simp [coeff_C_mul, coeff_X_pow]
      · intro i _ hne
        have hval : n ≠ (i : ℕ) := fun h => hne (Fin.ext h.symm)
        simp [coeff_C_mul, coeff_X_pow, hval]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · rcases hp with rfl | hdeg
        · simp
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
      · intro i _
        have hval : n ≠ (i : ℕ) := by omega
        simp [coeff_C_mul, coeff_X_pow, hval]

/-- The finite set of all primitive polynomials of degree `a` over `𝔽₂`. -/
def primPolys (a : ℕ) : Finset (ZMod 2)[X] :=
  (polysOfDegLt (a + 1)).filter fun ℓ => IsPrimitivePoly ℓ ∧ ℓ.natDegree = a

/-- The finite set of all "good" primitive polynomials of degree `a` over `𝔽₂`
(those satisfying `ℓ'(1) = 0`, which give HQ §5 pairs `(Gamma0 B, Gamma1 B)`). -/
def goodPrimPolys (a : ℕ) : Finset (ZMod 2)[X] :=
  (primPolys a).filter fun ℓ => ℓ.derivative.eval 1 = 0

lemma mem_primPolys {a : ℕ} {ℓ : (ZMod 2)[X]} :
    ℓ ∈ primPolys a ↔ IsPrimitivePoly ℓ ∧ ℓ.natDegree = a := by
  unfold primPolys
  rw [Finset.mem_filter, mem_polysOfDegLt]
  constructor
  · exact And.right
  · intro h; exact ⟨Or.inr (by omega), h⟩

lemma mem_goodPrimPolys {a : ℕ} {ℓ : (ZMod 2)[X]} :
    ℓ ∈ goodPrimPolys a ↔ IsPrimitivePoly ℓ ∧ ℓ.natDegree = a ∧ ℓ.derivative.eval 1 = 0 := by
  unfold goodPrimPolys
  rw [Finset.mem_filter, mem_primPolys]
  tauto

/-- **Exact Count of Primitive Polynomials of Degree `a ≥ 1` over `𝔽₂`:**
`a * (primPolys a).card = Nat.totient (2 ^ a - 1)`. -/
theorem card_primPolys_exact (a : ℕ) (ha : 1 ≤ a) :
    a * (primPolys a).card = Nat.totient (2 ^ a - 1) := by
  let : Fact (Nat.Prime 2) := zmod2_char_prime
  have ha0 : a ≠ 0 := by omega
  let : Fintype (GaloisField 2 a) := Fintype.ofFinite (GaloisField 2 a)
  have hcardK : Fintype.card (GaloisField 2 a) = 2 ^ a := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 a ha0
  have hcardU : Fintype.card (GaloisField 2 a)ˣ = 2 ^ a - 1 := by rw [Fintype.card_units, hcardK]
  -- Count elements of `GaloisField 2 a` with `orderOf ζ = 2 ^ a - 1`.
  let PrimElems : Finset (GaloisField 2 a) :=
    Finset.univ.filter fun ζ : GaloisField 2 a => orderOf ζ = 2 ^ a - 1
  have hcard_primElems : PrimElems.card = Nat.totient (2 ^ a - 1) := by
    let PrimUnits : Finset (GaloisField 2 a)ˣ :=
      Finset.univ.filter fun u : (GaloisField 2 a)ˣ => orderOf u = 2 ^ a - 1
    have hbij : PrimElems.card = PrimUnits.card := by
      refine Finset.card_bij (fun ζ hζ => Units.mk0 ζ (by
          have hord := (Finset.mem_filter.mp hζ).2
          intro h0; rw [h0, orderOf_zero] at hord
          have : 2 ≤ 2 ^ a := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) ha)
          omega))
        (fun ζ hζ => by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hord := (Finset.mem_filter.mp hζ).2
          rw [← orderOf_units]
          exact hord)
        (fun ζ₁ _ ζ₂ _ heq => congrArg Units.val heq)
        (fun u hu => ⟨(u : GaloisField 2 a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [orderOf_units]; exact (Finset.mem_filter.mp hu).2⟩, by simp⟩)
    rw [hbij]
    have hdvd : 2 ^ a - 1 ∣ Fintype.card (GaloisField 2 a)ˣ := hcardU ▸ dvd_rfl
    have htot := IsCyclic.card_orderOf_eq_totient (α := (GaloisField 2 a)ˣ) hdvd
    simpa [PrimUnits] using htot
  -- Fiberwise count over `f : GaloisField 2 a → (ZMod 2)[X] := fun ζ => minpoly (ZMod 2) ζ`.
  have hmaps : ∀ ζ ∈ PrimElems, minpoly (ZMod 2) ζ ∈ primPolys a := fun ζ hζ =>
    mem_primPolys.mpr (minpoly_isPrimitivePoly_of_orderOf ha (Finset.mem_filter.mp hζ).2)
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  -- Every `ℓ ∈ primPolys a` has exact fiber cardinality `a`!
  have hfiber : ∀ ℓ ∈ primPolys a,
      (PrimElems.filter fun ζ => minpoly (ZMod 2) ζ = ℓ).card = a := by
    intro ℓ hℓ
    obtain ⟨hprim, hdeg⟩ := mem_primPolys.mp hℓ
    let : Fact (Irreducible ℓ) := ⟨hprim.1⟩
    let : Fintype (AdjoinRoot ℓ) := adjoinRootFintype hprim.1.ne_zero
    -- `ℓ ∣ X^(2^a) - X`, and `X^(2^a) - X` splits in `GaloisField 2 a`!
    have hℓ_dvd_gal : ℓ ∣ (X ^ (2 ^ a) - X : (ZMod 2)[X]) := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X]
      have hcard : Fintype.card (AdjoinRoot ℓ) = 2 ^ a :=
        (adjoinRoot_card hprim.1.ne_zero).trans (by rw [hdeg])
      have hfrob : (AdjoinRoot.root ℓ) ^ (2 ^ a) = AdjoinRoot.root ℓ := by
        simpa [hcard] using FiniteField.pow_card (AdjoinRoot.root ℓ)
      rw [hfrob, sub_self]
    have hgal_ne : (X ^ (2 ^ a) - X : (ZMod 2)[X]) ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun f : (ZMod 2)[X] => f.coeff (2 ^ a)) h0
      have hgt : 1 < 2 ^ a := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by norm_num) ha)
      simp [coeff_X_pow, coeff_X, hgt.ne] at hcoeff
    have hgal_splits :
        ((X ^ (2 ^ a) - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) (GaloisField 2 a))).Splits := by
      have hsf := FiniteField.isSplittingField_sub (GaloisField 2 a) (ZMod 2)
      have hsp := hsf.splits
      simpa [hcardK] using hsp
    have hℓ_splits : (ℓ.map (algebraMap (ZMod 2) (GaloisField 2 a))).Splits :=
      hgal_splits.of_dvd (Polynomial.map_ne_zero hgal_ne)
        (Polynomial.map_dvd (algebraMap (ZMod 2) (GaloisField 2 a)) hℓ_dvd_gal)
    have hℓ_sep : ℓ.Separable :=
      (galois_poly_separable 2 (2 ^ a) (dvd_pow_self 2 ha0)).of_dvd hℓ_dvd_gal
    have hnodup : (ℓ.map (algebraMap (ZMod 2) (GaloisField 2 a))).roots.Nodup :=
      Polynomial.nodup_roots (hℓ_sep.map)
    have hcard_roots : (ℓ.map (algebraMap (ZMod 2) (GaloisField 2 a))).roots.toFinset.card = a := by
      rw [Multiset.toFinset_card_of_nodup hnodup,
        Polynomial.splits_iff_card_roots.mp hℓ_splits, Polynomial.natDegree_map, hdeg]
    -- Show `PrimElems.filter (minpoly = ℓ) = (ℓ.map ...).roots.toFinset`!
    have hset_eq : (PrimElems.filter fun ζ => minpoly (ZMod 2) ζ = ℓ) =
        (ℓ.map (algebraMap (ZMod 2) (GaloisField 2 a))).roots.toFinset := by
      ext ζ
      simp only [Finset.mem_filter, PrimElems, Finset.mem_univ, true_and,
        Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hprim.1.ne_zero),
        Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def]
      constructor
      · rintro ⟨_, rfl⟩
        exact minpoly.aeval (ZMod 2) ζ
      · intro haeval
        have hmin_eq : minpoly (ZMod 2) ζ = ℓ := by
          have hdvd := minpoly.dvd (ZMod 2) ζ haeval
          have hmon : ℓ.Monic := zmod2_monic_of_ne_zero hprim.1.ne_zero
          have hint : IsIntegral (ZMod 2) ζ := Algebra.IsIntegral.isIntegral (R := ZMod 2) ζ
          have hmin_irred := minpoly.irreducible hint
          exact Polynomial.eq_of_monic_of_associated (minpoly.monic hint)
            hmon (hmin_irred.associated_of_dvd hprim.1 hdvd)
        let ψ : AdjoinRoot ℓ →+* GaloisField 2 a :=
          AdjoinRoot.lift (algebraMap (ZMod 2) (GaloisField 2 a)) ζ haeval
        have hψ_root : ψ (AdjoinRoot.root ℓ) = ζ := AdjoinRoot.lift_root _
        have hordζ : orderOf ζ = 2 ^ a - 1 := by
          rw [← hψ_root]
          have hinj := orderOf_injective ψ.toMonoidHom ψ.injective (AdjoinRoot.root ℓ)
          change orderOf (ψ.toMonoidHom (AdjoinRoot.root ℓ)) = 2 ^ a - 1
          rw [hinj, hprim.2, hdeg]
        exact ⟨hordζ, hmin_eq⟩
    rw [hset_eq, hcard_roots]
  rw [hcard_primElems] at hpart
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm] at hpart
  exact hpart.symm

/-- **Zero-Weil Exact Half Count via Reciprocal Pairing:**
For EVERY odd `a ≥ 3`, **EXACTLY HALF** of all primitive polynomials of degree `a` satisfy `ℓ'(1) = 0`:
`2 * (goodPrimPolys a).card = (primPolys a).card` and
`2 * a * (goodPrimPolys a).card = Nat.totient (2 ^ a - 1)`. -/
theorem card_goodPrimPolys_odd (a : ℕ) (ha : 3 ≤ a) (hodd : Odd a) :
    2 * (goodPrimPolys a).card = (primPolys a).card ∧
    2 * a * (goodPrimPolys a).card = Nat.totient (2 ^ a - 1) := by
  let Bad := (primPolys a).filter fun ℓ => ℓ.derivative.eval 1 ≠ 0
  have hdisj : Disjoint (goodPrimPolys a) Bad := by
    refine Finset.disjoint_left.mpr fun ℓ h1 h2 => ?_
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : goodPrimPolys a ∪ Bad = primPolys a := by
    ext ℓ
    simp only [Finset.mem_union, goodPrimPolys, Bad, Finset.mem_filter]
    tauto
  have hbij : (goodPrimPolys a).card = Bad.card := by
    refine Finset.card_bij (fun ℓ _ => ℓ.reverse) ?_ ?_ ?_
    · intro ℓ hℓ
      obtain ⟨hprim, hdeg, hd0⟩ := mem_goodPrimPolys.mp hℓ
      obtain ⟨hr_prim, hr_deg⟩ := reverse_isPrimitivePoly hprim (by omega)
      have hpair := reciprocal_pairing_odd hprim (by omega) (hdeg.symm ▸ hodd)
      refine Finset.mem_filter.mpr ⟨mem_primPolys.mpr ⟨hr_prim, hr_deg.trans hdeg⟩, ?_⟩
      have hsum := hpair.1
      rw [hd0, zero_add] at hsum
      rw [hsum]; exact one_ne_zero
    · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ heq
      obtain ⟨hprim₁, hdeg₁, _⟩ := mem_goodPrimPolys.mp hℓ₁
      obtain ⟨hprim₂, hdeg₂, _⟩ := mem_goodPrimPolys.mp hℓ₂
      have h0₁ := zmod2_irred_eval_zero hprim₁.1 (by omega)
      have h0₂ := zmod2_irred_eval_zero hprim₂.1 (by omega)
      have := congrArg Polynomial.reverse heq
      rwa [reverse_reverse_of_eval_zero_one h0₁, reverse_reverse_of_eval_zero_one h0₂] at this
    · intro ℓ hℓ
      obtain ⟨hℓ_prim, hne0⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨hprim, hdeg⟩ := mem_primPolys.mp hℓ_prim
      obtain ⟨hr_prim, hr_deg⟩ := reverse_isPrimitivePoly hprim (by omega)
      have h0 := zmod2_irred_eval_zero hprim.1 (by omega)
      have hpair := reciprocal_pairing_odd hprim (by omega) (hdeg.symm ▸ hodd)
      have h1 : ℓ.derivative.eval 1 = 1 := zmod2_eq_one_of_ne_zero hne0
      have hr0 : ℓ.reverse.derivative.eval 1 = 0 := by
        have hsum := hpair.1
        rw [h1] at hsum
        have := congrArg (· + (1 : ZMod 2)) hsum
        simpa using this
      exact ⟨ℓ.reverse, mem_goodPrimPolys.mpr ⟨hr_prim, hr_deg.trans hdeg, hr0⟩,
        reverse_reverse_of_eval_zero_one h0⟩
  have h2 : 2 * (goodPrimPolys a).card = (primPolys a).card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, ← hbij, two_mul]
  have htot := card_primPolys_exact a (by omega)
  refine ⟨h2, ?_⟩
  rw [mul_assoc, mul_comm a, ← mul_assoc, h2, mul_comm, htot]

/-! ### Simultaneous irreducibility and counting -/

/-- **Main Theorem A1 (Unconditional Existence at Every Odd Degree `a ≥ 3`):**
For EVERY odd `a ≥ 3`, there exists a monic `B ∈ (ZMod 2)[X]` of exact degree `2^(a - 1) - 2`
such that BOTH `Gamma0 B` and `Gamma1 B` are irreducible of degree `2^a - 1` (and distinct!). -/
theorem hq_f2_zero_weil_exists_simultaneous_irred (a : ℕ) (ha : 3 ≤ a) (hodd : Odd a) :
    ∃ B : (ZMod 2)[X],
      B.Monic ∧
      B.natDegree = 2 ^ (a - 1) - 2 ∧
      Irreducible (Gamma0 B) ∧
      Irreducible (Gamma1 B) ∧
      (Gamma0 B).natDegree = 2 ^ a - 1 ∧
      (Gamma1 B).natDegree = 2 ^ a - 1 ∧
      Gamma0 B ≠ Gamma1 B := by
  obtain ⟨ℓ, hprim, hdeg, _, hd0⟩ := exists_good_isPrimitivePoly_odd a ha hodd
  have h := hq_f2_simultaneous_irred_of_good_primitive hprim (hdeg.symm ▸ ha) hd0
  rw [hdeg] at h
  obtain ⟨hmon, hBdeg, hG0, hG1, hG0deg, hG1deg⟩ := h
  refine ⟨hqInputB ℓ, hmon, hBdeg, hG0, hG1, hG0deg, hG1deg, Gamma0_ne_Gamma1 hmon.ne_zero⟩

/-- The finite set of all monic `B ∈ (ZMod 2)[X]` of exact degree `2^(a - 1) - 2` for which
BOTH `Gamma0 B` and `Gamma1 B` are irreducible. -/
def goodSimultaneousInputs (a : ℕ) : Finset (ZMod 2)[X] :=
  (polysOfDegLt (2 ^ (a - 1) - 1)).filter fun B =>
    B.Monic ∧ B.natDegree = 2 ^ (a - 1) - 2 ∧ Irreducible (Gamma0 B) ∧ Irreducible (Gamma1 B)

/-- **Main Theorem A2 (Unconditional Explicit Lower Bound `φ(2^a - 1) / (2 * a)` at Every Odd `a ≥ 3`):**
For EVERY odd `a ≥ 3`, there are at least `φ(2^a - 1) / (2 * a)` (with `2 * a ∣ φ(2^a - 1)`)
distinct monic polynomials `B ∈ (ZMod 2)[X]` of exact degree `2^(a - 1) - 2` for which
BOTH `Gamma0 B` and `Gamma1 B` are irreducible! -/
theorem hq_f2_zero_weil_card_simultaneous_irred (a : ℕ) (ha : 3 ≤ a) (hodd : Odd a) :
    Nat.totient (2 ^ a - 1) / (2 * a) ≤ (goodSimultaneousInputs a).card ∧
    2 * a * (goodPrimPolys a).card = Nat.totient (2 ^ a - 1) ∧
    (goodPrimPolys a).card ≤ (goodSimultaneousInputs a).card := by
  have hcnt := (card_goodPrimPolys_odd a ha hodd).2
  have hle : (goodPrimPolys a).card ≤ (goodSimultaneousInputs a).card := by
    have hinj : Set.InjOn hqInputB (goodPrimPolys a : Set (ZMod 2)[X]) := by
      intro ℓ₁ h₁ ℓ₂ h₂ heq
      obtain ⟨hp₁, hd₁, hdv₁⟩ := mem_goodPrimPolys.mp (Finset.mem_coe.mp h₁)
      obtain ⟨hp₂, hd₂, hdv₂⟩ := mem_goodPrimPolys.mp (Finset.mem_coe.mp h₂)
      exact hqInputB_injOn (by omega) (zmod2_irred_eval_one hp₁.1 (by omega)) hdv₁
        (by omega) (zmod2_irred_eval_one hp₂.1 (by omega)) hdv₂ heq
    rw [← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card fun B hB => ?_
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hprim, hdeg, hdv⟩ := mem_goodPrimPolys.mp hℓ
    have h := hq_f2_simultaneous_irred_of_good_primitive hprim (by omega) hdv
    rw [hdeg] at h
    obtain ⟨hmon, hBdeg, hG0, hG1, _, _⟩ := h
    have h4 : 4 ≤ 2 ^ (a - 1) :=
      le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
    refine Finset.mem_filter.mpr ⟨mem_polysOfDegLt.mpr (Or.inr (by omega)), hmon, hBdeg, hG0, hG1⟩
  have hdiv : Nat.totient (2 ^ a - 1) / (2 * a) = (goodPrimPolys a).card := by
    rw [← hcnt, Nat.mul_div_right _ (by omega)]
  exact ⟨hdiv ▸ hle, hcnt, hle⟩

/-- **Main Theorem A3 (Unconditional Infinitude of Simultaneous Irreducible Pairs over `𝔽₂[T]`):**
There are INFINITELY MANY polynomials `B ∈ (ZMod 2)[X]` such that BOTH
`Gamma0 B = 1 + (X + 1) B + X (X + 1)^2 B^2` AND
`Gamma1 B = 1 + X B + X^2 (X + 1) B^2` are irreducible in `(ZMod 2)[X]`! -/
theorem hq_f2_zero_weil_infinite_simultaneous_irred :
    {B : (ZMod 2)[X] | Irreducible (Gamma0 B) ∧ Irreducible (Gamma1 B)}.Infinite := by
  let f : ℕ → (ZMod 2)[X] := fun k =>
    (hq_f2_zero_weil_exists_simultaneous_irred (2 * k + 3) (by omega) ⟨k + 1, by omega⟩).choose
  have hf_spec : ∀ k : ℕ,
      (f k).natDegree = 2 ^ (2 * k + 2) - 2 ∧
      Irreducible (Gamma0 (f k)) ∧ Irreducible (Gamma1 (f k)) := fun k => by
    have h := (hq_f2_zero_weil_exists_simultaneous_irred (2 * k + 3) (by omega)
      ⟨k + 1, by omega⟩).choose_spec
    exact ⟨by simpa using h.2.1, h.2.2.1, h.2.2.2.1⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    have h1 := (hf_spec k₁).1
    have h2 := (hf_spec k₂).1
    rw [heq] at h1
    have hpow_ge : ∀ k : ℕ, 4 ≤ 2 ^ (2 * k + 2) := fun k =>
      le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hpow_eq : 2 ^ (2 * k₁ + 2) = 2 ^ (2 * k₂ + 2) := by
      have := hpow_ge k₁; have := hpow_ge k₂; omega
    have hexp := Nat.pow_right_injective (by norm_num : 1 < 2) hpow_eq
    omega
  refine Set.infinite_of_injective_forall_mem hf_inj fun k => ?_
  exact ⟨(hf_spec k).2.1, (hf_spec k).2.2⟩

end BHFF.HQF2ZeroWeil

/-!
## Part B: Dickson Bidirectional Irreducibility Equivalence over `𝔽₂[T]`

In `(ZMod 2)[X]`, define the Dickson sequence `D_0 = 0`, `D_1 = X`, `D_{m+2} = X * D_{m+1} + D_m`,
and for `m ≥ 4`:
- `dicksonF m = 1 + D_m + D_{m - 3}` (degree `m`),
- `dicksonQ m = (dicksonF m)^2 + dicksonF m + (X^3 + X + 1)` (degree `2m`).

We prove that for every
even `m ≥ 4` with `¬ (3 ∣ m)`:
`Irreducible (dicksonF m) ↔ Irreducible (dicksonQ m)`!
-/

namespace BHFF.DicksonEquiv

open BHFF.HQF2ZeroWeil

/-- The Dickson polynomial sequence `D_m(X) ∈ (ZMod 2)[X]`:
`D_0 = 0`, `D_1 = X`, `D_{m+2} = X * D_{m+1} + D_m`. -/
def dickson : ℕ → (ZMod 2)[X]
  | 0 => 0
  | 1 => X
  | m + 2 => X * dickson (m + 1) + dickson m

/-- The fixed cubic polynomial `b(T) = T^3 + T + 1 ∈ (ZMod 2)[X]`. -/
def dicksonB : (ZMod 2)[X] := X ^ 3 + X + 1

/-- The Dickson family `F_m = 1 + D_m + D_{m - 3} ∈ (ZMod 2)[X]`. -/
def dicksonF (m : ℕ) : (ZMod 2)[X] := 1 + dickson m + dickson (m - 3)

/-- The paired Artin–Schreier quadratic `Q_m = F_m^2 + F_m + (X^3 + X + 1) ∈ (ZMod 2)[X]`. -/
def dicksonQ (m : ℕ) : (ZMod 2)[X] := (dicksonF m) ^ 2 + dicksonF m + dicksonB

/-- The norm polynomial `P_m(S) = S + (D_m + D_{m-1} + D_{m-2} + D_{m-3})(S + 1) ∈ (ZMod 2)[X]`. -/
def dicksonP (m : ℕ) : (ZMod 2)[X] :=
  X + (dickson m + dickson (m - 1) + dickson (m - 2) + dickson (m - 3)).comp (X + 1)

/-- The Artin–Schreier pullback `R_m(X) = P_m(X^2 + X) ∈ (ZMod 2)[X]`. -/
def dicksonR (m : ℕ) : (ZMod 2)[X] := (dicksonP m).comp (X ^ 2 + X)

@[simp] lemma dickson_zero : dickson 0 = 0 := rfl
@[simp] lemma dickson_one : dickson 1 = X := rfl
lemma dickson_two : dickson 2 = X ^ 2 := by simp [dickson, sq]
lemma dickson_three : dickson 3 = X ^ 3 + X := by simp [dickson]; ring

lemma dickson_add_two (m : ℕ) : dickson (m + 2) = X * dickson (m + 1) + dickson m := rfl

lemma dickson_natDegree_and_monic :
    ∀ m : ℕ, 1 ≤ m → (dickson m).natDegree = m ∧ (dickson m).Monic := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    match m with
    | 0 => omega
    | 1 => simp [dickson, monic_X]
    | 2 =>
      rw [dickson_two, natDegree_X_pow]
      exact ⟨rfl, monic_X_pow 2⟩
    | k + 3 =>
      obtain ⟨hd2, hm2⟩ := ih (k + 2) (by omega) (by omega)
      obtain ⟨hd1, hm1⟩ := ih (k + 1) (by omega) (by omega)
      rw [dickson_add_two]
      have hX_ne : (X : (ZMod 2)[X]) ≠ 0 := X_ne_zero
      have hlt : (dickson (k + 1)).natDegree < (X * dickson (k + 2)).natDegree := by
        rw [natDegree_mul hX_ne hm2.ne_zero, natDegree_X, hd2, hd1]; omega
      have hdeg : (X * dickson (k + 2) + dickson (k + 1)).natDegree = k + 3 := by
        rw [natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_mul hX_ne hm2.ne_zero,
          natDegree_X, hd2]; omega
      have hne : X * dickson (k + 2) + dickson (k + 1) ≠ 0 := by
        intro h0; rw [h0, natDegree_zero] at hdeg; omega
      exact ⟨hdeg, zmod2_monic_of_ne_zero hne⟩

lemma dickson_natDegree {m : ℕ} (hm : 1 ≤ m) : (dickson m).natDegree = m :=
  (dickson_natDegree_and_monic m hm).1

lemma dickson_monic {m : ℕ} (hm : 1 ≤ m) : (dickson m).Monic :=
  (dickson_natDegree_and_monic m hm).2

/-- **Dickson Evaluation Identity:** in any char-2 field `K` (algebra over `ZMod 2`),
for every `u ≠ 0` and `j : ℕ`, `aeval (u + u⁻¹) (dickson j) = u ^ j + u⁻¹ ^ j`. -/
theorem aeval_dickson_add_inv {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {u : K} (hu : u ≠ 0) :
    ∀ j : ℕ, aeval (u + u⁻¹) (dickson j) = u ^ j + u⁻¹ ^ j := by
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [dickson, CharTwo.add_self_eq_zero]
    | 1 => simp [dickson]
    | k + 2 =>
      rw [dickson_add_two, map_add, map_mul, aeval_X, ih (k + 1) (by omega), ih k (by omega)]
      have hu1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
      have h1 : u * u⁻¹ ^ (k + 1) = u⁻¹ ^ k := by
        rw [pow_succ', ← mul_assoc, hu1, one_mul]
      have h2 : u⁻¹ * u ^ (k + 1) = u ^ k := by
        rw [pow_succ', ← mul_assoc, mul_comm u⁻¹ u, hu1, one_mul]
      have hchar : ∀ x : K, x + x = 0 := CharTwo.add_self_eq_zero
      calc
        (u + u⁻¹) * (u ^ (k + 1) + u⁻¹ ^ (k + 1)) + (u ^ k + u⁻¹ ^ k)
            = u ^ (k + 2) + u⁻¹ ^ (k + 2) +
              ((u * u⁻¹ ^ (k + 1) + u⁻¹ ^ k) + (u⁻¹ * u ^ (k + 1) + u ^ k)) := by
              rw [pow_succ', pow_succ']; ring
        _ = u ^ (k + 2) + u⁻¹ ^ (k + 2) := by
              rw [h1, h2, hchar, hchar, add_zero, add_zero]

/-- **Dickson Derivative Identity:** `X * (dickson j)' = (j : ZMod 2) * dickson j`. -/
theorem X_mul_dickson_derivative :
    ∀ j : ℕ, X * (dickson j).derivative = C (j : ZMod 2) * dickson j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [dickson]
    | 1 => simp [dickson]
    | k + 2 =>
      rw [dickson_add_two, map_add, derivative_mul, derivative_X, one_mul, mul_add, mul_add,
        ih k (by omega)]
      have hmid : X * (X * (dickson (k + 1)).derivative) =
          X * (C ((k + 1 : ℕ) : ZMod 2) * dickson (k + 1)) := by
        rw [ih (k + 1) (by omega)]
      rw [hmid]
      have hcast2 : ((k + 2 : ℕ) : ZMod 2) = (k : ZMod 2) := by
        rw [Nat.cast_add, CharP.cast_eq_zero (ZMod 2) 2, add_zero]
      have hcast1 : (1 : ZMod 2) + ((k + 1 : ℕ) : ZMod 2) = (k : ZMod 2) := by
        rw [Nat.cast_add, Nat.cast_one]
        have h2 : (1 : ZMod 2) + 1 = 0 := CharTwo.add_self_eq_zero 1
        calc
          (1 : ZMod 2) + ((k : ZMod 2) + 1) = (k : ZMod 2) + (1 + 1) := by ring
          _ = (k : ZMod 2) := by rw [h2, add_zero]
      rw [hcast2]
      calc
        X * dickson (k + 1) + X * (C ((k + 1 : ℕ) : ZMod 2) * dickson (k + 1)) +
            C (k : ZMod 2) * dickson k
            = C ((1 : ZMod 2) + ((k + 1 : ℕ) : ZMod 2)) * (X * dickson (k + 1)) +
              C (k : ZMod 2) * dickson k := by rw [map_add, C_1]; ring
        _ = C (k : ZMod 2) * (X * dickson (k + 1) + dickson k) := by rw [hcast1]; ring

lemma dickson_derivative_even {m : ℕ} (heven : Even m) : (dickson m).derivative = 0 := by
  have h := X_mul_dickson_derivative m
  rcases heven with ⟨k, rfl⟩
  have hm0 : ((k + k : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_add, CharTwo.add_self_eq_zero]
  rw [hm0, C_0, zero_mul] at h
  exact mul_left_cancel₀ X_ne_zero (by simpa using h)

lemma dickson_derivative_odd_diff {m : ℕ} (hm : 4 ≤ m) (heven : Even m) :
    (dickson (m - 1) + dickson (m - 3)).derivative = dickson (m - 2) := by
  have hm1_odd : ((m - 1 : ℕ) : ZMod 2) = 1 := by
    rcases heven with ⟨k, rfl⟩
    have hk : k + k - 1 = 2 * (k - 1) + 1 := by omega
    rw [hk, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod 2) 2, zero_mul, zero_add,
      Nat.cast_one]
  have hm3_odd : ((m - 3 : ℕ) : ZMod 2) = 1 := by
    rcases heven with ⟨k, rfl⟩
    have hk : k + k - 3 = 2 * (k - 2) + 1 := by omega
    rw [hk, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod 2) 2, zero_mul, zero_add,
      Nat.cast_one]
  have h1 := X_mul_dickson_derivative (m - 1)
  have h3 := X_mul_dickson_derivative (m - 3)
  rw [hm1_odd, C_1, one_mul] at h1
  rw [hm3_odd, C_1, one_mul] at h3
  have hrec : dickson (m - 1) = X * dickson (m - 2) + dickson (m - 3) := by
    have hidx : m - 1 = (m - 3) + 2 := by omega
    have hidx2 : m - 2 = (m - 3) + 1 := by omega
    rw [hidx, hidx2, dickson_add_two]
  have hsum : dickson (m - 1) + dickson (m - 3) = X * dickson (m - 2) := by
    rw [hrec, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  apply mul_left_cancel₀ X_ne_zero
  rw [map_add, mul_add, h1, h3, hsum]

/-- **Exact Derivative of `dicksonP m` for Even `m ≥ 4`:**
`(dicksonP m)' = 1 + (dickson (m - 2)).comp (X + 1) ≠ 0`. -/
theorem dicksonP_derivative {m : ℕ} (hm : 4 ≤ m) (heven : Even m) :
    (dicksonP m).derivative = 1 + (dickson (m - 2)).comp (X + 1) ∧
    (dicksonP m).derivative ≠ 0 := by
  have heven2 : Even (m - 2) := by
    rcases heven with ⟨k, rfl⟩; exact ⟨k - 1, by omega⟩
  have hderiv_sum : (dickson m + dickson (m - 1) + dickson (m - 2) + dickson (m - 3)).derivative =
      dickson (m - 2) := by
    have hrearr : dickson m + dickson (m - 1) + dickson (m - 2) + dickson (m - 3) =
        dickson m + dickson (m - 2) + (dickson (m - 1) + dickson (m - 3)) := by ring
    rw [hrearr, map_add, map_add, dickson_derivative_even heven, dickson_derivative_even heven2,
      dickson_derivative_odd_diff hm heven, zero_add, zero_add]
  have hP' : (dicksonP m).derivative = 1 + (dickson (m - 2)).comp (X + 1) := by
    unfold dicksonP
    rw [map_add, derivative_X, derivative_comp, hderiv_sum, map_add, derivative_X, derivative_one,
      add_zero, one_mul]
  have hne : (dicksonP m).derivative ≠ 0 := by
    rw [hP']
    intro h0
    have h1 : (dickson (m - 2)).comp (X + 1) = 1 := (CharTwo.add_eq_zero.mp h0).symm
    have hdeg := congrArg Polynomial.natDegree h1
    rw [natDegree_comp_X_add_one, dickson_natDegree (by omega), natDegree_one] at hdeg
    omega
  exact ⟨hP', hne⟩

/-- **Exact Derivative of `dicksonR m` for Even `m ≥ 4`:** `(dicksonR m)' ≠ 0`. -/
theorem dicksonR_derivative_ne_zero {m : ℕ} (hm : 4 ≤ m) (heven : Even m) :
    (dicksonR m).derivative ≠ 0 := by
  have hderiv : (dicksonR m).derivative = (dicksonP m).derivative.comp (X ^ 2 + X) := by
    unfold dicksonR
    rw [derivative_comp, map_add, derivative_X_pow, derivative_X]
    have h2 : ((2 : ℕ) : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
    rw [C_eq_natCast, h2, zero_mul, zero_add, one_mul]
  rw [hderiv]
  obtain ⟨hP', _⟩ := dicksonP_derivative hm heven
  have hP'_deg : (dicksonP m).derivative.natDegree = m - 2 := by
    rw [hP', add_comm, natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_comp_X_add_one, dickson_natDegree (by omega)]
    · rw [natDegree_one, natDegree_comp_X_add_one, dickson_natDegree (by omega)]; omega
  have hq_deg : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · rw [natDegree_X, natDegree_X_pow]; norm_num
  intro h0
  have hd := congrArg Polynomial.natDegree h0
  rw [natDegree_comp, hP'_deg, hq_deg, natDegree_zero] at hd
  omega

/-- Degrees and monicity of `dicksonF m`, `dicksonQ m`, `dicksonP m`, `dicksonR m` for `m ≥ 4`. -/
lemma dicksonF_natDegree_and_monic {m : ℕ} (hm : 4 ≤ m) :
    (dicksonF m).natDegree = m ∧ (dicksonF m).Monic := by
  unfold dicksonF
  have hlt1 : (1 : (ZMod 2)[X]).natDegree < (dickson m).natDegree := by
    rw [natDegree_one, dickson_natDegree (by omega)]; omega
  have hlt2 : (dickson (m - 3)).natDegree < (1 + dickson m).natDegree := by
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt hlt1,
      dickson_natDegree (by omega), dickson_natDegree (by omega)]; omega
  have hdeg : (1 + dickson m + dickson (m - 3)).natDegree = m := by
    rw [natDegree_add_eq_left_of_natDegree_lt hlt2, add_comm,
      natDegree_add_eq_left_of_natDegree_lt hlt1, dickson_natDegree (by omega)]
  have hne : 1 + dickson m + dickson (m - 3) ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  exact ⟨hdeg, zmod2_monic_of_ne_zero hne⟩

lemma dicksonB_natDegree : dicksonB.natDegree = 3 := by
  unfold dicksonB
  have h1 : (X : (ZMod 2)[X]).natDegree < (X ^ 3 : (ZMod 2)[X]).natDegree := by
    rw [natDegree_X, natDegree_X_pow]; norm_num
  have h2 : (1 : (ZMod 2)[X]).natDegree < (X ^ 3 + X : (ZMod 2)[X]).natDegree := by
    rw [natDegree_one, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]; norm_num
  rw [natDegree_add_eq_left_of_natDegree_lt h2, natDegree_add_eq_left_of_natDegree_lt h1,
    natDegree_X_pow]

lemma dicksonQ_natDegree_and_monic {m : ℕ} (hm : 4 ≤ m) :
    (dicksonQ m).natDegree = 2 * m ∧ (dicksonQ m).Monic := by
  unfold dicksonQ
  obtain ⟨hFdeg, hFmon⟩ := dicksonF_natDegree_and_monic hm
  have hsq_deg : ((dicksonF m) ^ 2).natDegree = 2 * m := by
    rw [hFmon.natDegree_pow, hFdeg]
  have hlt1 : (dicksonF m).natDegree < ((dicksonF m) ^ 2).natDegree := by omega
  have hlt2 : dicksonB.natDegree < ((dicksonF m) ^ 2 + dicksonF m).natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt hlt1, hsq_deg, dicksonB_natDegree]; omega
  have hdeg : ((dicksonF m) ^ 2 + dicksonF m + dicksonB).natDegree = 2 * m := by
    rw [natDegree_add_eq_left_of_natDegree_lt hlt2, natDegree_add_eq_left_of_natDegree_lt hlt1,
      hsq_deg]
  have hne : (dicksonF m) ^ 2 + dicksonF m + dicksonB ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  exact ⟨hdeg, zmod2_monic_of_ne_zero hne⟩

lemma dicksonP_natDegree_and_monic {m : ℕ} (hm : 4 ≤ m) :
    (dicksonP m).natDegree = m ∧ (dicksonP m).Monic := by
  unfold dicksonP
  have hsum_deg : (dickson m + dickson (m - 1) + dickson (m - 2) + dickson (m - 3)).natDegree = m := by
    have hd1 : (dickson (m - 1)).natDegree < (dickson m).natDegree := by
      rw [dickson_natDegree (by omega), dickson_natDegree (by omega)]; omega
    have hd2 : (dickson (m - 2)).natDegree < (dickson m + dickson (m - 1)).natDegree := by
      rw [natDegree_add_eq_left_of_natDegree_lt hd1,
        dickson_natDegree (by omega), dickson_natDegree (by omega)]; omega
    have hd3 : (dickson (m - 3)).natDegree <
        (dickson m + dickson (m - 1) + dickson (m - 2)).natDegree := by
      rw [natDegree_add_eq_left_of_natDegree_lt hd2, natDegree_add_eq_left_of_natDegree_lt hd1,
        dickson_natDegree (by omega), dickson_natDegree (by omega)]; omega
    rw [natDegree_add_eq_left_of_natDegree_lt hd3, natDegree_add_eq_left_of_natDegree_lt hd2,
      natDegree_add_eq_left_of_natDegree_lt hd1, dickson_natDegree (by omega)]
  have hlt : (X : (ZMod 2)[X]).natDegree <
      ((dickson m + dickson (m - 1) + dickson (m - 2) + dickson (m - 3)).comp (X + 1)).natDegree := by
    rw [natDegree_X, natDegree_comp_X_add_one, hsum_deg]; omega
  have hdeg : (X + (dickson m + dickson (m - 1) + dickson (m - 2) + dickson (m - 3)).comp (X + 1)).natDegree = m := by
    rw [add_comm, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_comp_X_add_one, hsum_deg]
  have hne : X + (dickson m + dickson (m - 1) + dickson (m - 2) + dickson (m - 3)).comp (X + 1) ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  exact ⟨hdeg, zmod2_monic_of_ne_zero hne⟩

lemma dicksonR_natDegree_and_monic {m : ℕ} (hm : 4 ≤ m) :
    (dicksonR m).natDegree = 2 * m ∧ (dicksonR m).Monic := by
  unfold dicksonR
  have hq_deg : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · rw [natDegree_X, natDegree_X_pow]; norm_num
  have hdeg : ((dicksonP m).comp (X ^ 2 + X)).natDegree = 2 * m := by
    rw [natDegree_comp, (dicksonP_natDegree_and_monic hm).1, hq_deg, mul_comm]
  have hne : (dicksonP m).comp (X ^ 2 + X) ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hdeg; omega
  exact ⟨hdeg, zmod2_monic_of_ne_zero hne⟩

/-- **Subleading Coefficient of `dicksonP m` is `1` for Even `m ≥ 4`:**
`(dicksonP m).coeff (m - 1) = 1`. -/
theorem dicksonP_coeff_subleading {m : ℕ} (hm : 4 ≤ m) (heven : Even m) :
    (dicksonP m).coeff (m - 1) = 1 := by
  unfold dicksonP
  rw [add_comp, add_comp, add_comp, coeff_add, coeff_add, coeff_add, coeff_add]
  have hX : (X : (ZMod 2)[X]).coeff (m - 1) = 0 := by
    rw [coeff_X]; simp [show 1 ≠ m - 1 by omega]
  -- `((dickson m).comp (X + 1))` has derivative `0`, so every odd-index coeff is `0`!
  have hDm : ((dickson m).comp (X + 1)).coeff (m - 1) = 0 := by
    have hd0 : ((dickson m).comp (X + 1)).derivative = 0 := by
      rw [derivative_comp, dickson_derivative_even heven, zero_comp, mul_zero]
    have hc := congrArg (fun f : (ZMod 2)[X] => f.coeff (m - 2)) hd0
    rw [coeff_derivative, coeff_zero] at hc
    have hidx : m - 2 + 1 = m - 1 := by omega
    have hodd : ((m - 1 : ℕ) : ZMod 2) = 1 := by
      rcases heven with ⟨k, rfl⟩
      have hk : k + k - 1 = 2 * (k - 1) + 1 := by omega
      rw [hk, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod 2) 2, zero_mul, zero_add,
        Nat.cast_one]
    have hcast : ((m - 2 : ℕ) : ZMod 2) + 1 = ((m - 1 : ℕ) : ZMod 2) := by
      rw [← Nat.cast_one, ← Nat.cast_add, hidx]
    rw [hcast, hidx, hodd, mul_one] at hc
    exact hc
  -- `((dickson (m - 1)).comp (X + 1))` is monic of degree `m - 1`, so its coeff at `m - 1` is `1`.
  have hDm1 : ((dickson (m - 1)).comp (X + 1)).coeff (m - 1) = 1 := by
    have hdeg : ((dickson (m - 1)).comp (X + 1)).natDegree = m - 1 := by
      rw [natDegree_comp_X_add_one, dickson_natDegree (by omega)]
    have hne : (dickson (m - 1)).comp (X + 1) ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hdeg; omega
    have hlc : ((dickson (m - 1)).comp (X + 1)).leadingCoeff = 1 :=
      (zmod2_monic_of_ne_zero hne).leadingCoeff
    rwa [leadingCoeff, hdeg] at hlc
  have hDm2 : ((dickson (m - 2)).comp (X + 1)).coeff (m - 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_comp_X_add_one, dickson_natDegree (by omega)]; omega)
  have hDm3 : ((dickson (m - 3)).comp (X + 1)).coeff (m - 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt (by rw [natDegree_comp_X_add_one, dickson_natDegree (by omega)]; omega)
  rw [hX, hDm, hDm1, hDm2, hDm3]
  simp

/-! ### Exact Cubic Factorization Identity `P_m(T^3 + T + 1) = F_m(T) * Q_m(T)` & Cubic Fiber Lift -/

/-- Helper: in `Ω = AlgebraicClosure (ZMod 2)`, every element `t` can be written `t = z + z⁻¹`
with `z ≠ 0`. -/
lemma algClosure_exists_add_inv (t : AlgebraicClosure (ZMod 2)) :
    ∃ z : AlgebraicClosure (ZMod 2), z ≠ 0 ∧ z + z⁻¹ = t := by
  have : CharP (AlgebraicClosure (ZMod 2)) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective 2
  set g : (AlgebraicClosure (ZMod 2))[X] := X ^ 2 + C t * X + 1
  have hg_deg : g.degree ≠ 0 := by
    have h1 : (C t * X : (AlgebraicClosure (ZMod 2))[X]).natDegree <
        (X ^ 2 : (AlgebraicClosure (ZMod 2))[X]).natDegree := by
      rw [natDegree_X_pow]
      refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
      rw [natDegree_X]; norm_num
    have h2 : (1 : (AlgebraicClosure (ZMod 2))[X]).natDegree <
        (X ^ 2 + C t * X : (AlgebraicClosure (ZMod 2))[X]).natDegree := by
      rw [natDegree_one, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]; norm_num
    have hnd : g.natDegree = 2 := by
      dsimp only [g]
      rw [natDegree_add_eq_left_of_natDegree_lt h2, natDegree_add_eq_left_of_natDegree_lt h1,
        natDegree_X_pow]
    intro h0
    have := natDegree_eq_of_degree_eq_some (by rw [h0]; rfl : g.degree = (0 : ℕ))
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g hg_deg
  rw [IsRoot.def] at hz
  dsimp only [g] at hz
  simp only [eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_one] at hz
  have hz_ne0 : z ≠ 0 := by
    intro h0; rw [h0] at hz; simp at hz
  refine ⟨z, hz_ne0, ?_⟩
  have hmul : (z + z⁻¹ + t) * z = 0 := by
    calc
      (z + z⁻¹ + t) * z = z ^ 2 + t * z + z⁻¹ * z := by ring
      _ = z ^ 2 + t * z + 1 := by rw [inv_mul_cancel₀ hz_ne0]
      _ = 0 := hz
  have hsum0 : z + z⁻¹ + t = 0 := (mul_eq_zero.mp hmul).resolve_right hz_ne0
  exact CharTwo.add_eq_zero.mp hsum0

/-- Helper: in `Ω = AlgebraicClosure (ZMod 2)`, for every `s`, there exists `z ≠ 0` with
`z^3 + z⁻¹^3 = s`. -/
lemma algClosure_exists_cube_add_inv (s : AlgebraicClosure (ZMod 2)) :
    ∃ z : AlgebraicClosure (ZMod 2), z ≠ 0 ∧ z ^ 3 + z⁻¹ ^ 3 = s := by
  obtain ⟨u, hu, hus⟩ := algClosure_exists_add_inv s
  set g : (AlgebraicClosure (ZMod 2))[X] := X ^ 3 - C u
  have hg_deg : g.degree ≠ 0 := by
    have hnd : g.natDegree = 3 := by dsimp only [g]; exact natDegree_X_pow_sub_C
    intro h0
    have := natDegree_eq_of_degree_eq_some (by rw [h0]; rfl : g.degree = (0 : ℕ))
    omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g hg_deg
  rw [IsRoot.def] at hz
  dsimp only [g] at hz
  simp only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hz
  have hz_ne0 : z ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hz; exact hu hz.symm
  refine ⟨z, hz_ne0, ?_⟩
  rw [inv_pow, hz, hus]

/-- Helper: in `Ω = AlgebraicClosure (ZMod 2)`, there exists `ω` with `ω^2 + ω + 1 = 0`. -/
lemma algClosure_exists_omega :
    ∃ ω : AlgebraicClosure (ZMod 2), ω ^ 2 + ω + 1 = 0 := by
  set g : (AlgebraicClosure (ZMod 2))[X] := X ^ 2 + X + 1
  have hg_deg : g.degree ≠ 0 := by
    have h1 : (X : (AlgebraicClosure (ZMod 2))[X]).natDegree <
        (X ^ 2 : (AlgebraicClosure (ZMod 2))[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]; norm_num
    have h2 : (1 : (AlgebraicClosure (ZMod 2))[X]).natDegree <
        (X ^ 2 + X : (AlgebraicClosure (ZMod 2))[X]).natDegree := by
      rw [natDegree_one, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]; norm_num
    have hnd : g.natDegree = 2 := by
      dsimp only [g]
      rw [natDegree_add_eq_left_of_natDegree_lt h2, natDegree_add_eq_left_of_natDegree_lt h1,
        natDegree_X_pow]
    intro h0
    have := natDegree_eq_of_degree_eq_some (by rw [h0]; rfl : g.degree = (0 : ℕ))
    omega
  obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root g hg_deg
  rw [IsRoot.def] at hω
  dsimp only [g] at hω
  simp only [eval_add, eval_pow, eval_X, eval_one] at hω
  exact ⟨ω, hω⟩

/-- Core algebraic identity in any char-2 field `K`: for `u ≠ 0` and `m ≥ 4`,
setting `a = u^m + u^(m-3)` and `c = u⁻¹^m + u⁻¹^(m-3)`:
1. `a * c = u^3 + u⁻¹^3`,
2. `a^3 + c^3 = aeval (u^3 + u⁻¹^3) (D_m + D_{m-1} + D_{m-2} + D_{m-3})`. -/
lemma dickson_ac_identities {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {u : K} (hu : u ≠ 0) {m : ℕ} (hm : 4 ≤ m) :
    let a : K := u ^ m + u ^ (m - 3)
    let c : K := u⁻¹ ^ m + u⁻¹ ^ (m - 3)
    a * c = u ^ 3 + u⁻¹ ^ 3 ∧
    a ^ 3 + c ^ 3 =
      aeval (u ^ 3 + u⁻¹ ^ 3) (dickson m + dickson (m - 1) + dickson (m - 2) + dickson (m - 3)) := by
  have : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  intro a c
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  have hsplit : m = (m - 3) + 3 := by omega
  have h1 : u ^ m * u⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
  have h2 : u ^ (m - 3) * u⁻¹ ^ (m - 3) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
  have h3 : u ^ m * u⁻¹ ^ (m - 3) = u ^ 3 := by
    calc
      u ^ m * u⁻¹ ^ (m - 3) = u ^ ((m - 3) + 3) * u⁻¹ ^ (m - 3) := by rw [← hsplit]
      _ = (u ^ (m - 3) * u⁻¹ ^ (m - 3)) * u ^ 3 := by rw [pow_add]; ring
      _ = u ^ 3 := by rw [h2, one_mul]
  have h4 : u ^ (m - 3) * u⁻¹ ^ m = u⁻¹ ^ 3 := by
    calc
      u ^ (m - 3) * u⁻¹ ^ m = u ^ (m - 3) * u⁻¹ ^ ((m - 3) + 3) := by rw [← hsplit]
      _ = (u ^ (m - 3) * u⁻¹ ^ (m - 3)) * u⁻¹ ^ 3 := by rw [pow_add]; ring
      _ = u⁻¹ ^ 3 := by rw [h2, one_mul]
  have hac : a * c = u ^ 3 + u⁻¹ ^ 3 := by
    dsimp only [a, c]
    have hchar : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
    calc
      (u ^ m + u ^ (m - 3)) * (u⁻¹ ^ m + u⁻¹ ^ (m - 3))
          = (u ^ m * u⁻¹ ^ m + u ^ (m - 3) * u⁻¹ ^ (m - 3)) +
            (u ^ m * u⁻¹ ^ (m - 3) + u ^ (m - 3) * u⁻¹ ^ m) := by ring
      _ = (1 + 1) + (u ^ 3 + u⁻¹ ^ 3) := by rw [h1, h2, h3, h4]
      _ = u ^ 3 + u⁻¹ ^ 3 := by rw [hchar, zero_add]
  have hcube_char2 : ∀ x y : K, (x + y) ^ 3 = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by
    intro x y
    have h2' : ∀ z : K, z + z = 0 := CharTwo.add_self_eq_zero
    calc
      (x + y) ^ 3 = (x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3) +
          ((x ^ 2 * y + x ^ 2 * y) + (x * y ^ 2 + x * y ^ 2)) := by ring
      _ = x ^ 3 + x ^ 2 * y + x * y ^ 2 + y ^ 3 := by simp only [h2', add_zero]
  have hpow_exps : ∀ x : K,
      (x ^ m + x ^ (m - 3)) ^ 3 =
        (x ^ 3) ^ m + (x ^ 3) ^ (m - 1) + (x ^ 3) ^ (m - 2) + (x ^ 3) ^ (m - 3) := by
    intro x
    rw [hcube_char2]
    have e0 : (x ^ m) ^ 3 = (x ^ 3) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
    have e1 : (x ^ m) ^ 2 * x ^ (m - 3) = (x ^ 3) ^ (m - 1) := by
      rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; omega
    have e2 : x ^ m * (x ^ (m - 3)) ^ 2 = (x ^ 3) ^ (m - 2) := by
      rw [← pow_mul, ← pow_add, ← pow_mul]; congr 1; omega
    have e3 : (x ^ (m - 3)) ^ 3 = (x ^ 3) ^ (m - 3) := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e0, e1, e2, e3]
  have ha3c3 : a ^ 3 + c ^ 3 =
      aeval (u ^ 3 + u⁻¹ ^ 3) (dickson m + dickson (m - 1) + dickson (m - 2) + dickson (m - 3)) := by
    dsimp only [a, c]
    rw [hpow_exps u, hpow_exps u⁻¹]
    have hu3_inv : (u ^ 3)⁻¹ = u⁻¹ ^ 3 := by rw [inv_pow]
    rw [map_add, map_add, map_add,
      ← hu3_inv,
      aeval_dickson_add_inv hu3 m,
      aeval_dickson_add_inv hu3 (m - 1),
      aeval_dickson_add_inv hu3 (m - 2),
      aeval_dickson_add_inv hu3 (m - 3),
      hu3_inv]
    ring
  exact ⟨hac, ha3c3⟩

/-- **Exact Polynomial Norm Identity in `(ZMod 2)[X]`:**
For EVERY `m ≥ 4`, `(dicksonP m).comp (X^3 + X + 1) = dicksonF m * dicksonQ m`! -/
theorem dicksonP_comp_B_eq_F_mul_Q {m : ℕ} (hm : 4 ≤ m) :
    (dicksonP m).comp dicksonB = dicksonF m * dicksonQ m := by
  set Ω := AlgebraicClosure (ZMod 2)
  have : CharP Ω 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) Ω).injective 2
  -- Show both polynomials have the same evaluation at EVERY `t ∈ Ω` (an infinite field).
  have hpoint : ∀ t : Ω, aeval t ((dicksonP m).comp dicksonB) = aeval t (dicksonF m * dicksonQ m) := by
    intro t
    obtain ⟨z, hz, rfl⟩ := algClosure_exists_add_inv t
    set a : Ω := z ^ m + z ^ (m - 3)
    set c : Ω := z⁻¹ ^ m + z⁻¹ ^ (m - 3)
    obtain ⟨hac, ha3c3⟩ := dickson_ac_identities hz hm
    have hB : aeval (z + z⁻¹) dicksonB = z ^ 3 + z⁻¹ ^ 3 + 1 := by
      have h3 := aeval_dickson_add_inv hz 3
      rw [dickson_three] at h3
      unfold dicksonB
      rw [map_add, map_add, map_pow, aeval_X, map_one]
      rw [map_add, map_pow, aeval_X] at h3
      rw [h3]
    have hF : aeval (z + z⁻¹) (dicksonF m) = 1 + a + c := by
      unfold dicksonF
      rw [map_add, map_add, map_one, aeval_dickson_add_inv hz m, aeval_dickson_add_inv hz (m - 3)]
      dsimp only [a, c]; ring
    have hP : aeval (z + z⁻¹) ((dicksonP m).comp dicksonB) = (z ^ 3 + z⁻¹ ^ 3 + 1) + a ^ 3 + c ^ 3 := by
      rw [aeval_comp, hB]
      unfold dicksonP
      rw [map_add, aeval_X, aeval_comp]
      have harg : aeval (z ^ 3 + z⁻¹ ^ 3 + 1) (X + 1 : (ZMod 2)[X]) = z ^ 3 + z⁻¹ ^ 3 := by
        rw [map_add, aeval_X, map_one, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [harg, ← ha3c3]; ring
    have hFQ : aeval (z + z⁻¹) (dicksonF m * dicksonQ m) = (z ^ 3 + z⁻¹ ^ 3 + 1) + a ^ 3 + c ^ 3 := by
      unfold dicksonQ
      rw [map_mul, map_add, map_add, map_pow, hF, hB, ← hac]
      have h2 : ∀ x : Ω, x + x = 0 := CharTwo.add_self_eq_zero
      have hsq : (1 + a + c) ^ 2 = 1 + a ^ 2 + c ^ 2 := by
        rw [CharTwo.add_sq, CharTwo.add_sq, one_pow]
      rw [hsq]
      calc
        (1 + a + c) * (1 + a ^ 2 + c ^ 2 + (1 + a + c) + (a * c + 1))
            = (a * c + 1 + a ^ 3 + c ^ 3) +
              ((1 + 1) + (a + a) + (a + a) + (c + c) + (c + c) +
               (a ^ 2 + a ^ 2) + (c ^ 2 + c ^ 2) + (a * c + a * c) +
               (a ^ 2 * c + a ^ 2 * c) + (a * c ^ 2 + a * c ^ 2)) := by ring
        _ = a * c + 1 + a ^ 3 + c ^ 3 := by simp only [h2, add_zero]
    rw [hP, hFQ]
  -- Two polynomials over `ZMod 2` agreeing everywhere on the infinite field `Ω` are equal!
  have hmap_eq : ((dicksonP m).comp dicksonB).map (algebraMap (ZMod 2) Ω) =
      (dicksonF m * dicksonQ m).map (algebraMap (ZMod 2) Ω) := by
    apply Polynomial.funext
    intro t
    rw [eval_map, ← aeval_def, eval_map, ← aeval_def]
    exact hpoint t
  exact Polynomial.map_injective (algebraMap (ZMod 2) Ω) (algebraMap (ZMod 2) Ω).injective hmap_eq

/-- **Cubic Fiber Lifting Theorem in `Ω = AlgebraicClosure (ZMod 2)`:**
For every `m ≥ 4` with `¬ (3 ∣ m)` and every root `β ∈ Ω` of `dicksonP m`:
1. There exists `t ∈ Ω` with `aeval t dicksonB = β` and `aeval t (dicksonF m) = 0`.
2. For every `ξ ∈ Ω` with `ξ ^ 2 + ξ = β`, there exists `t ∈ Ω` with
   `aeval t dicksonB = β`, `aeval t (dicksonF m) = ξ`, and `aeval t (dicksonQ m) = 0`. -/
theorem dickson_cubic_fiber_lift {m : ℕ} (hm : 4 ≤ m) (h3 : ¬ 3 ∣ m)
    {β : AlgebraicClosure (ZMod 2)} (hβ : aeval β (dicksonP m) = 0) :
    (∃ t : AlgebraicClosure (ZMod 2), aeval t dicksonB = β ∧ aeval t (dicksonF m) = 0) ∧
    (∀ ξ : AlgebraicClosure (ZMod 2), ξ ^ 2 + ξ = β →
      ∃ t : AlgebraicClosure (ZMod 2), aeval t dicksonB = β ∧
        aeval t (dicksonF m) = ξ ∧ aeval t (dicksonQ m) = 0) := by
  let Ω := AlgebraicClosure (ZMod 2)
  have : CharP Ω 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) Ω).injective 2
  have h2 : ∀ x : Ω, x + x = 0 := CharTwo.add_self_eq_zero
  obtain ⟨z, hz, hz3⟩ := algClosure_exists_cube_add_inv (β + 1)
  obtain ⟨ω, hω⟩ := algClosure_exists_omega
  have hω_ne0 : ω ≠ 0 := by intro h0; rw [h0] at hω; simp at hω
  have hω3 : ω ^ 3 = 1 := by
    have hmul : (ω + 1) * (ω ^ 2 + ω + 1) = 0 := by rw [hω, mul_zero]
    have hexp : (ω + 1) * (ω ^ 2 + ω + 1) = ω ^ 3 + 1 := by
      calc
        (ω + 1) * (ω ^ 2 + ω + 1) = (ω ^ 3 + 1) + ((ω ^ 2 + ω ^ 2) + (ω + ω)) := by ring
        _ = ω ^ 3 + 1 := by simp only [h2, add_zero]
    rw [hexp] at hmul
    exact CharTwo.add_eq_zero.mp hmul
  have hω_inv : ω⁻¹ = ω ^ 2 := by
    apply mul_left_cancel₀ hω_ne0
    rw [mul_inv_cancel₀ hω_ne0, ← pow_succ', hω3]
  have hω2_ne0 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω_ne0
  have hω2_inv : (ω ^ 2)⁻¹ = ω := by
    apply mul_left_cancel₀ hω2_ne0
    rw [mul_inv_cancel₀ hω2_ne0, ← pow_succ, hω3]
  -- Define the three cubic fiber points `t₀, t₁, t₂` with `b(t_i) = β`.
  set t₀ : Ω := z + z⁻¹
  set t₁ : Ω := ω * z + (ω * z)⁻¹
  set t₂ : Ω := ω ^ 2 * z + (ω ^ 2 * z)⁻¹
  have ht_B : ∀ u : Ω, u ≠ 0 → u ^ 3 = z ^ 3 → aeval (u + u⁻¹) dicksonB = β := by
    intro u hu hu3
    have hd3 := aeval_dickson_add_inv hu 3
    rw [dickson_three, map_add, map_pow, aeval_X] at hd3
    unfold dicksonB
    rw [map_add, map_add, map_pow, aeval_X, map_one, hd3, inv_pow, hu3, ← inv_pow, hz3,
      add_assoc, h2 1, add_zero]
  have ht₀B : aeval t₀ dicksonB = β := ht_B z hz rfl
  have ht₁B : aeval t₁ dicksonB = β :=
    ht_B (ω * z) (mul_ne_zero hω_ne0 hz) (by rw [mul_pow, hω3, one_mul])
  have ht₂B : aeval t₂ dicksonB = β :=
    ht_B (ω ^ 2 * z) (mul_ne_zero hω2_ne0 hz) (by rw [mul_pow, ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hω3, one_pow, one_mul])
  -- Compute `a = z^m + z^(m-3)`, `c = z⁻¹^m + z⁻¹^(m-3)` and relate `aeval t_i (dicksonF m)`.
  set a : Ω := z ^ m + z ^ (m - 3)
  set c : Ω := z⁻¹ ^ m + z⁻¹ ^ (m - 3)
  obtain ⟨hac, ha3c3⟩ := dickson_ac_identities hz hm
  have ha3c3_eq : a ^ 3 + c ^ 3 = β := by
    unfold dicksonP at hβ
    rw [map_add, aeval_X, aeval_comp] at hβ
    have harg : aeval β (X + 1 : (ZMod 2)[X]) = β + 1 := by rw [map_add, aeval_X, map_one]
    rw [harg] at hβ
    rw [ha3c3, hz3]
    exact (CharTwo.add_eq_zero.mp hβ).symm
  -- Note `ω ^ (m - 3) = ω ^ m` since `ω ^ 3 = 1`!
  have hω_pow_sub : ∀ r : Ω, r ^ 3 = 1 → r ^ (m - 3) = r ^ m := by
    intro r hr3
    have hsp : m = (m - 3) + 3 := by omega
    conv_rhs => rw [hsp, pow_add, hr3, mul_one]
  have hω2_3 : (ω ^ 2) ^ 3 = 1 := by
    rw [← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, hω3, one_pow]
  have hFt₀ : aeval t₀ (dicksonF m) = 1 + a + c := by
    unfold dicksonF
    rw [map_add, map_add, map_one, aeval_dickson_add_inv hz m, aeval_dickson_add_inv hz (m - 3)]
    dsimp only [a, c]; ring
  have hFt₁ : aeval t₁ (dicksonF m) = 1 + ω ^ m * a + (ω ^ 2) ^ m * c := by
    unfold dicksonF
    rw [map_add, map_add, map_one,
      aeval_dickson_add_inv (mul_ne_zero hω_ne0 hz) m,
      aeval_dickson_add_inv (mul_ne_zero hω_ne0 hz) (m - 3)]
    rw [mul_inv, hω_inv, mul_pow, mul_pow, mul_pow, mul_pow,
      hω_pow_sub ω hω3, hω_pow_sub (ω ^ 2) hω2_3]
    dsimp only [a, c]; ring
  have hFt₂ : aeval t₂ (dicksonF m) = 1 + (ω ^ 2) ^ m * a + ω ^ m * c := by
    unfold dicksonF
    rw [map_add, map_add, map_one,
      aeval_dickson_add_inv (mul_ne_zero hω2_ne0 hz) m,
      aeval_dickson_add_inv (mul_ne_zero hω2_ne0 hz) (m - 3)]
    rw [mul_inv, hω2_inv, mul_pow, mul_pow, mul_pow, mul_pow,
      hω_pow_sub ω hω3, hω_pow_sub (ω ^ 2) hω2_3]
    dsimp only [a, c]; ring
  -- Since `¬ 3 ∣ m`, either `(ω^m, (ω^2)^m) = (ω, ω^2)` or `(ω^2, ω)`.
  have hωm_cases : (ω ^ m = ω ∧ (ω ^ 2) ^ m = ω ^ 2) ∨ (ω ^ m = ω ^ 2 ∧ (ω ^ 2) ^ m = ω) := by
    have hdiv : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
    have hmod_ne0 : m % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    have hmod_lt : m % 3 < 3 := Nat.mod_lt m (by norm_num)
    have hpow_mod : ∀ r : Ω, r ^ 3 = 1 → r ^ m = r ^ (m % 3) := by
      intro r hr3
      conv_lhs => rw [hdiv, pow_add, pow_mul, hr3, one_pow, one_mul]
    rw [hpow_mod ω hω3, hpow_mod (ω ^ 2) hω2_3]
    have h12 : m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases h12 with h1 | h2'
    · left; rw [h1, pow_one, pow_one]; exact ⟨rfl, rfl⟩
    · right
      rw [h2']
      refine ⟨rfl, ?_⟩
      calc
        (ω ^ 2) ^ 2 = ω ^ 3 * ω := by ring
        _ = ω := by rw [hω3, one_mul]
  -- Core 3-factor polynomial identity in char 2 using `ω^2 + ω + 1 = 0`:
  have hprod3 : ∀ Z : Ω,
      (Z + a + c) * (Z + ω * a + ω ^ 2 * c) * (Z + ω ^ 2 * a + ω * c) =
        Z ^ 3 + (a * c) * Z + (a ^ 3 + c ^ 3) := by
    intro Z
    have hω_sum : ω ^ 2 + ω = 1 := by
      have := congrArg (· + (1 : Ω)) hω
      simpa [add_assoc, h2] using this
    set u : Ω := ω * a + ω ^ 2 * c
    set v : Ω := ω ^ 2 * a + ω * c
    have huv_sum : u + v = a + c := by
      dsimp only [u, v]
      calc
        ω * a + ω ^ 2 * c + (ω ^ 2 * a + ω * c) = (ω ^ 2 + ω) * (a + c) := by ring
        _ = a + c := by rw [hω_sum, one_mul]
    have huv_mul : u * v = a ^ 2 + a * c + c ^ 2 := by
      dsimp only [u, v]
      have hsq_sum : ω ^ 4 + ω ^ 2 = 1 := by
        calc
          ω ^ 4 + ω ^ 2 = ω ^ 3 * ω + ω ^ 2 := by ring
          _ = ω ^ 2 + ω := by rw [hω3, one_mul]; ring
          _ = 1 := hω_sum
      calc
        (ω * a + ω ^ 2 * c) * (ω ^ 2 * a + ω * c)
            = ω ^ 3 * a ^ 2 + (ω ^ 4 + ω ^ 2) * (a * c) + ω ^ 3 * c ^ 2 := by ring
        _ = a ^ 2 + a * c + c ^ 2 := by rw [hω3, hsq_sum, one_mul, one_mul, one_mul]
    have hquad : (Z + u) * (Z + v) = Z ^ 2 + (a + c) * Z + (a ^ 2 + a * c + c ^ 2) := by
      rw [← huv_sum, ← huv_mul]; ring
    have hZu : Z + ω * a + ω ^ 2 * c = Z + u := by dsimp only [u]; ring
    have hZv : Z + ω ^ 2 * a + ω * c = Z + v := by dsimp only [v]; ring
    rw [hZu, hZv]
    calc
      (Z + a + c) * (Z + u) * (Z + v)
          = (Z + a + c) * ((Z + u) * (Z + v)) := by ring
      _ = (Z + a + c) * (Z ^ 2 + (a + c) * Z + (a ^ 2 + a * c + c ^ 2)) := by rw [hquad]
      _ = Z ^ 3 + a * c * Z + (a ^ 3 + c ^ 3) +
          ((Z ^ 2 * a + Z ^ 2 * a) + (Z ^ 2 * c + Z ^ 2 * c) +
           (Z * a ^ 2 + Z * a ^ 2) + (Z * c ^ 2 + Z * c ^ 2) +
           (Z * a * c + Z * a * c) + (a ^ 2 * c + a ^ 2 * c) +
           (a * c ^ 2 + a * c ^ 2)) := by ring
      _ = Z ^ 3 + a * c * Z + (a ^ 3 + c ^ 3) := by simp only [h2, add_zero]
  -- Deduce `(Z + 1 + F(t₀)) * (Z + 1 + F(t₁)) * (Z + 1 + F(t₂)) = Z^3 + (β + 1) Z + β`!
  have hfiber_prod : ∀ Z : Ω,
      (Z + 1 + aeval t₀ (dicksonF m)) *
      (Z + 1 + aeval t₁ (dicksonF m)) *
      (Z + 1 + aeval t₂ (dicksonF m)) = Z ^ 3 + (β + 1) * Z + β := by
    intro Z
    rw [hFt₀, hFt₁, hFt₂]
    have hclean : ∀ x y : Ω, Z + 1 + (1 + x + y) = Z + x + y := fun x y => by
      calc
        Z + 1 + (1 + x + y) = Z + (1 + 1) + x + y := by ring
        _ = Z + x + y := by rw [h2 1, add_zero]
    rw [hclean, hclean, hclean]
    rcases hωm_cases with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · rw [h1, h2', hprod3 Z, hac, hz3, ha3c3_eq]
    · rw [h1, h2']
      have hcomm :
          (Z + a + c) * (Z + ω ^ 2 * a + ω * c) * (Z + ω * a + ω ^ 2 * c) =
          (Z + a + c) * (Z + ω * a + ω ^ 2 * c) * (Z + ω ^ 2 * a + ω * c) := by ring
      rw [hcomm, hprod3 Z, hac, hz3, ha3c3_eq]
  constructor
  · -- Part 1: Take `Z = 1`!
    have hZ1 := hfiber_prod 1
    have hrhs0 : (1 : Ω) ^ 3 + (β + 1) * 1 + β = 0 := by
      calc
        (1 : Ω) ^ 3 + (β + 1) * 1 + β = (1 + 1) + (β + β) := by ring
        _ = 0 := by rw [h2 1, h2 β, add_zero]
    rw [hrhs0] at hZ1
    have h11 : ∀ x : Ω, 1 + 1 + x = x := fun x => by rw [h2 1, zero_add]
    rw [h11, h11, h11] at hZ1
    rcases mul_eq_zero.mp hZ1 with h01 | h20
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · exact ⟨t₀, ht₀B, h0⟩
      · exact ⟨t₁, ht₁B, h1⟩
    · exact ⟨t₂, ht₂B, h20⟩
  · -- Part 2: Take `Z = ξ + 1` where `ξ ^ 2 + ξ = β`!
    intro ξ hξ
    have hZξ := hfiber_prod (ξ + 1)
    have hrhs0 : (ξ + 1) ^ 3 + (β + 1) * (ξ + 1) + β = 0 := by
      rw [← hξ]
      calc
        (ξ + 1) ^ 3 + (ξ ^ 2 + ξ + 1) * (ξ + 1) + (ξ ^ 2 + ξ)
            = (ξ ^ 3 + ξ ^ 3) + (ξ ^ 2 + ξ ^ 2) + (ξ ^ 2 + ξ ^ 2) + (ξ ^ 2 + ξ ^ 2) +
              (ξ + ξ) + (ξ + ξ) + (ξ + ξ) + (1 + 1) := by ring
        _ = 0 := by simp only [h2]
    rw [hrhs0] at hZξ
    have hξ1 : ∀ x : Ω, ξ + 1 + 1 + x = ξ + x := fun x => by
      rw [add_assoc ξ 1 1, h2 1, add_zero]
    rw [hξ1, hξ1, hξ1] at hZξ
    have hmkQ : ∀ t : Ω, aeval t dicksonB = β → aeval t (dicksonF m) = ξ →
        aeval t (dicksonQ m) = 0 := fun t htB htF => by
      unfold dicksonQ
      rw [map_add, map_add, map_pow, htF, htB, hξ, h2 β]
    rcases mul_eq_zero.mp hZξ with h01 | h20
    · rcases mul_eq_zero.mp h01 with h0 | h1
      · have h0' : aeval t₀ (dicksonF m) = ξ := (CharTwo.add_eq_zero.mp h0).symm
        exact ⟨t₀, ht₀B, h0', hmkQ t₀ ht₀B h0'⟩
      · have h1' : aeval t₁ (dicksonF m) = ξ := (CharTwo.add_eq_zero.mp h1).symm
        exact ⟨t₁, ht₁B, h1', hmkQ t₁ ht₁B h1'⟩
    · have h2' : aeval t₂ (dicksonF m) = ξ := (CharTwo.add_eq_zero.mp h20).symm
      exact ⟨t₂, ht₂B, h2', hmkQ t₂ ht₂B h2'⟩

/-! ### Helper Lemmas: Power-of-Irreducible Criterion & Artin–Schreier Irreducibility Criterion -/

/-- If `H ∈ (ZMod 2)[X]` is irreducible, `P ≠ 0`, and every root of `P` in `AlgebraicClosure (ZMod 2)`
is also a root of `H`, then `P = H ^ k` for some `k : ℕ`. -/
lemma eq_pow_of_all_roots_in_algClosure {H P : (ZMod 2)[X]}
    (hH : Irreducible H) (hP : P ≠ 0)
    (hroots : ∀ r : AlgebraicClosure (ZMod 2), aeval r P = 0 → aeval r H = 0) :
    ∃ k : ℕ, P = H ^ k := by
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
    by_cases hPu : IsUnit P
    · exact ⟨0, by rw [zmod2_isUnit_iff.mp hPu, pow_zero]⟩
    · obtain ⟨p, hp_irred, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hPu hP
      -- Pick a root `r ∈ AlgebraicClosure (ZMod 2)` of `p`, deduce `p = H`!
      set Ω := AlgebraicClosure (ZMod 2)
      have hp_deg_ne0 : (p.map (algebraMap (ZMod 2) Ω)).degree ≠ 0 := by
        have hpos : 0 < p.natDegree := hp_irred.natDegree_pos
        intro h0
        have := natDegree_eq_of_degree_eq_some (by rw [h0]; rfl : (p.map (algebraMap (ZMod 2) Ω)).degree = (0 : ℕ))
        rw [Polynomial.natDegree_map] at this
        omega
      obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map (algebraMap (ZMod 2) Ω)) hp_deg_ne0
      rw [IsRoot.def, eval_map, ← aeval_def] at hr
      have hrP : aeval r P = 0 := by
        obtain ⟨q, hq⟩ := hp_dvd
        rw [hq, map_mul, hr, zero_mul]
      have hrH : aeval r H = 0 := hroots r hrP
      have hp_eq_H : p = H := by
        have hint : IsIntegral (ZMod 2) r := Algebra.IsIntegral.isIntegral (R := ZMod 2) r
        have hmin_irred := minpoly.irreducible hint
        have h1 : minpoly (ZMod 2) r = p :=
          Polynomial.eq_of_monic_of_associated (minpoly.monic hint)
            (zmod2_monic_of_ne_zero hp_irred.ne_zero)
            (hmin_irred.associated_of_dvd hp_irred (minpoly.dvd (ZMod 2) r hr))
        have h2 : minpoly (ZMod 2) r = H :=
          Polynomial.eq_of_monic_of_associated (minpoly.monic hint)
            (zmod2_monic_of_ne_zero hH.ne_zero)
            (hmin_irred.associated_of_dvd hH (minpoly.dvd (ZMod 2) r hrH))
        exact h1.symm.trans h2
      rw [hp_eq_H] at hp_dvd
      obtain ⟨Q, hQ⟩ := hp_dvd
      have hQ_ne : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hQ; exact hP hQ
      have hQ_deg : Q.natDegree < n := by
        have h1 := congrArg Polynomial.natDegree hQ
        rw [natDegree_mul hH.ne_zero hQ_ne, hn] at h1
        have := hH.natDegree_pos
        omega
      have hQ_roots : ∀ r' : Ω, aeval r' Q = 0 → aeval r' H = 0 := fun r' hr' =>
        hroots r' (by rw [hQ, map_mul, hr', mul_zero])
      obtain ⟨k, hk⟩ := ih Q.natDegree hQ_deg hQ_ne hQ_roots rfl
      exact ⟨k + 1, by rw [hQ, hk, pow_succ']⟩

/-- **Artin–Schreier Composition Irreducibility Criterion over `𝔽₂`:**
For any irreducible `P ∈ (ZMod 2)[X]` of degree `m ≥ 1` with subleading coefficient
`P.coeff (m - 1) = 1`, the degree-`2m` polynomial `P.comp (X ^ 2 + X)` is **irreducible**! -/
theorem artinSchreier_comp_irreducible {P : (ZMod 2)[X]}
    (hP : Irreducible P) (hsub : P.coeff (P.natDegree - 1) = 1) :
    Irreducible (P.comp (X ^ 2 + X)) := by
  set m := P.natDegree
  have hm_pos : 0 < m := hP.natDegree_pos
  have hP_mon : P.Monic := zmod2_monic_of_ne_zero hP.ne_zero
  set R : (ZMod 2)[X] := P.comp (X ^ 2 + X)
  have hq_deg : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 2
    · rw [natDegree_X, natDegree_X_pow]; norm_num
  have hR_deg : R.natDegree = 2 * m := by
    dsimp only [R]; rw [natDegree_comp, hq_deg, mul_comm]
  have hR_ne : R ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hR_deg; omega
  have hR_not_unit : ¬ IsUnit R := by
    intro hu; rw [zmod2_isUnit_iff.mp hu, natDegree_one] at hR_deg; omega
  -- Step 1: Work in `K = AdjoinRoot P` (size `2^m`) with canonical root `α = AdjoinRoot.root P`.
  let : Fact (Irreducible P) := ⟨hP⟩
  let : Fintype (AdjoinRoot P) := adjoinRootFintype hP.ne_zero
  have : CharP (AdjoinRoot P) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot P)).injective 2
  let K := AdjoinRoot P
  set α : K := AdjoinRoot.root P
  have hcardK : Fintype.card K = 2 ^ m := adjoinRoot_card hP.ne_zero
  -- Step 2: Show `∑ i ∈ range m, α ^ (2 ^ i) = 1` (trace of `α` equals `P.coeff (m - 1) = 1`).
  have hP_dvd_gal : P ∣ (X ^ (2 ^ m) - X : (ZMod 2)[X]) := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X]
    have hfrob : α ^ (2 ^ m) = α := by simpa [hcardK] using FiniteField.pow_card α
    rw [hfrob, sub_self]
  have hgal_ne : (X ^ (2 ^ m) - X : (ZMod 2)[X]) ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun f : (ZMod 2)[X] => f.coeff (2 ^ m)) h0
    have hgt : 1 < 2 ^ m := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1)
      (Nat.pow_le_pow_right (by norm_num) hm_pos)
    simp [coeff_X_pow, coeff_X, hgt.ne] at hcoeff
  have hP_splits : (P.map (algebraMap (ZMod 2) K)).Splits := by
    have hsf := FiniteField.isSplittingField_sub K (ZMod 2)
    have hgal_splits : ((X ^ (2 ^ m) - X : (ZMod 2)[X]).map (algebraMap (ZMod 2) K)).Splits := by
      simpa [hcardK] using hsf.splits
    exact hgal_splits.of_dvd (Polynomial.map_ne_zero hgal_ne)
      (Polynomial.map_dvd (algebraMap (ZMod 2) K) hP_dvd_gal)
  have hP_sep : P.Separable :=
    (galois_poly_separable 2 (2 ^ m) (dvd_pow_self 2 hm_pos.ne')).of_dvd hP_dvd_gal
  have hroots_nodup : (P.map (algebraMap (ZMod 2) K)).roots.Nodup :=
    Polynomial.nodup_roots hP_sep.map
  -- Every Frobenius conjugate `α ^ (2 ^ i)` (`i < m`) is a root of `P` in `K`.
  have hconj_root : ∀ i : ℕ, aeval (α ^ (2 ^ i)) P = 0 := by
    intro i
    induction i with
    | zero =>
      simp only [pow_zero, pow_one]
      exact AdjoinRoot.aeval_eq P ▸ AdjoinRoot.mk_self
    | succ i ih =>
      rw [pow_succ, pow_mul]
      have hfrob_aeval : ∀ (f : (ZMod 2)[X]) (y : K), aeval (y ^ 2) f = (aeval y f) ^ 2 := by
        intro f y
        induction f using Polynomial.induction_on' with
        | add f₁ f₂ hf₁ hf₂ =>
          rw [map_add, map_add, CharTwo.add_sq, hf₁, hf₂]
        | monomial n c =>
          rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, aeval_X, aeval_X,
            aeval_C, aeval_C, mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul, mul_comm 2 n, pow_mul]
      rw [hfrob_aeval P (α ^ 2 ^ i), ih, zero_pow (by norm_num)]
  -- The `m` Frobenius conjugates `α ^ (2 ^ i)` for `i ∈ range m` are pairwise distinct!
  have hconj_inj : Set.InjOn (fun i : ℕ => α ^ (2 ^ i)) (Finset.range m : Set ℕ) := by
    intro i hi j hj heq
    rw [Finset.mem_coe, Finset.mem_range] at hi hj
    dsimp only at heq
    by_contra hne
    -- WLOG `i < j`, then `k = j - i` satisfies `0 < k < m` and `α ^ (2 ^ k) = α`!
    have hfix : ∃ k : ℕ, 0 < k ∧ k < m ∧ α ^ (2 ^ k) = α := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨j - i, by omega, by omega, ?_⟩
        have hdiff : (α ^ (2 ^ (j - i)) + α) ^ (2 ^ i) = 0 := by
          rw [add_pow_two_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le, ← heq,
            CharTwo.add_self_eq_zero]
        exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff)
      · refine ⟨i - j, by omega, by omega, ?_⟩
        have hdiff : (α ^ (2 ^ (i - j)) + α) ^ (2 ^ j) = 0 := by
          rw [add_pow_two_pow, ← pow_mul, ← pow_add, Nat.sub_add_cancel hgt.le, heq,
            CharTwo.add_self_eq_zero]
        exact CharTwo.add_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff)
    obtain ⟨k, hk_pos, hk_lt, hαk⟩ := hfix
    -- Every element of `K = AdjoinRoot P` satisfies `y ^ (2 ^ k) = y`!
    have hall_fix : ∀ y : K, y ^ (2 ^ k) = y := by
      intro y
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
      rw [← AdjoinRoot.aeval_eq]
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ hf₁ hf₂ =>
        rw [map_add, add_pow_two_pow, hf₁, hf₂]
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X, mul_pow,
          ← map_pow, zmod2_pow_two_pow, ← pow_mul, mul_comm n, pow_mul, hαk]
    -- Thus `X ^ (2 ^ k) - X : K[X]` has `2 ^ m` roots in `K`, contradicting `deg = 2 ^ k < 2 ^ m`!
    have hpoly_ne : (X ^ (2 ^ k) - X : K[X]) ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : K[X] => f.coeff (2 ^ k)) h0
      have hgt : 1 < 2 ^ k := lt_of_lt_of_le (by norm_num : 1 < 2 ^ 1)
        (Nat.pow_le_pow_right (by norm_num) hk_pos)
      simp [coeff_X_pow, coeff_X, hgt.ne] at hc
    have hsub : (Finset.univ : Finset K) ⊆ (X ^ (2 ^ k) - X : K[X]).roots.toFinset := by
      intro y _
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne, IsRoot.def, eval_sub, eval_pow,
        eval_X, hall_fix y, sub_self]
    have hcard_le : Fintype.card K ≤ 2 ^ k := by
      calc
        Fintype.card K = (Finset.univ : Finset K).card := (Finset.card_univ).symm
        _ ≤ (X ^ (2 ^ k) - X : K[X]).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ (X ^ (2 ^ k) - X : K[X]).roots.card := Multiset.toFinset_card_le _
        _ ≤ (X ^ (2 ^ k) - X : K[X]).natDegree := Polynomial.card_roots' _
        _ ≤ 2 ^ k := by
          refine (Polynomial.natDegree_sub_le _ _).trans ?_
          rw [natDegree_X_pow, natDegree_X]
          exact max_le le_rfl (le_trans (by norm_num : 1 ≤ 2 ^ 1)
            (Nat.pow_le_pow_right (by norm_num) hk_pos))
    rw [hcardK] at hcard_le
    have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) hk_lt
    omega
  -- Hence the root multiset of `P.map` is EXACTLY `(range m).image (fun i => α ^ 2 ^ i)`!
  have hroots_finset_eq : (Finset.range m).image (fun i => α ^ (2 ^ i)) =
      (P.map (algebraMap (ZMod 2) K)).roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hP.ne_zero),
        IsRoot.def, eval_map, ← aeval_def]
      exact hconj_root i
    · rw [Finset.card_image_of_injOn hconj_inj, Finset.card_range,
        Multiset.toFinset_card_of_nodup hroots_nodup,
        Polynomial.splits_iff_card_roots.mp hP_splits, Polynomial.natDegree_map]
  have htrace_eq_one : ∑ i ∈ Finset.range m, α ^ (2 ^ i) = 1 := by
    have hvieta := hP_splits.nextCoeff_eq_neg_sum_roots_of_monic (hP_mon.map (algebraMap (ZMod 2) K))
    have hnext : (P.map (algebraMap (ZMod 2) K)).nextCoeff = 1 := by
      rw [Polynomial.nextCoeff, Polynomial.natDegree_map, ite_eq_right hm_pos.ne',
        Polynomial.coeff_map, hsub, map_one]
    rw [hnext, CharTwo.neg_eq] at hvieta
    have hsum_eq : (P.map (algebraMap (ZMod 2) K)).roots.sum = ∑ i ∈ Finset.range m, α ^ (2 ^ i) := by
      have h1 : (P.map (algebraMap (ZMod 2) K)).roots.sum =
          ∑ x ∈ (P.map (algebraMap (ZMod 2) K)).roots.toFinset, x := by
        rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hroots_nodup.dedup]
        exact (congrArg Multiset.sum (Multiset.map_id _)).symm
      rw [h1, ← hroots_finset_eq, Finset.sum_image (fun a ha b hb h => hconj_inj ha hb h)]
    rw [← hsum_eq, ← hvieta]
  -- Step 3: Consequently `∀ x : K, x ^ 2 + x ≠ α`!
  have hno_root : ∀ x : K, x ^ 2 + x ≠ α := by
    intro x hx
    have htr : ∑ i ∈ Finset.range m, (x ^ 2 + x) ^ (2 ^ i) = 0 := by
      have hterm : ∀ i : ℕ, (x ^ 2 + x) ^ (2 ^ i) = x ^ (2 ^ (i + 1)) + x ^ (2 ^ i) := fun i => by
        rw [add_pow_two_pow, ← pow_mul, ← pow_succ']
      simp_rw [hterm]
      have htelesc : ∀ n : ℕ,
          ∑ i ∈ Finset.range n, (x ^ (2 ^ (i + 1)) + x ^ (2 ^ i)) = x ^ (2 ^ n) + x := by
        intro n
        induction n with
        | zero => simp [CharTwo.add_self_eq_zero]
        | succ n ihn =>
          rw [Finset.sum_range_succ, ihn]
          calc
            (x ^ (2 ^ n) + x) + (x ^ (2 ^ (n + 1)) + x ^ (2 ^ n))
                = (x ^ (2 ^ (n + 1)) + x) + (x ^ (2 ^ n) + x ^ (2 ^ n)) := by ring
            _ = x ^ (2 ^ (n + 1)) + x := by rw [CharTwo.add_self_eq_zero, add_zero]
      rw [htelesc m]
      have hfrob : x ^ (2 ^ m) = x := by simpa [hcardK] using FiniteField.pow_card x
      rw [hfrob, CharTwo.add_self_eq_zero]
    rw [hx, htrace_eq_one] at htr
    exact one_ne_zero htr
  -- Step 4: Every irreducible factor `p` of `R` has `p.natDegree = 2 * m = R.natDegree`!
  obtain ⟨p, hp_irred, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hR_not_unit hR_ne
  let : Fact (Irreducible p) := ⟨hp_irred⟩
  set L := AdjoinRoot p
  set x : L := AdjoinRoot.root p
  have hx_root : aeval (x ^ 2 + x) P = 0 := by
    have hR0 : aeval x R = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]; exact hp_dvd
    dsimp only [R] at hR0
    rw [aeval_comp, map_add, map_pow, aeval_X] at hR0
    exact hR0
  -- Embed `K = AdjoinRoot P` into `L = AdjoinRoot p` via `α ↦ x^2 + x`.
  let φ : K →+* L := AdjoinRoot.lift (algebraMap (ZMod 2) L) (x ^ 2 + x) hx_root
  let φa : K →ₐ[ZMod 2] L := { toRingHom := φ, commutes' := fun r => AdjoinRoot.lift_of _ }
  have hφ_root : φ α = x ^ 2 + x := AdjoinRoot.lift_root _
  -- Show `x ∉ Set.range φ` (else `y^2 + y = α` in `K`, contradicting `hno_root`!).
  have hx_not_mem : x ∉ Set.range φ := by
    rintro ⟨y, hy⟩
    apply hno_root y
    apply φ.injective
    rw [map_add, map_pow, hy, hφ_root]
  -- Make `L` an algebra over `K` via `φ`; then `[L : K] ≥ 2`, so `[L : 𝔽₂] ≥ 2 * m`!
  let : Algebra K L := φ.toAlgebra
  have hscalar : IsScalarTower (ZMod 2) K L := IsScalarTower.of_algebraMap_eq fun r => by
    change algebraMap (ZMod 2) L r = φ (algebraMap (ZMod 2) K r)
    exact (φa.commutes r).symm
  have hfin_K : Module.finrank (ZMod 2) K = m := by
    rw [(AdjoinRoot.powerBasis hP.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hfin_L : Module.finrank (ZMod 2) L = p.natDegree := by
    rw [(AdjoinRoot.powerBasis hp_irred.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hfd_K : FiniteDimensional (ZMod 2) K := (AdjoinRoot.powerBasis hP.ne_zero).finite
  have hfd_L : FiniteDimensional (ZMod 2) L := (AdjoinRoot.powerBasis hp_irred.ne_zero).finite
  have hfd_KL : FiniteDimensional K L := FiniteDimensional.right (ZMod 2) K L
  have hmul_rank : m * Module.finrank K L = p.natDegree := by
    rw [← hfin_K, ← hfin_L, Module.finrank_mul_finrank (ZMod 2) K L]
  have hrank_ge2 : 2 ≤ Module.finrank K L := by
    by_contra hlt
    have hpos : 0 < Module.finrank K L := Module.finrank_pos
    have h1 : Module.finrank K L = 1 := by omega
    -- If `[L : K] = 1`, then `φ : K → L` is surjective, contradicting `hx_not_mem`!
    have hsurj : Function.Surjective (Algebra.linearMap K L) := by
      have hinj : Function.Injective (Algebra.linearMap K L) := φ.injective
      have hcard_eq : Module.finrank K K = Module.finrank K L := by
        rw [Module.finrank_self, h1]
      exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard_eq).mp hinj
    obtain ⟨y, hy⟩ := hsurj x
    exact hx_not_mem ⟨y, hy⟩
  have hp_deg_ge : 2 * m ≤ p.natDegree := by
    rw [← hmul_rank]; nlinarith
  have hp_deg_le : p.natDegree ≤ 2 * m := by
    rw [← hR_deg]; exact Polynomial.natDegree_le_of_dvd hp_dvd hR_ne
  have hp_deg_eq : p.natDegree = R.natDegree := by omega
  obtain ⟨u, hu⟩ := hp_dvd
  have hu_ne : u ≠ 0 := by intro h0; rw [h0, mul_zero] at hu; exact hR_ne hu
  have hu_deg0 : u.natDegree = 0 := by
    have h1 := congrArg Polynomial.natDegree hu
    rw [natDegree_mul hp_irred.ne_zero hu_ne, hp_deg_eq] at h1
    omega
  have hu_eq1 : u = 1 := by
    have hc : u.coeff 0 = 1 := zmod2_eq_one_of_ne_zero fun h0 => by
      apply hu_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg0, h0, C_0]
    rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg0, hc, C_1]
  rw [hu, hu_eq1, mul_one]
  exact hp_irred

/-- Helper: if `F ∈ (ZMod 2)[X]` is irreducible, `t := AdjoinRoot.root F`,
`u : AdjoinRoot F`, and `t` is a root of a monic cubic over `𝔽₂(u)`, then
`(minpoly (ZMod 2) u).natDegree ∣ F.natDegree` and `F.natDegree / (minpoly (ZMod 2) u).natDegree ≤ 3`. -/
lemma cubic_tower_degree_bound {F : (ZMod 2)[X]} [hF : Fact (Irreducible F)]
    (u : AdjoinRoot F) (c₀ : AdjoinRoot F)
    (hcubic : (AdjoinRoot.root F) ^ 3 + AdjoinRoot.root F + c₀ = 0)
    (hc₀_mem : c₀ ∈ IntermediateField.adjoin (ZMod 2) ({u} : Set (AdjoinRoot F))) :
    (minpoly (ZMod 2) u).natDegree ∣ F.natDegree ∧
    F.natDegree / (minpoly (ZMod 2) u).natDegree ≤ 3 := by
  have hF_irred : Irreducible F := hF.out
  have hfd_K : Module.Finite (ZMod 2) (AdjoinRoot F) := (AdjoinRoot.powerBasis hF_irred.ne_zero).finite
  have : Algebra.IsIntegral (ZMod 2) (AdjoinRoot F) :=
    Algebra.IsIntegral.of_finite (ZMod 2) (AdjoinRoot F)
  let E : IntermediateField (ZMod 2) (AdjoinRoot F) :=
    IntermediateField.adjoin (ZMod 2) ({u} : Set (AdjoinRoot F))
  have hint_u : IsIntegral (ZMod 2) u := Algebra.IsIntegral.isIntegral (R := ZMod 2) u
  have hfin_K : Module.finrank (ZMod 2) (AdjoinRoot F) = F.natDegree := by
    rw [(AdjoinRoot.powerBasis hF_irred.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hfin_E : Module.finrank (ZMod 2) E = (minpoly (ZMod 2) u).natDegree :=
    IntermediateField.adjoin.finrank hint_u
  have hmul : (minpoly (ZMod 2) u).natDegree * Module.finrank E (AdjoinRoot F) = F.natDegree := by
    rw [← hfin_E, ← hfin_K, Module.finrank_mul_finrank (ZMod 2) E (AdjoinRoot F)]
  -- Bound `Module.finrank E (AdjoinRoot F) ≤ 3` using the cubic `Y^3 + Y + c₀ ∈ E[Y]`!
  let t : AdjoinRoot F := AdjoinRoot.root F
  have hK_eq_adjoin : IntermediateField.adjoin E ({t} : Set (AdjoinRoot F)) = ⊤ := by
    have hmem : ∀ f : (ZMod 2)[X], aeval t f ∈ IntermediateField.adjoin E ({t} : Set (AdjoinRoot F)) := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ hf₁ hf₂ => rw [map_add]; exact add_mem hf₁ hf₂
      | monomial n c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
        refine mul_mem ?_ (pow_mem (IntermediateField.subset_adjoin E {t} rfl) n)
        exact algebraMap_mem (IntermediateField.adjoin E ({t} : Set (AdjoinRoot F)))
          (algebraMap (ZMod 2) E c)
    rw [eq_top_iff]
    intro y _
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective y
    rw [← AdjoinRoot.aeval_eq]
    exact hmem f
  have hfd_EK : Module.Finite E (AdjoinRoot F) := Module.Finite.of_restrictScalars_finite (ZMod 2) E (AdjoinRoot F)
  have : Algebra.IsIntegral E (AdjoinRoot F) := Algebra.IsIntegral.of_finite E (AdjoinRoot F)
  have hfin_EK_eq : Module.finrank E (AdjoinRoot F) = (minpoly E t).natDegree := by
    have hint_t : IsIntegral E t := Algebra.IsIntegral.isIntegral (R := E) t
    have h1 := IntermediateField.adjoin.finrank hint_t
    rw [hK_eq_adjoin] at h1
    rw [← h1]
    exact (LinearEquiv.finrank_eq Submodule.topEquiv).symm
  -- The monic cubic `g = X^3 + X + C ⟨c₀, hc₀_mem⟩ ∈ E[X]` vanishes at `t`, so `(minpoly E t).natDegree ≤ 3`.
  let c₀E : E := ⟨c₀, hc₀_mem⟩
  let g : E[X] := X ^ 3 + X + C c₀E
  have hg_deg : g.natDegree = 3 := by
    dsimp only [g]
    have h1 : (X : E[X]).natDegree < (X ^ 3 : E[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]; norm_num
    have h2 : (C c₀E : E[X]).natDegree < (X ^ 3 + X : E[X]).natDegree := by
      rw [natDegree_C, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]; norm_num
    rw [natDegree_add_eq_left_of_natDegree_lt h2, natDegree_add_eq_left_of_natDegree_lt h1,
      natDegree_X_pow]
  have hg_ne : g ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hg_deg; omega
  have hg_eval : aeval t g = 0 := by
    dsimp only [g]
    rw [map_add, map_add, map_pow, aeval_X, aeval_C]
    exact hcubic
  have hmin_le3 : Module.finrank E (AdjoinRoot F) ≤ 3 := by
    rw [hfin_EK_eq, ← hg_deg]
    exact Polynomial.natDegree_le_of_dvd (minpoly.dvd E t hg_eval) hg_ne
  have hH_pos : 0 < (minpoly (ZMod 2) u).natDegree := (minpoly.irreducible hint_u).natDegree_pos
  refine ⟨⟨Module.finrank E (AdjoinRoot F), hmul.symm⟩, ?_⟩
  have hdiv : F.natDegree / (minpoly (ZMod 2) u).natDegree = Module.finrank E (AdjoinRoot F) := by
    rw [← hmul, Nat.mul_div_right _ hH_pos]
  omega

/-! ### Main Theorem B: Dickson Bidirectional Irreducibility Equivalence -/

/-- **Main Theorem B (Dickson Bidirectional Irreducibility Equivalence over `𝔽₂[T]`):**
For EVERY even `m ≥ 4` with `¬ (3 ∣ m)`:
`Irreducible (dicksonF m) ↔ Irreducible (dicksonQ m)`! -/
theorem dickson_irreducible_iff {m : ℕ} (hm : 4 ≤ m) (heven : Even m) (h3 : ¬ 3 ∣ m) :
    Irreducible (dicksonF m) ↔ Irreducible (dicksonQ m) := by
  obtain ⟨hF_deg, hF_mon⟩ := dicksonF_natDegree_and_monic hm
  obtain ⟨hQ_deg, hQ_mon⟩ := dicksonQ_natDegree_and_monic hm
  obtain ⟨hP_deg, hP_mon⟩ := dicksonP_natDegree_and_monic hm
  obtain ⟨hR_deg, hR_mon⟩ := dicksonR_natDegree_and_monic hm
  have hP_ne : dicksonP m ≠ 0 := hP_mon.ne_zero
  have hR_ne : dicksonR m ≠ 0 := hR_mon.ne_zero
  have hF_ne : dicksonF m ≠ 0 := hF_mon.ne_zero
  have hQ_ne : dicksonQ m ≠ 0 := hQ_mon.ne_zero
  have hnorm := dicksonP_comp_B_eq_F_mul_Q hm
  constructor
  · -- **Forward direction: `Irreducible (dicksonF m) → Irreducible (dicksonQ m)`**
    intro hF_irred
    -- Step 1: Prove `Irreducible (dicksonP m)`.
    have hP_irred : Irreducible (dicksonP m) := by
      let : Fact (Irreducible (dicksonF m)) := ⟨hF_irred⟩
      have : Module.Finite (ZMod 2) (AdjoinRoot (dicksonF m)) :=
        (AdjoinRoot.powerBasis hF_ne).finite
      have : Algebra.IsIntegral (ZMod 2) (AdjoinRoot (dicksonF m)) :=
        Algebra.IsIntegral.of_finite (ZMod 2) (AdjoinRoot (dicksonF m))
      let t : AdjoinRoot (dicksonF m) := AdjoinRoot.root (dicksonF m)
      let α : AdjoinRoot (dicksonF m) := aeval t dicksonB
      set H : (ZMod 2)[X] := minpoly (ZMod 2) α
      have hint_α : IsIntegral (ZMod 2) α := Algebra.IsIntegral.isIntegral (R := ZMod 2) α
      have hH_irred : Irreducible H := minpoly.irreducible hint_α
      have hH_mon : H.Monic := minpoly.monic hint_α
      -- `aeval α (dicksonP m) = 0`, so `H ∣ dicksonP m`.
      have hα_P : aeval α (dicksonP m) = 0 := by
        dsimp only [α]
        rw [← aeval_comp, hnorm, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
      have hH_dvd_P : H ∣ dicksonP m := minpoly.dvd (ZMod 2) α hα_P
      -- Cubic tower bound: `H.natDegree ∣ m` and `m / H.natDegree ≤ 3`.
      have hcubic : t ^ 3 + t + (1 + α) = 0 := by
        have : CharP (AdjoinRoot (dicksonF m)) 2 :=
          charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot (dicksonF m))).injective 2
        dsimp only [α, dicksonB]
        rw [map_add, map_add, map_pow, aeval_X, map_one]
        have h2 : ∀ z : AdjoinRoot (dicksonF m), z + z = 0 := CharTwo.add_self_eq_zero
        calc
          t ^ 3 + t + (1 + (t ^ 3 + t + 1)) = (t ^ 3 + t ^ 3) + (t + t) + (1 + 1) := by ring
          _ = 0 := by simp only [h2]
      have hc₀_mem : (1 + α) ∈ IntermediateField.adjoin (ZMod 2) ({α} : Set (AdjoinRoot (dicksonF m))) :=
        add_mem (one_mem _) (IntermediateField.subset_adjoin (ZMod 2) {α} rfl)
      obtain ⟨hdvd_m, hquot_le3⟩ := cubic_tower_degree_bound α (1 + α) hcubic hc₀_mem
      rw [hF_deg] at hdvd_m hquot_le3
      set j := m / H.natDegree
      have hH_pos : 0 < H.natDegree := hH_irred.natDegree_pos
      have hm_eq : H.natDegree * j = m := Nat.mul_div_cancel' hdvd_m
      have hj_pos : 0 < j := by
        by_contra h0
        have hj0 : j = 0 := Nat.eq_zero_of_not_pos h0
        rw [hj0, mul_zero] at hm_eq
        omega
      -- Eliminate `j = 3` (since `¬ 3 ∣ m`).
      have hj_ne3 : j ≠ 3 := by
        intro h3'; apply h3; exact ⟨H.natDegree, by rw [← hm_eq, h3', mul_comm]⟩
      -- Eliminate `j = 2` (by cubic fiber lift ⇒ all roots of `P_m` in `Ω` are roots of `H` ⇒ `P_m = H^2` ⇒ `P_m' = 0`!).
      have hj_ne2 : j ≠ 2 := by
        intro hj2
        have hF_dvd_HB : dicksonF m ∣ H.comp dicksonB := by
          rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
          change aeval t (H.comp dicksonB) = 0
          rw [aeval_comp]
          exact minpoly.aeval (ZMod 2) α
        have hall_roots : ∀ β : AlgebraicClosure (ZMod 2),
            aeval β (dicksonP m) = 0 → aeval β H = 0 := by
          intro β hβ
          obtain ⟨t', ht'B, ht'F⟩ := (dickson_cubic_fiber_lift hm h3 hβ).1
          rw [← ht'B, ← aeval_comp]
          obtain ⟨q, hq⟩ := hF_dvd_HB
          rw [hq, map_mul, ht'F, zero_mul]
        obtain ⟨k, hk⟩ := eq_pow_of_all_roots_in_algClosure hH_irred hP_ne hall_roots
        have hk_deg : k * H.natDegree = m := by
          have h1 := congrArg Polynomial.natDegree hk
          rw [hP_deg, hH_mon.natDegree_pow] at h1
          exact h1.symm
        have hk2 : k = 2 := by
          rw [hj2] at hm_eq
          nlinarith
        have hP'_zero : (dicksonP m).derivative = 0 := by
          rw [hk, hk2, derivative_pow]
          have h2 : ((2 : ℕ) : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
          rw [C_eq_natCast, h2, zero_mul, zero_mul]
        exact (dicksonP_derivative hm heven).2 hP'_zero
      have hj1 : j = 1 := by omega
      have hH_deg : H.natDegree = m := by rw [hj1, mul_one] at hm_eq; exact hm_eq
      obtain ⟨u, hu⟩ := hH_dvd_P
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, mul_zero] at hu; exact hP_ne hu
      have hu_deg0 : u.natDegree = 0 := by
        have h1 := congrArg Polynomial.natDegree hu
        rw [natDegree_mul hH_irred.ne_zero hu_ne, hH_deg, hP_deg] at h1; omega
      have hu1 : u = 1 := by
        have hc : u.coeff 0 = 1 := zmod2_eq_one_of_ne_zero fun h0 => by
          apply hu_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg0, h0, C_0]
        rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg0, hc, C_1]
      rw [hu, hu1, mul_one]; exact hH_irred
    -- Step 2: By the Artin–Schreier criterion, `dicksonR m = (dicksonP m).comp (X^2 + X)` is irreducible!
    have hR_irred : Irreducible (dicksonR m) := by
      unfold dicksonR
      exact artinSchreier_comp_irreducible hP_irred (by rw [hP_deg]; exact dicksonP_coeff_subleading hm heven)
    -- Step 3: Any irreducible factor `u` of `dicksonQ m` satisfies `2 * m ≤ u.natDegree`, so `u = dicksonQ m`!
    have hQ_not_unit : ¬ IsUnit (dicksonQ m) := by
      intro hu; rw [zmod2_isUnit_iff.mp hu, natDegree_one] at hQ_deg; omega
    obtain ⟨u, hu_irred, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hQ_not_unit hQ_ne
    let : Fact (Irreducible u) := ⟨hu_irred⟩
    have : Module.Finite (ZMod 2) (AdjoinRoot u) := (AdjoinRoot.powerBasis hu_irred.ne_zero).finite
    have : CharP (AdjoinRoot u) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot u)).injective 2
    let t : AdjoinRoot u := AdjoinRoot.root u
    let x : AdjoinRoot u := aeval t (dicksonF m)
    have hx_R : aeval x (dicksonR m) = 0 := by
      have hQ0 : aeval t (dicksonQ m) = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]; exact hu_dvd
      have hxxB : x ^ 2 + x = aeval t dicksonB := by
        unfold dicksonQ at hQ0
        rw [map_add, map_add, map_pow] at hQ0
        exact CharTwo.add_eq_zero.mp hQ0
      unfold dicksonR
      rw [aeval_comp, map_add, map_pow, aeval_X, hxxB, ← aeval_comp, hnorm, map_mul, hQ0, mul_zero]
    let : Fact (Irreducible (dicksonR m)) := ⟨hR_irred⟩
    let φa : AdjoinRoot (dicksonR m) →ₐ[ZMod 2] AdjoinRoot u :=
      { toRingHom := AdjoinRoot.lift (algebraMap (ZMod 2) (AdjoinRoot u)) x hx_R
        commutes' := fun r => AdjoinRoot.lift_of _ }
    have hdeg_ge : 2 * m ≤ u.natDegree := by
      have h1 := LinearMap.finrank_le_finrank_of_injective (f := φa.toLinearMap) φa.injective
      rw [(AdjoinRoot.powerBasis hR_ne).finrank, AdjoinRoot.powerBasis_dim, hR_deg,
        (AdjoinRoot.powerBasis hu_irred.ne_zero).finrank, AdjoinRoot.powerBasis_dim] at h1
      exact h1
    have hdeg_le : u.natDegree ≤ 2 * m := by
      rw [← hQ_deg]; exact Polynomial.natDegree_le_of_dvd hu_dvd hQ_ne
    obtain ⟨v, hv⟩ := hu_dvd
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, mul_zero] at hv; exact hQ_ne hv
    have hv_deg0 : v.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hv
      rw [natDegree_mul hu_irred.ne_zero hv_ne, hQ_deg] at h1; omega
    have hv1 : v = 1 := by
      have hc : v.coeff 0 = 1 := zmod2_eq_one_of_ne_zero fun h0 => by
        apply hv_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hv_deg0, h0, C_0]
      rw [Polynomial.eq_C_of_natDegree_eq_zero hv_deg0, hc, C_1]
    rw [hv, hv1, mul_one]; exact hu_irred
  · -- **Reverse direction: `Irreducible (dicksonQ m) → Irreducible (dicksonF m)`**
    intro hQ_irred
    -- Step 1: Prove `Irreducible (dicksonR m)`.
    have hR_irred : Irreducible (dicksonR m) := by
      let : Fact (Irreducible (dicksonQ m)) := ⟨hQ_irred⟩
      have : Module.Finite (ZMod 2) (AdjoinRoot (dicksonQ m)) :=
        (AdjoinRoot.powerBasis hQ_ne).finite
      have : Algebra.IsIntegral (ZMod 2) (AdjoinRoot (dicksonQ m)) :=
        Algebra.IsIntegral.of_finite (ZMod 2) (AdjoinRoot (dicksonQ m))
      have : CharP (AdjoinRoot (dicksonQ m)) 2 :=
        charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot (dicksonQ m))).injective 2
      let t : AdjoinRoot (dicksonQ m) := AdjoinRoot.root (dicksonQ m)
      let x : AdjoinRoot (dicksonQ m) := aeval t (dicksonF m)
      set H : (ZMod 2)[X] := minpoly (ZMod 2) x
      have hint_x : IsIntegral (ZMod 2) x := Algebra.IsIntegral.isIntegral (R := ZMod 2) x
      have hH_irred : Irreducible H := minpoly.irreducible hint_x
      have hH_mon : H.Monic := minpoly.monic hint_x
      have hQ0 : aeval t (dicksonQ m) = 0 := AdjoinRoot.aeval_eq (dicksonQ m) ▸ AdjoinRoot.mk_self
      have hxxB : x ^ 2 + x = aeval t dicksonB := by
        unfold dicksonQ at hQ0
        rw [map_add, map_add, map_pow] at hQ0
        exact CharTwo.add_eq_zero.mp hQ0
      have hx_R : aeval x (dicksonR m) = 0 := by
        unfold dicksonR
        rw [aeval_comp, map_add, map_pow, aeval_X, hxxB, ← aeval_comp, hnorm, map_mul, hQ0, mul_zero]
      have hH_dvd_R : H ∣ dicksonR m := minpoly.dvd (ZMod 2) x hx_R
      -- Cubic tower bound: `H.natDegree ∣ 2 * m` and `(2 * m) / H.natDegree ≤ 3`.
      have hcubic : t ^ 3 + t + (1 + (x ^ 2 + x)) = 0 := by
        have hB' : t ^ 3 + t + 1 = x ^ 2 + x := by
          rw [hxxB]; unfold dicksonB; rw [map_add, map_add, map_pow, aeval_X, map_one]
        have h2 : ∀ z : AdjoinRoot (dicksonQ m), z + z = 0 := CharTwo.add_self_eq_zero
        calc
          t ^ 3 + t + (1 + (x ^ 2 + x)) = (t ^ 3 + t + 1) + (x ^ 2 + x) := by ring
          _ = (x ^ 2 + x) + (x ^ 2 + x) := by rw [hB']
          _ = 0 := h2 _
      have hc₀_mem : (1 + (x ^ 2 + x)) ∈ IntermediateField.adjoin (ZMod 2) ({x} : Set (AdjoinRoot (dicksonQ m))) := by
        have hx_mem : x ∈ IntermediateField.adjoin (ZMod 2) ({x} : Set (AdjoinRoot (dicksonQ m))) :=
          IntermediateField.subset_adjoin (ZMod 2) {x} rfl
        exact add_mem (one_mem _) (add_mem (pow_mem hx_mem 2) hx_mem)
      obtain ⟨hdvd_2m, hquot_le3⟩ := cubic_tower_degree_bound x (1 + (x ^ 2 + x)) hcubic hc₀_mem
      rw [hQ_deg] at hdvd_2m hquot_le3
      set j := (2 * m) / H.natDegree
      have hH_pos : 0 < H.natDegree := hH_irred.natDegree_pos
      have h2m_eq : H.natDegree * j = 2 * m := Nat.mul_div_cancel' hdvd_2m
      have hj_pos : 0 < j := by
        by_contra h0
        have hj0 : j = 0 := Nat.eq_zero_of_not_pos h0
        rw [hj0, mul_zero] at h2m_eq
        omega
      -- Eliminate `j = 3` (since `¬ 3 ∣ m` ⇒ `¬ 3 ∣ 2 * m`).
      have hj_ne3 : j ≠ 3 := by
        intro h3'
        have h3_dvd_2m : 3 ∣ 2 * m := ⟨H.natDegree, by rw [← h2m_eq, h3', mul_comm]⟩
        exact h3 ((Nat.Prime.dvd_mul Nat.prime_three).mp h3_dvd_2m |>.resolve_left (by decide))
      -- Eliminate `j = 2` (by cubic fiber lift ⇒ all roots of `R_m` in `Ω` are roots of `H` ⇒ `R_m = H^2` ⇒ `R_m' = 0`!).
      have hj_ne2 : j ≠ 2 := by
        intro hj2
        have hQ_dvd_HF : dicksonQ m ∣ H.comp (dicksonF m) := by
          rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq]
          change aeval t (H.comp (dicksonF m)) = 0
          rw [aeval_comp]
          exact minpoly.aeval (ZMod 2) x
        have hall_roots : ∀ ξ : AlgebraicClosure (ZMod 2),
            aeval ξ (dicksonR m) = 0 → aeval ξ H = 0 := by
          intro ξ hξ
          have hβ : aeval (ξ ^ 2 + ξ) (dicksonP m) = 0 := by
            unfold dicksonR at hξ
            rw [aeval_comp, map_add, map_pow, aeval_X] at hξ
            exact hξ
          obtain ⟨t', _, ht'F, ht'Q⟩ := (dickson_cubic_fiber_lift hm h3 hβ).2 ξ rfl
          rw [← ht'F, ← aeval_comp]
          obtain ⟨q, hq⟩ := hQ_dvd_HF
          rw [hq, map_mul, ht'Q, zero_mul]
        obtain ⟨k, hk⟩ := eq_pow_of_all_roots_in_algClosure hH_irred hR_ne hall_roots
        have hk_deg : k * H.natDegree = 2 * m := by
          have h1 := congrArg Polynomial.natDegree hk
          rw [hR_deg, hH_mon.natDegree_pow] at h1
          exact h1.symm
        have hk2 : k = 2 := by rw [hj2] at h2m_eq; nlinarith
        have hR'_zero : (dicksonR m).derivative = 0 := by
          rw [hk, hk2, derivative_pow]
          have h2 : ((2 : ℕ) : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero _ 2
          rw [C_eq_natCast, h2, zero_mul, zero_mul]
        exact dicksonR_derivative_ne_zero hm heven hR'_zero
      have hj1 : j = 1 := by omega
      have hH_deg : H.natDegree = 2 * m := by rw [hj1, mul_one] at h2m_eq; exact h2m_eq
      obtain ⟨u, hu⟩ := hH_dvd_R
      have hu_ne : u ≠ 0 := by intro h0; rw [h0, mul_zero] at hu; exact hR_ne hu
      have hu_deg0 : u.natDegree = 0 := by
        have h1 := congrArg Polynomial.natDegree hu
        rw [natDegree_mul hH_irred.ne_zero hu_ne, hH_deg, hR_deg] at h1; omega
      have hu1 : u = 1 := by
        have hc : u.coeff 0 = 1 := zmod2_eq_one_of_ne_zero fun h0 => by
          apply hu_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg0, h0, C_0]
        rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg0, hc, C_1]
      rw [hu, hu1, mul_one]; exact hH_irred
    -- Step 2: `Irreducible (dicksonR m) → Irreducible (dicksonP m)`.
    have hP_irred : Irreducible (dicksonP m) := by
      have hP_not_unit : ¬ IsUnit (dicksonP m) := by
        intro hu; rw [zmod2_isUnit_iff.mp hu, natDegree_one] at hP_deg; omega
      refine ⟨hP_not_unit, fun a b hab => ?_⟩
      have hR_fac : dicksonR m = a.comp (X ^ 2 + X) * b.comp (X ^ 2 + X) := by
        unfold dicksonR; rw [hab, mul_comp]
      have hq_deg : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by
        rw [natDegree_add_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow 2
        · rw [natDegree_X, natDegree_X_pow]; norm_num
      rcases hR_irred.isUnit_or_isUnit hR_fac with ha | hb
      · left
        have ha1 := zmod2_isUnit_iff.mp ha
        have ha_ne : a ≠ 0 := by intro h0; rw [h0, zero_comp] at ha1; exact zero_ne_one ha1
        have ha_deg : a.natDegree = 0 := by
          have hd := congrArg Polynomial.natDegree ha1
          rw [natDegree_comp, hq_deg, natDegree_one] at hd; omega
        have ha_eq1 : a = 1 := by
          have hc : a.coeff 0 = 1 := zmod2_eq_one_of_ne_zero fun h0 => by
            apply ha_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg, h0, C_0]
          rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg, hc, C_1]
        rw [ha_eq1]; exact isUnit_one
      · right
        have hb1 := zmod2_isUnit_iff.mp hb
        have hb_ne : b ≠ 0 := by intro h0; rw [h0, zero_comp] at hb1; exact zero_ne_one hb1
        have hb_deg : b.natDegree = 0 := by
          have hd := congrArg Polynomial.natDegree hb1
          rw [natDegree_comp, hq_deg, natDegree_one] at hd; omega
        have hb_eq1 : b = 1 := by
          have hc : b.coeff 0 = 1 := zmod2_eq_one_of_ne_zero fun h0 => by
            apply hb_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg, h0, C_0]
          rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg, hc, C_1]
        rw [hb_eq1]; exact isUnit_one
    -- Step 3: `Irreducible (dicksonP m) → Irreducible (dicksonF m)`!
    have hF_not_unit : ¬ IsUnit (dicksonF m) := by
      intro hu; rw [zmod2_isUnit_iff.mp hu, natDegree_one] at hF_deg; omega
    obtain ⟨u, hu_irred, hu_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hF_not_unit hF_ne
    let : Fact (Irreducible u) := ⟨hu_irred⟩
    have : Module.Finite (ZMod 2) (AdjoinRoot u) := (AdjoinRoot.powerBasis hu_irred.ne_zero).finite
    let t : AdjoinRoot u := AdjoinRoot.root u
    have hα_P : aeval (aeval t dicksonB) (dicksonP m) = 0 := by
      rw [← aeval_comp, hnorm, map_mul]
      have hF0 : aeval t (dicksonF m) = 0 := by
        rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]; exact hu_dvd
      rw [hF0, zero_mul]
    let : Fact (Irreducible (dicksonP m)) := ⟨hP_irred⟩
    let φa : AdjoinRoot (dicksonP m) →ₐ[ZMod 2] AdjoinRoot u :=
      { toRingHom := AdjoinRoot.lift (algebraMap (ZMod 2) (AdjoinRoot u)) (aeval t dicksonB) hα_P
        commutes' := fun r => AdjoinRoot.lift_of _ }
    have hdeg_ge : m ≤ u.natDegree := by
      have h1 := LinearMap.finrank_le_finrank_of_injective (f := φa.toLinearMap) φa.injective
      rw [(AdjoinRoot.powerBasis hP_ne).finrank, AdjoinRoot.powerBasis_dim, hP_deg,
        (AdjoinRoot.powerBasis hu_irred.ne_zero).finrank, AdjoinRoot.powerBasis_dim] at h1
      exact h1
    have hdeg_le : u.natDegree ≤ m := by
      rw [← hF_deg]; exact Polynomial.natDegree_le_of_dvd hu_dvd hF_ne
    obtain ⟨v, hv⟩ := hu_dvd
    have hv_ne : v ≠ 0 := by intro h0; rw [h0, mul_zero] at hv; exact hF_ne hv
    have hv_deg0 : v.natDegree = 0 := by
      have h1 := congrArg Polynomial.natDegree hv
      rw [natDegree_mul hu_irred.ne_zero hv_ne, hF_deg] at h1; omega
    have hv1 : v = 1 := by
      have hc : v.coeff 0 = 1 := zmod2_eq_one_of_ne_zero fun h0 => by
        apply hv_ne; rw [Polynomial.eq_C_of_natDegree_eq_zero hv_deg0, h0, C_0]
      rw [Polynomial.eq_C_of_natDegree_eq_zero hv_deg0, hc, C_1]
    rw [hv, hv1, mul_one]; exact hu_irred

end BHFF.DicksonEquiv

#print axioms BHFF.HQF2ZeroWeil.ore_lin2_div_X_irreducible
#print axioms BHFF.HQF2ZeroWeil.hq_f2_exact_parametrization
#print axioms BHFF.HQF2ZeroWeil.hq_f2_simultaneous_irred_of_good_primitive
#print axioms BHFF.HQF2ZeroWeil.deriv_eval_one_add_reverse_deriv_eval_one
#print axioms BHFF.HQF2ZeroWeil.reciprocal_pairing_odd
#print axioms BHFF.HQF2ZeroWeil.card_primPolys_exact
#print axioms BHFF.HQF2ZeroWeil.card_goodPrimPolys_odd
#print axioms BHFF.HQF2ZeroWeil.hq_f2_zero_weil_exists_simultaneous_irred
#print axioms BHFF.HQF2ZeroWeil.hq_f2_zero_weil_card_simultaneous_irred
#print axioms BHFF.HQF2ZeroWeil.hq_f2_zero_weil_infinite_simultaneous_irred
#print axioms BHFF.DicksonEquiv.dicksonP_comp_B_eq_F_mul_Q
#print axioms BHFF.DicksonEquiv.dicksonP_derivative
#print axioms BHFF.DicksonEquiv.dicksonP_coeff_subleading
#print axioms BHFF.DicksonEquiv.dickson_cubic_fiber_lift
#print axioms BHFF.DicksonEquiv.artinSchreier_comp_irreducible
#print axioms BHFF.DicksonEquiv.dickson_irreducible_iff
