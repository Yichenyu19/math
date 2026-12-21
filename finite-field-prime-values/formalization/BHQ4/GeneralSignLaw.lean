import BHQ4.GeneralQuadratic
import BHQ4.IdempotentReciprocity
import CP20.Frobenius
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor

/-!
# Pure Characteristic-2 Berlekamp–Hasse Residue Theorem and General Quadratic Sign Law

This module gives a Lean pure characteristic-2 formalization of the
Berlekamp–Hasse residue identity and the exact Möbius sign law for general inseparable
quadratics `Y = A₀ * F ^ 2 + B₀` over a finite field `K` of characteristic two,
completely replacing the 2-adic / Witt-vector mod-8 lifting of `CP20-Q4` Appendix A:

1. **Universal characteristic-2 Berlekamp–Hasse residue identity (`berlekamp_hasse_residue`):**
   - List symmetric functions `e1`, `e2`, `e3`, `p3` and Newton's identity in char 2:
     `p3 l = (e1 l) ^ 3 + e1 l * e2 l + e3 l`.
   - `berlekamp_eq_choose_add_invCube`:
     `berlekamp l = (l.length.choose 2 : L) + (l.map fun x => x ^ 3 * p3 (invDiff x l)).sum`.
   - Identification of `e1, e2, e3` of `invDiff x l` with Hasse derivatives `1..4` via
     `Polynomial.taylor`, yielding for any separable `R : L[X]` and Bézout identity
     `U * R + V * R.derivative ^ 2 = 1`:
     `berlekamp l = (R.natDegree.choose 2 : L) + resInf (R.derivative ^ 2 * R) (hasseNum R)
        + resInf (R.derivative ^ 2) (hasseNum R * U)`.
2. **Exact separation of finite poles and infinity main term for `R(t) = P(t²) + t Q(t²)`
   (`berlekamp_PQ_exact`):**
   - Explicit formulas for `hasseDeriv 1..4` of `liftPQ P Q = P.comp (X ^ 2) + X * Q.comp (X ^ 2)`.
   - Congruence invariance of `finiteBoundaryTerm P Q` modulo `Q ^ 2`.
   - Exact finite 3-term expansion identity (no top-coefficient truncation):
     `berlekamp l = algebraMap K L (((P.natDegree.choose 2 + P.natDegree * Q.natDegree : ℕ) : K)
        + resInf (P * Q ^ 2) (X * P.derivative ^ 3) + finiteBoundaryTerm P Q)`.
3. **Multiplicative reduction `A₁ * Y = P² + X Q²` and exact sign law (`mobius_general_quad_exact`):**
   - Frobenius ring automorphism `Φ₂(liftPQ P V₁) = P ^ 2 + X * V₁ ^ 2 = A₁ * (A₀ * F ^ 2 + B₀)`.
   - Exact Möbius sign law without any top-coefficient truncation whenever `V₁ ^ 2 ∣ (F₁ - F₂)`.
4. **Appendix A standard form `phiAppendixA` and sharp boundary
   `(S = M * V₁ ^ 2, J = max(0, 2 deg U₁ - 2 deg V₁ - 1))` (`mobius_general_quad_appendixA`).**
-/

noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid

namespace BHQ4

/-! ### Layer 1: Universal Characteristic-2 Berlekamp–Hasse Residue Identity -/

section Layer1BerlekampHasse

section ListSymmetric

variable {L : Type} [Field L]

/-- Third power sum of a list: `p3 l = ∑ x ∈ l, x^3`. -/
def p3 (l : List L) : L :=
  (l.map fun x => x ^ 3).sum

/-- First elementary symmetric sum of a list: `e1 l = ∑ x ∈ l, x`. -/
def e1 (l : List L) : L :=
  l.sum

/-- Second elementary symmetric sum of a list. -/
def e2 : List L → L
  | [] => 0
  | a :: t => a * e1 t + e2 t

/-- Third elementary symmetric sum of a list. -/
def e3 : List L → L
  | [] => 0
  | a :: t => a * e2 t + e3 t

@[simp] theorem p3_nil : p3 ([] : List L) = 0 := rfl
@[simp] theorem p3_cons (a : L) (t : List L) : p3 (a :: t) = a ^ 3 + p3 t := rfl
@[simp] theorem e1_nil : e1 ([] : List L) = 0 := rfl
@[simp] theorem e1_cons (a : L) (t : List L) : e1 (a :: t) = a + e1 t := rfl
@[simp] theorem e2_nil : e2 ([] : List L) = 0 := rfl
@[simp] theorem e2_cons (a : L) (t : List L) : e2 (a :: t) = a * e1 t + e2 t := rfl
@[simp] theorem e3_nil : e3 ([] : List L) = 0 := rfl
@[simp] theorem e3_cons (a : L) (t : List L) : e3 (a :: t) = a * e2 t + e3 t := rfl

/-- Generating polynomial `∏_{a ∈ l} (1 + a X)` whose coefficients `1, 2, 3` are `e1, e2, e3`. -/
def elemGenPoly (l : List L) : L[X] :=
  (l.map fun a => 1 + C a * X).prod

@[simp] theorem elemGenPoly_nil : elemGenPoly ([] : List L) = 1 := rfl
@[simp] theorem elemGenPoly_cons (a : L) (t : List L) :
    elemGenPoly (a :: t) = (1 + C a * X) * elemGenPoly t := rfl

theorem elemGenPoly_coeff_zero (l : List L) : (elemGenPoly l).coeff 0 = 1 := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [elemGenPoly_cons, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul_zero,
      mul_zero, add_zero, ih]

theorem elemGenPoly_coeff_one (l : List L) : (elemGenPoly l).coeff 1 = e1 l := by
  induction l with
  | nil => simp [Polynomial.coeff_one]
  | cons a t ih =>
    rw [elemGenPoly_cons, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul,
      elemGenPoly_coeff_zero, mul_one, ih, e1_cons, add_comm]

theorem elemGenPoly_coeff_two (l : List L) : (elemGenPoly l).coeff 2 = e2 l := by
  induction l with
  | nil => simp [Polynomial.coeff_one]
  | cons a t ih =>
    rw [elemGenPoly_cons, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul,
      elemGenPoly_coeff_one, ih, e2_cons, add_comm]

theorem elemGenPoly_coeff_three (l : List L) : (elemGenPoly l).coeff 3 = e3 l := by
  induction l with
  | nil => simp [Polynomial.coeff_one]
  | cons a t ih =>
    rw [elemGenPoly_cons, add_mul, one_mul, mul_assoc, coeff_add, coeff_C_mul, coeff_X_mul,
      elemGenPoly_coeff_two, ih, e3_cons, add_comm]

/-- Characteristic-2 Newton identity for list symmetric functions:
`p3 l = (e1 l)^3 + e1 l * e2 l + e3 l`. -/
theorem p3_eq_e1_e2_e3 [CharP L 2] (l : List L) :
    p3 l = (e1 l) ^ 3 + e1 l * e2 l + e3 l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [p3_cons, e1_cons, e2_cons, e3_cons, ih]
    have h2 : ∀ x : L, x + x = 0 := CharTwo.add_self_eq_zero
    have hkey : (a + e1 t) ^ 3 + (a + e1 t) * (a * e1 t + e2 t) + (a * e2 t + e3 t) =
        a ^ 3 + ((e1 t) ^ 3 + e1 t * e2 t + e3 t) +
          (a ^ 2 * e1 t + a ^ 2 * e1 t) +
          (a ^ 2 * e1 t + a ^ 2 * e1 t) +
          (a * (e1 t) ^ 2 + a * (e1 t) ^ 2) +
          (a * (e1 t) ^ 2 + a * (e1 t) ^ 2) +
          (a * e2 t + a * e2 t) := by ring
    rw [hkey, h2 (a ^ 2 * e1 t), h2 (a * (e1 t) ^ 2), h2 (a * e2 t)]
    simp

/-- List of reciprocal differences `(x + y)⁻¹` for `y ∈ l` distinct from `x`. -/
def invDiff (x : L) (l : List L) : List L :=
  (l.erase x).map fun y => (x + y)⁻¹

theorem invDiff_cons_self {a : L} {t : List L} :
    invDiff a (a :: t) = t.map (fun y => (a + y)⁻¹) := by
  simp [invDiff]

theorem invDiff_cons_of_ne {a x : L} {t : List L} (hne : x ≠ a) :
    invDiff x (a :: t) = (x + a)⁻¹ :: invDiff x t := by
  have hba : (a == x) = false := beq_false_of_ne hne.symm
  simp [invDiff, hba]

/-- Elementary characteristic-2 identity `x * y / (x + y)^2 = 1 + (x^3 + y^3) / (x + y)^3`. -/
theorem char2_berlekamp_term_eq [CharP L 2] {x y : L} (hne : x ≠ y) :
    x * y / (x + y) ^ 2 = 1 + (x ^ 3 / (x + y) ^ 3 + y ^ 3 / (x + y) ^ 3) := by
  have hxy : x + y ≠ 0 := CP20.Roots.add_ne_zero_of_ne hne
  field_simp [hxy]
  have h2 : ∀ z : L, z + z = 0 := CharTwo.add_self_eq_zero
  have hexp : (x + y) ^ 3 + (x ^ 3 + y ^ 3) =
      x * y * (x + y) + (x ^ 3 + x ^ 3) + (y ^ 3 + y ^ 3) +
        (x ^ 2 * y + x ^ 2 * y) + (x * y ^ 2 + x * y ^ 2) := by ring
  rw [hexp, h2 (x ^ 3), h2 (y ^ 3), h2 (x ^ 2 * y), h2 (x * y ^ 2)]
  simp

/-- Sum of `1` over all unordered pairs `i < j` of a list equals `l.length.choose 2`. -/
theorem pairs_const_one (l : List L) :
    CP20.Roots.pairs (fun _ _ : L => (1 : L)) l = (l.length.choose 2 : L) := by
  induction l with
  | nil => simp [CP20.Roots.pairs]
  | cons a t ih =>
    simp only [CP20.Roots.pairs, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, ih,
      List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add]

/-- Decomposition of Berlekamp's invariant into `choose 2` plus the inverse-cube sum over roots:
`berlekamp l = (l.length.choose 2 : L) + (l.map fun x => x ^ 3 * p3 (invDiff x l)).sum`. -/
theorem berlekamp_eq_choose_add_invCube [CharP L 2] {l : List L} (hd : l.Nodup) :
    CP20.Roots.berlekamp l =
      (l.length.choose 2 : L) + (l.map fun x => x ^ 3 * p3 (invDiff x l)).sum := by
  have hstep : CP20.Roots.berlekamp l =
      CP20.Roots.pairs (fun x y => 1 + (x ^ 3 / (x + y) ^ 3 + y ^ 3 / (x + y) ^ 3)) l :=
    CP20.Roots.pairs_congr (fun x _ y _ hne => char2_berlekamp_term_eq hne) hd
  rw [hstep, CP20.Roots.pairs_add, pairs_const_one]
  congr 1
  clear hstep
  induction l with
  | nil => simp [CP20.Roots.pairs]
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hd
    rw [CP20.Roots.pairs, ih ht, List.map_cons, List.sum_cons, invDiff_cons_self]
    have hmap_a : (t.map fun y => a ^ 3 / (a + y) ^ 3 + y ^ 3 / (a + y) ^ 3).sum =
        a ^ 3 * p3 (t.map fun y => (a + y)⁻¹) +
          (t.map fun y => y ^ 3 * ((y + a)⁻¹) ^ 3).sum := by
      rw [List.sum_map_add]
      congr 1
      · simp only [p3, List.map_map]
        rw [← List.sum_map_mul_left]
        refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
        simp [div_eq_mul_inv, inv_pow]
      · refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
        rw [add_comm a y, div_eq_mul_inv, inv_pow]
    have hmap_t : (t.map fun x => x ^ 3 * p3 (invDiff x (a :: t))).sum =
        (t.map fun y => y ^ 3 * ((y + a)⁻¹) ^ 3).sum +
          (t.map fun x => x ^ 3 * p3 (invDiff x t)).sum := by
      rw [← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
      have hne : x ≠ a := fun h => ha (h ▸ hx)
      rw [invDiff_cons_of_ne hne, p3_cons, mul_add]
    rw [hmap_a, hmap_t]
    ring

end ListSymmetric

section HasseAndBerlekamp

variable {L : Type} [Field L]

/-- The characteristic-2 Berlekamp–Hasse numerator polynomial for any `R : L[X]`:
`hasseNum R = X^3 * ((R^[2])^3 + R' * R^[2] * R^[3] + (R')^2 * R^[4])`. -/
def hasseNum (R : L[X]) : L[X] :=
  X ^ 3 * ((hasseDeriv 2 R) ^ 3 + R.derivative * hasseDeriv 2 R * hasseDeriv 3 R +
    R.derivative ^ 2 * hasseDeriv 4 R)

@[simp] theorem hasseNum_map {M : Type} [Field M] (φ : L →+* M) (R : L[X]) :
    (hasseNum R).map φ = hasseNum (R.map φ) := by
  simp [hasseNum, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.hasseDeriv_map, Polynomial.derivative_map]

/-- At any root `x` of a split polynomial `R` with distinct root list `l`, the Taylor
expansion `taylor x R` factors as `C (R'.eval x) * (X * elemGenPoly (invDiff x l))`. -/
theorem taylor_eq_deriv_mul_elemGenPoly [CharP L 2] [IsAlgClosed L]
    {R : L[X]} (_hR : R ≠ 0) {l : List L} (hl : (↑l : Multiset L) = R.roots)
    (hd : l.Nodup) {x : L} (hx : x ∈ l) :
    Polynomial.taylor x R = C (R.derivative.eval x) * (X * elemGenPoly (invDiff x l)) := by
  have hcards : Multiset.card R.roots = R.natDegree := by
    have h := IsAlgClosed.card_aroots_eq_natDegree (A := L) (B := L) (p := R)
    simpa [Polynomial.aroots_def] using h
  have hRprod : R = C R.leadingCoeff * (l.map fun y => X - C y).prod := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcards
    rw [← hl, Multiset.map_coe, Multiset.prod_coe] at h
    exact h.symm
  have hperm : l.Perm (x :: l.erase x) := List.perm_cons_erase hx
  have hprod_perm : (l.map fun y => X - C y).prod =
      (X - C x) * ((l.erase x).map fun y => X - C y).prod := by
    have hp := (hperm.map (fun y => X - C y)).prod_eq
    simpa [List.map_cons, List.prod_cons] using hp
  have hx_not_mem : x ∉ l.erase x := by
    have hd' : (x :: l.erase x).Nodup := hperm.nodup_iff.mp hd
    exact (List.nodup_cons.mp hd').1
  -- Apply the algebra homomorphism `taylorAlgHom x` to the factorization of `R`.
  have htaylor_R : Polynomial.taylor x R =
      C R.leadingCoeff * (X * ((l.erase x).map fun y => Polynomial.taylor x (X - C y)).prod) := by
    have h1 : Polynomial.taylor x R = Polynomial.taylorAlgHom x R := rfl
    conv_lhs => rw [h1, hRprod, hprod_perm]
    rw [map_mul, map_mul, map_list_prod, List.map_map]
    change Polynomial.taylor x (C R.leadingCoeff) *
        (Polynomial.taylor x (X - C x) *
          ((l.erase x).map fun y => Polynomial.taylor x (X - C y)).prod) = _
    rw [Polynomial.taylor_C, map_sub, Polynomial.taylor_X, Polynomial.taylor_C,
      add_sub_cancel_right]
  -- Factor `taylor x (X - C y) = C (x + y) * (1 + C (x + y)⁻¹ * X)` for `y ∈ l.erase x`.
  have hfactor : ∀ y ∈ l.erase x,
      Polynomial.taylor x (X - C y) = C (x + y) * (1 + C (x + y)⁻¹ * X) := by
    intro y hy
    have hne : x ≠ y := fun h => hx_not_mem (h ▸ hy)
    have hxy : x + y ≠ 0 := CP20.Roots.add_ne_zero_of_ne hne
    rw [map_sub, Polynomial.taylor_X, Polynomial.taylor_C, CharTwo.sub_eq_add, add_assoc,
      ← map_add, add_comm X (C (x + y))]
    rw [mul_add, mul_one, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hxy, C_1, one_mul]
  have hlist_prod : ((l.erase x).map fun y => Polynomial.taylor x (X - C y)).prod =
      C ((l.erase x).map fun y => x + y).prod * elemGenPoly (invDiff x l) := by
    have hmap : ((l.erase x).map fun y => Polynomial.taylor x (X - C y)) =
        ((l.erase x).map fun y => C (x + y) * (1 + C (x + y)⁻¹ * X)) :=
      List.map_congr_left hfactor
    rw [hmap, elemGenPoly, invDiff, List.map_map]
    clear hmap hfactor htaylor_R hprod_perm hperm hRprod hcards
    induction (l.erase x) with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, List.prod_cons, Function.comp_apply, map_mul, ih]
      ring
  set d : L := R.leadingCoeff * ((l.erase x).map fun y => x + y).prod
  have htaylor_d : Polynomial.taylor x R = C d * (X * elemGenPoly (invDiff x l)) := by
    rw [htaylor_R, hlist_prod]
    simp only [d, map_mul]
    ring
  -- Read off `d = R.derivative.eval x` from the coefficient of `X^1`.
  have hd_eq : R.derivative.eval x = d := by
    have hc1 := congrArg (fun p : L[X] => p.coeff 1) htaylor_d
    rw [Polynomial.taylor_coeff_one, coeff_C_mul, coeff_X_mul, elemGenPoly_coeff_zero, mul_one] at hc1
    exact hc1
  rw [hd_eq]
  exact htaylor_d

/-- Evaluation of Hasse derivatives 2, 3, 4 at any root `x` of a split polynomial `R`
with distinct root list `l`. -/
theorem hasseDeriv_eval_eq_deriv_mul_elem [CharP L 2] [IsAlgClosed L]
    {R : L[X]} (hR : R ≠ 0) {l : List L} (hl : (↑l : Multiset L) = R.roots)
    (hd : l.Nodup) {x : L} (hx : x ∈ l) :
    (hasseDeriv 2 R).eval x = R.derivative.eval x * e1 (invDiff x l) ∧
    (hasseDeriv 3 R).eval x = R.derivative.eval x * e2 (invDiff x l) ∧
    (hasseDeriv 4 R).eval x = R.derivative.eval x * e3 (invDiff x l) := by
  have ht := taylor_eq_deriv_mul_elemGenPoly hR hl hd hx
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (fun p : L[X] => p.coeff 2) ht
    rw [Polynomial.taylor_coeff, coeff_C_mul, coeff_X_mul, elemGenPoly_coeff_one] at h
    exact h
  · have h := congrArg (fun p : L[X] => p.coeff 3) ht
    rw [Polynomial.taylor_coeff, coeff_C_mul, coeff_X_mul, elemGenPoly_coeff_two] at h
    exact h
  · have h := congrArg (fun p : L[X] => p.coeff 4) ht
    rw [Polynomial.taylor_coeff, coeff_C_mul, coeff_X_mul, elemGenPoly_coeff_three] at h
    exact h

/-- At any root `x` of a separable polynomial `R`, `x^3 * p3 (invDiff x l) = (hasseNum R).eval x / (R'.eval x)^3`. -/
theorem invCube_eq_hasseNum_div_deriv_cube [CharP L 2] [IsAlgClosed L]
    {R : L[X]} (hsep : R.Separable) {l : List L} (hl : (↑l : Multiset L) = R.roots)
    (hd : l.Nodup) {x : L} (hx : x ∈ l) :
    x ^ 3 * p3 (invDiff x l) = (hasseNum R).eval x / (R.derivative.eval x) ^ 3 := by
  have hR : R ≠ 0 := hsep.squarefree.ne_zero
  obtain ⟨h2, h3, h4⟩ := hasseDeriv_eval_eq_deriv_mul_elem hR hl hd hx
  have hxroot : R.eval x = 0 := by
    have hmem : x ∈ R.roots := hl ▸ (Multiset.mem_coe.mpr hx)
    exact (mem_roots hR).mp hmem
  have hderiv_ne : R.derivative.eval x ≠ 0 := by
    obtain ⟨A, B, hAB⟩ := hsep
    have hev := congrArg (eval x) hAB
    simp only [eval_add, eval_mul, hxroot, mul_zero, zero_add, eval_one] at hev
    intro h0
    rw [h0, mul_zero] at hev
    exact zero_ne_one hev
  rw [p3_eq_e1_e2_e3, hasseNum]
  simp only [eval_mul, eval_add, eval_pow, eval_X, h2, h3, h4]
  field_simp [hderiv_ne]

/-- **Universal Pure Characteristic-2 Berlekamp–Hasse Residue Theorem (`berlekamp_hasse_residue`):**
Over an algebraically closed field `L` of characteristic 2, for any separable polynomial
`R : L[X]`, root list `l` with `(↑l : Multiset L) = R.roots`, and any Bézout identity
`U * R + V * R.derivative ^ 2 = 1`:
`berlekamp l = (R.natDegree.choose 2 : L) + resInf (R.derivative ^ 2 * R) (hasseNum R)
  + resInf (R.derivative ^ 2) (hasseNum R * U)`. -/
theorem berlekamp_hasse_residue [CharP L 2] [IsAlgClosed L]
    {R U V : L[X]} (hsep : R.Separable)
    {l : List L} (hl : (↑l : Multiset L) = R.roots)
    (hbez : U * R + V * R.derivative ^ 2 = 1) :
    CP20.Roots.berlekamp l =
      (R.natDegree.choose 2 : L) +
        resInf (R.derivative ^ 2 * R) (hasseNum R) +
        resInf (R.derivative ^ 2) (hasseNum R * U) := by
  have hR : R ≠ 0 := hsep.squarefree.ne_zero
  have hd : l.Nodup := by
    rw [← Multiset.coe_nodup, hl]
    exact Polynomial.nodup_roots hsep
  have hlen : l.length = R.natDegree := by
    have hcard := congrArg Multiset.card hl
    rw [Multiset.coe_card] at hcard
    have h : R.roots.card = R.natDegree := by
      simpa [Polynomial.aroots_def] using IsAlgClosed.card_aroots_eq_natDegree (A := L) (B := L) (p := R)
    exact hcard.trans h
  by_cases hdeg0 : R.natDegree = 0
  · have hl0 : l = [] := List.eq_nil_of_length_eq_zero (hlen.trans hdeg0)
    have hR' : R.derivative = 0 := by
      rw [eq_C_of_natDegree_eq_zero hdeg0, derivative_C]
    subst hl0
    simp [CP20.Roots.berlekamp, CP20.Roots.pairs, hdeg0, hR', resInf]
  have hcopR : IsCoprime R R.derivative := hsep
  have hR' : R.derivative ≠ 0 := by
    intro h0
    have hcop : IsCoprime R 0 := h0 ▸ hcopR
    have hunit : IsUnit R := isCoprime_zero_right.mp hcop
    exact hdeg0 (natDegree_eq_zero_of_isUnit hunit)
  have hR'2 : R.derivative ^ 2 ≠ 0 := pow_ne_zero 2 hR'
  -- Express the inverse-cube root sum as `resInf R (hasseNum R * V)`.
  have hcop_sq : IsCoprime R (R.derivative ^ 2) := IsCoprime.pow_right hcopR
  obtain ⟨A, B, hAB⟩ := hcopR
  have hR_dvd_sub : R ∣ (V - B ^ 2) := by
    have hmul : R ∣ (V - B ^ 2) * R.derivative ^ 2 := by
      have hid : (V - B ^ 2) * R.derivative ^ 2 =
          R * (A * (B * R.derivative + 1) - U) := by
        have h1 : V * R.derivative ^ 2 = 1 - U * R := by linear_combination hbez
        have h2 : B * R.derivative = 1 - A * R := by linear_combination hAB
        calc
          (V - B ^ 2) * R.derivative ^ 2
              = V * R.derivative ^ 2 - (B * R.derivative) ^ 2 := by ring
          _ = (1 - U * R) - (1 - A * R) ^ 2 := by rw [h1, h2]
          _ = R * (A * ((1 - A * R) + 1) - U) := by ring
          _ = R * (A * (B * R.derivative + 1) - U) := by rw [← h2]
      exact ⟨A * (B * R.derivative + 1) - U, hid⟩
    exact hcop_sq.dvd_of_dvd_mul_right hmul
  have hR_dvd_num : R ∣ (hasseNum R * B ^ 3 * R.derivative - hasseNum R * V) := by
    have hid : hasseNum R * B ^ 3 * R.derivative - hasseNum R * V =
        hasseNum R * B ^ 2 * (B * R.derivative - 1) - hasseNum R * (V - B ^ 2) := by ring
    have hBR : R ∣ (B * R.derivative - 1) := ⟨-A, by linear_combination hAB⟩
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hBR _) (dvd_mul_of_dvd_right hR_dvd_sub _)
  have hres_R : resInf R (hasseNum R * V) =
      (l.map fun x => x ^ 3 * p3 (invDiff x l)).sum := by
    rw [← resInf_congr_of_dvd_sub hR_dvd_num]
    have hw := CP20.Roots.weighted_roots hR (hasseNum R * B ^ 3)
    have hres_w := ((atInfinity_iff_eq_resInf hR).mp hw).symm
    rw [hres_w, ← hl, Multiset.map_coe, Multiset.sum_coe]
    refine congrArg List.sum (List.map_congr_left fun x hx => ?_)
    have hxroot : R.eval x = 0 := (mem_roots hR).mp (hl ▸ Multiset.mem_coe.mpr hx)
    have hB_inv : B.eval x * R.derivative.eval x = 1 := by
      have hev := congrArg (eval x) hAB
      simp only [eval_add, eval_mul, hxroot, mul_zero, zero_add, eval_one] at hev
      exact hev
    have hderiv_ne : R.derivative.eval x ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hB_inv; exact zero_ne_one hB_inv
    have hB_eq : B.eval x = (R.derivative.eval x)⁻¹ :=
      eq_inv_of_mul_eq_one_left hB_inv
    rw [invCube_eq_hasseNum_div_deriv_cube hsep hl hd hx, eval_mul, eval_pow, hB_eq,
      div_eq_mul_inv, inv_pow]
  -- Partial fraction split of `resInf (R'^2 * R) (hasseNum R)` using `U * R + V * R'^2 = 1`.
  have hpf : resInf (R.derivative ^ 2 * R) (hasseNum R) =
      resInf (R.derivative ^ 2) (hasseNum R * U) + resInf R (hasseNum R * V) := by
    have hnum : hasseNum R = (hasseNum R * U) * R + (hasseNum R * V) * R.derivative ^ 2 := by
      calc
        hasseNum R = hasseNum R * 1 := (mul_one _).symm
        _ = hasseNum R * (U * R + V * R.derivative ^ 2) := by rw [← hbez]
        _ = (hasseNum R * U) * R + (hasseNum R * V) * R.derivative ^ 2 := by ring
    conv_lhs => rw [hnum]
    exact resInf_mul_add_eq hR'2 hR (hasseNum R * U) (hasseNum R * V)
  have hres_R' : resInf R (hasseNum R * V) =
      resInf (R.derivative ^ 2 * R) (hasseNum R) + resInf (R.derivative ^ 2) (hasseNum R * U) := by
    rw [hpf]
    set a := resInf (R.derivative ^ 2) (hasseNum R * U)
    set b := resInf R (hasseNum R * V)
    rw [show a + b + a = b + (a + a) by ring, CharTwo.add_self_eq_zero, add_zero]
  rw [berlekamp_eq_choose_add_invCube hd, hlen, ← hres_R, hres_R', add_assoc]

/-- Base-field compatibility of `resInf` under an injective field homomorphism. -/
theorem resInf_map {K M : Type} [Field K] [Field M] (φ : K →+* M) (F A : K[X]) :
    resInf (F.map φ) (A.map φ) = φ (resInf F A) := by
  by_cases hF : F = 0
  · subst hF; simp [resInf]
  · have hF' : F.map φ ≠ 0 := Polynomial.map_ne_zero hF
    exact ((atInfinity_iff_eq_resInf hF').mp (atInfinity_map φ (atInfinity_resInf hF A))).symm

/-- Base-field version of `berlekamp_hasse_residue` for separable `R : K[X]` and its root
list `l` in an algebraically closed extension `L`. -/
theorem berlekamp_hasse_residue_base {K : Type} [Field K] [CharP K 2]
    [CharP L 2] [Algebra K L] [IsAlgClosed L]
    {R U V : K[X]} (hsep : R.Separable)
    {l : List L} (hl : (↑l : Multiset L) = R.aroots L)
    (hbez : U * R + V * R.derivative ^ 2 = 1) :
    CP20.Roots.berlekamp l =
      algebraMap K L ((R.natDegree.choose 2 : K) +
        resInf (R.derivative ^ 2 * R) (hasseNum R) +
        resInf (R.derivative ^ 2) (hasseNum R * U)) := by
  let φ := algebraMap K L
  have hsepL : (R.map φ).Separable := hsep.map
  have hlL : (↑l : Multiset L) = (R.map φ).roots := by simpa [Polynomial.aroots_def] using hl
  have hbezL : U.map φ * R.map φ + V.map φ * (R.map φ).derivative ^ 2 = 1 := by
    have h := congrArg (Polynomial.map φ) hbez
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.derivative_map] using h
  rw [berlekamp_hasse_residue hsepL hlL hbezL]
  rw [Polynomial.natDegree_map_eq_of_injective φ.injective, ← hasseNum_map φ R,
    Polynomial.derivative_map, ← Polynomial.map_pow, ← Polynomial.map_mul,
    ← Polynomial.map_mul, resInf_map, resInf_map]
  simp [φ]

end HasseAndBerlekamp

end Layer1BerlekampHasse

/-! ### Layer 2: Exact Separation for `R(t) = P(t²) + t Q(t²)` -/

section Layer2LiftPQ

variable {K : Type} [Field K]

/-- The polynomial `liftPQ P Q = P(X²) + X * Q(X²)`. -/
def liftPQ (P Q : K[X]) : K[X] :=
  P.comp (X ^ 2) + X * Q.comp (X ^ 2)

theorem coeff_comp_X_sq_even (P : K[X]) (j : ℕ) :
    (P.comp (X ^ 2)).coeff (2 * j) = P.coeff j := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [add_comp, coeff_add, coeff_add, ihp, ihq]
  | monomial n a =>
    rw [monomial_comp, ← pow_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : n = j
    · subst h; simp [mul_comm]
    · have h' : 2 * j ≠ 2 * n := by omega
      simp [h, h']

theorem coeff_comp_X_sq_odd (P : K[X]) (j : ℕ) :
    (P.comp (X ^ 2)).coeff (2 * j + 1) = 0 := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq => rw [add_comp, coeff_add, ihp, ihq, add_zero]
  | monomial n a =>
    rw [monomial_comp, ← pow_mul, coeff_C_mul_X_pow]
    have h' : 2 * j + 1 ≠ 2 * n := by omega
    simp [h']

theorem natDegree_comp_X_sq (P : K[X]) :
    (P.comp (X ^ 2)).natDegree = 2 * P.natDegree := by
  rw [Polynomial.natDegree_comp, natDegree_X_pow, mul_comm]

theorem leadingCoeff_comp_X_sq (P : K[X]) :
    (P.comp (X ^ 2)).leadingCoeff = P.leadingCoeff := by
  rw [leadingCoeff, natDegree_comp_X_sq, coeff_comp_X_sq_even, leadingCoeff]

theorem comp_X_sq_ne_zero {P : K[X]} (hP : P ≠ 0) : P.comp (X ^ 2) ≠ 0 := by
  intro h
  have hc := congrArg Polynomial.leadingCoeff h
  rw [leadingCoeff_comp_X_sq, leadingCoeff_zero] at hc
  exact leadingCoeff_ne_zero.mpr hP hc

theorem natDegree_liftPQ_of_lt {P Q : K[X]} (hlt : Q.natDegree < P.natDegree) :
    (liftPQ P Q).natDegree = 2 * P.natDegree := by
  unfold liftPQ
  have h1 : (X * Q.comp (X ^ 2)).natDegree < (P.comp (X ^ 2)).natDegree := by
    rw [natDegree_comp_X_sq]
    by_cases hQ : Q = 0
    · simp [hQ]; omega
    · rw [natDegree_X_mul (comp_X_sq_ne_zero hQ), natDegree_comp_X_sq]; omega
  rw [natDegree_add_eq_left_of_natDegree_lt h1, natDegree_comp_X_sq]

/-- Residue at infinity of `(A(t²) + t B(t²)) / G(t²)` equals `resInf G B`. -/
theorem resInf_comp_X_sq (G A B : K[X]) :
    resInf (G.comp (X ^ 2)) (A.comp (X ^ 2) + X * B.comp (X ^ 2)) = resInf G B := by
  by_cases hG : G = 0
  · subst hG; simp [resInf]
  have hG2 : G.comp (X ^ 2) ≠ 0 := comp_X_sq_ne_zero hG
  by_cases hGdeg : G.natDegree = 0
  · have hG2deg : (G.comp (X ^ 2)).natDegree = 0 := by
      rw [natDegree_comp_X_sq, hGdeg, mul_zero]
    rw [resInf_eq_zero_of_natDegree_eq_zero hG2deg, resInf_eq_zero_of_natDegree_eq_zero hGdeg]
  have hGpos : 0 < G.natDegree := Nat.pos_of_ne_zero hGdeg
  obtain ⟨R, hRdvd, hRdeg, hRcoeff⟩ := atInfinity_resInf hG B
  set T : K[X] := A % G
  have hTdvd : G ∣ (A - T) := ⟨A / G, by
    have h := EuclideanDomain.div_add_mod A G
    exact (eq_sub_of_add_eq h).symm⟩
  have hTdeg : T.degree < (G.natDegree : WithBot ℕ) := by
    rw [← degree_eq_natDegree hG]
    exact Polynomial.degree_mod_lt A hG
  have hcomp_dvd : ∀ {P₁ P₂ : K[X]}, P₁ ∣ P₂ → P₁.comp (X ^ 2) ∣ P₂.comp (X ^ 2) := by
    rintro P₁ P₂ ⟨W, rfl⟩
    exact ⟨W.comp (X ^ 2), mul_comp ..⟩
  symm
  rw [← atInfinity_iff_eq_resInf hG2]
  refine ⟨T.comp (X ^ 2) + X * R.comp (X ^ 2), ?_, ?_, ?_⟩
  · have hsub : (A.comp (X ^ 2) + X * B.comp (X ^ 2)) - (T.comp (X ^ 2) + X * R.comp (X ^ 2)) =
        (A - T).comp (X ^ 2) + X * (B - R).comp (X ^ 2) := by
      rw [sub_comp, sub_comp]; ring
    rw [hsub]
    exact dvd_add (hcomp_dvd hTdvd) (dvd_mul_of_dvd_right (hcomp_dvd hRdvd) X)
  · rw [natDegree_comp_X_sq]
    have hTnat : T.natDegree < G.natDegree := by
      by_cases h0 : T = 0
      · rw [h0, natDegree_zero]; exact hGpos
      · exact (natDegree_lt_iff_degree_lt h0).mpr hTdeg
    have hRnat : R.natDegree < G.natDegree := by
      by_cases h0 : R = 0
      · rw [h0, natDegree_zero]; exact hGpos
      · exact (natDegree_lt_iff_degree_lt h0).mpr hRdeg
    have h1 : (T.comp (X ^ 2)).natDegree < 2 * G.natDegree := by
      rw [natDegree_comp_X_sq]; omega
    have h2 : (X * R.comp (X ^ 2)).natDegree < 2 * G.natDegree := by
      by_cases h0 : R = 0
      · simp [h0]; omega
      · rw [natDegree_X_mul (comp_X_sq_ne_zero h0), natDegree_comp_X_sq]; omega
    exact degree_le_natDegree.trans_lt
      (by exact_mod_cast ((natDegree_add_le _ _).trans_lt (max_lt h1 h2)))
  · rw [natDegree_comp_X_sq, leadingCoeff_comp_X_sq, coeff_add,
      show 2 * G.natDegree - 1 = 2 * (G.natDegree - 1) + 1 by omega,
      coeff_comp_X_sq_odd, zero_add, coeff_X_mul, coeff_comp_X_sq_even, hRcoeff]

section CharTwoHassePQ

variable [CharP K 2]

private theorem choose_two_mul_one_mod_two (j : ℕ) : (2 * j).choose 1 % 2 = 0 := by
  rw [Nat.choose_one_right]; omega

private theorem choose_two_mul_two_mod_two (j : ℕ) : (2 * j).choose 2 % 2 = j % 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : (2 * (j + 1)).choose 2 = (2 * j).choose 2 + 2 * (2 * j) + 1 := by
      have h1 : (2 * j + 2).choose 2 = (2 * j + 1).choose 1 + (2 * j + 1).choose 2 :=
        Nat.choose_succ_succ (2 * j + 1) 1
      have h2 : (2 * j + 1).choose 2 = (2 * j).choose 1 + (2 * j).choose 2 :=
        Nat.choose_succ_succ (2 * j) 1
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, h1, h2, Nat.choose_one_right, Nat.choose_one_right]
      omega
    rw [hstep]; omega

private theorem choose_two_mul_three_mod_two (j : ℕ) : (2 * j).choose 3 % 2 = 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : (2 * (j + 1)).choose 3 =
        (2 * j).choose 3 + 2 * (2 * j).choose 2 + (2 * j) := by
      have h1 : (2 * j + 2).choose 3 = (2 * j + 1).choose 2 + (2 * j + 1).choose 3 :=
        Nat.choose_succ_succ (2 * j + 1) 2
      have h2 : (2 * j + 1).choose 2 = (2 * j).choose 1 + (2 * j).choose 2 :=
        Nat.choose_succ_succ (2 * j) 1
      have h3 : (2 * j + 1).choose 3 = (2 * j).choose 2 + (2 * j).choose 3 :=
        Nat.choose_succ_succ (2 * j) 2
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, h1, h2, h3, Nat.choose_one_right]
      omega
    rw [hstep]; omega

private theorem choose_two_mul_four_mod_two (j : ℕ) :
    (2 * j).choose 4 % 2 = j.choose 2 % 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2mod := choose_two_mul_two_mod_two j
    have hstep : (2 * (j + 1)).choose 4 =
        (2 * j).choose 4 + 2 * (2 * j).choose 3 + (2 * j).choose 2 := by
      have h1 : (2 * j + 2).choose 4 = (2 * j + 1).choose 3 + (2 * j + 1).choose 4 :=
        Nat.choose_succ_succ (2 * j + 1) 3
      have h2 : (2 * j + 1).choose 3 = (2 * j).choose 2 + (2 * j).choose 3 :=
        Nat.choose_succ_succ (2 * j) 2
      have h3 : (2 * j + 1).choose 4 = (2 * j).choose 3 + (2 * j).choose 4 :=
        Nat.choose_succ_succ (2 * j) 3
      rw [show 2 * (j + 1) = 2 * j + 2 by omega, h1, h2, h3]
      omega
    have hj : (j + 1).choose 2 = j + j.choose 2 := by
      simpa [Nat.choose_one_right] using Nat.choose_succ_succ j 1
    rw [hstep, hj]; omega

private theorem natCast_eq_of_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (a : K) = (b : K) := by
  rw [CharTwo.natCast_eq_mod a, CharTwo.natCast_eq_mod b, h]

theorem hasseDeriv_one_comp_X_sq (P : K[X]) :
    hasseDeriv 1 (P.comp (X ^ 2)) = 0 := by
  ext m
  rw [hasseDeriv_coeff, coeff_zero]
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, coeff_comp_X_sq_odd, mul_zero]
  · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega,
      natCast_eq_of_mod_two_eq (b := 0) (by simp),
      Nat.cast_zero, zero_mul]

theorem hasseDeriv_two_comp_X_sq (P : K[X]) :
    hasseDeriv 2 (P.comp (X ^ 2)) = P.derivative.comp (X ^ 2) := by
  ext m
  rw [hasseDeriv_coeff]
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, show 2 * j + 2 = 2 * (j + 1) by omega, coeff_comp_X_sq_even,
      coeff_comp_X_sq_even, coeff_derivative,
      natCast_eq_of_mod_two_eq (choose_two_mul_two_mod_two (j + 1)), Nat.cast_add, Nat.cast_one,
      mul_comm]
  · rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, coeff_comp_X_sq_odd,
      coeff_comp_X_sq_odd, mul_zero]

theorem hasseDeriv_three_comp_X_sq (P : K[X]) :
    hasseDeriv 3 (P.comp (X ^ 2)) = 0 := by
  ext m
  rw [hasseDeriv_coeff, coeff_zero]
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, show 2 * j + 3 = 2 * (j + 1) + 1 by omega, coeff_comp_X_sq_odd, mul_zero]
  · rw [show 2 * j + 1 + 3 = 2 * (j + 2) by omega,
      natCast_eq_of_mod_two_eq (b := 0) (by simpa using choose_two_mul_three_mod_two (j + 2)),
      Nat.cast_zero, zero_mul]

theorem hasseDeriv_four_comp_X_sq (P : K[X]) :
    hasseDeriv 4 (P.comp (X ^ 2)) = (hasseDeriv 2 P).comp (X ^ 2) := by
  ext m
  rw [hasseDeriv_coeff]
  rcases Nat.even_or_odd m with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [← two_mul, show 2 * j + 4 = 2 * (j + 2) by omega, coeff_comp_X_sq_even,
      coeff_comp_X_sq_even, hasseDeriv_coeff,
      natCast_eq_of_mod_two_eq (choose_two_mul_four_mod_two (j + 2))]
  · rw [show 2 * j + 1 + 4 = 2 * (j + 2) + 1 by omega, coeff_comp_X_sq_odd,
      coeff_comp_X_sq_odd, mul_zero]

omit [CharP K 2] in
theorem hasseDeriv_X_mul (k : ℕ) (hk : 1 ≤ k) (g : K[X]) :
    hasseDeriv k (X * g) = X * hasseDeriv k g + hasseDeriv (k - 1) g := by
  ext m
  rw [hasseDeriv_coeff, coeff_add, hasseDeriv_coeff]
  cases m with
  | zero =>
    rw [zero_add, coeff_X_mul_zero, zero_add,
      show k = (k - 1) + 1 by omega, coeff_X_mul]
    simp [Nat.choose_self]
  | succ m =>
    rw [coeff_X_mul, hasseDeriv_coeff, show m + 1 + k = (m + k) + 1 by omega, coeff_X_mul,
      show m + 1 + (k - 1) = m + k by omega]
    have hch : (m + k + 1).choose k = (m + k).choose k + (m + k).choose (k - 1) := by
      cases k with
      | zero => omega
      | succ k' =>
        simpa [Nat.succ_eq_add_one, add_comm] using Nat.choose_succ_succ (m + (k' + 1)) k'
    rw [hch, Nat.cast_add, add_mul]

/-- Explicit formulas for Hasse derivatives 1, 2, 3, 4 of `R = liftPQ P Q = P(t²) + t Q(t²)`. -/
theorem derivative_liftPQ (P Q : K[X]) :
    (liftPQ P Q).derivative = Q.comp (X ^ 2) := by
  rw [← hasseDeriv_one', liftPQ, map_add, hasseDeriv_one_comp_X_sq, zero_add,
    hasseDeriv_X_mul 1 le_rfl, hasseDeriv_one_comp_X_sq, mul_zero, zero_add, Nat.sub_self,
    hasseDeriv_zero']

theorem hasseDeriv_two_liftPQ (P Q : K[X]) :
    hasseDeriv 2 (liftPQ P Q) = P.derivative.comp (X ^ 2) + X * Q.derivative.comp (X ^ 2) := by
  rw [liftPQ, map_add, hasseDeriv_two_comp_X_sq, hasseDeriv_X_mul 2 (by decide),
    hasseDeriv_two_comp_X_sq, show (2 : ℕ) - 1 = 1 by rfl, hasseDeriv_one_comp_X_sq, add_zero]

theorem hasseDeriv_three_liftPQ (P Q : K[X]) :
    hasseDeriv 3 (liftPQ P Q) = Q.derivative.comp (X ^ 2) := by
  rw [liftPQ, map_add, hasseDeriv_three_comp_X_sq, zero_add, hasseDeriv_X_mul 3 (by decide),
    hasseDeriv_three_comp_X_sq, mul_zero, zero_add, show (3 : ℕ) - 1 = 2 by rfl,
    hasseDeriv_two_comp_X_sq]

theorem hasseDeriv_four_liftPQ (P Q : K[X]) :
    hasseDeriv 4 (liftPQ P Q) =
      (hasseDeriv 2 P).comp (X ^ 2) + X * (hasseDeriv 2 Q).comp (X ^ 2) := by
  rw [liftPQ, map_add, hasseDeriv_four_comp_X_sq, hasseDeriv_X_mul 4 (by decide),
    hasseDeriv_four_comp_X_sq, show (4 : ℕ) - 1 = 3 by rfl, hasseDeriv_three_comp_X_sq, add_zero]

/-- Explicit Bézout lift from `IsCoprime P Q` to `IsCoprime (liftPQ P Q) (Q(t²)²)`. -/
theorem exists_bezout_liftPQ {P Q : K[X]} (hcop : IsCoprime P Q) :
    ∃ U V : K[X], U * liftPQ P Q + V * (Q.comp (X ^ 2)) ^ 2 = 1 := by
  obtain ⟨u, v, huv⟩ := hcop.pow_right (n := 2)
  have huv2 : u.comp (X ^ 2) * P.comp (X ^ 2) + v.comp (X ^ 2) * (Q.comp (X ^ 2)) ^ 2 = 1 := by
    have h := congrArg (fun f : K[X] => f.comp (X ^ 2)) huv
    simpa [add_comp, mul_comp, pow_comp, one_comp] using h
  set u2 := u.comp (X ^ 2)
  set v2 := v.comp (X ^ 2)
  set P2 := P.comp (X ^ 2)
  set Q2 := Q.comp (X ^ 2)
  refine ⟨u2 * (1 + X * u2 * Q2), X ^ 2 * u2 ^ 2 + (1 + X * u2 * Q2) * v2, ?_⟩
  have h1 : u2 * P2 = 1 + v2 * Q2 ^ 2 := by
    have h := eq_neg_of_add_eq_zero_left
      (show (u2 * P2 + (1 + v2 * Q2 ^ 2)) = 0 by
        rw [show u2 * P2 + (1 + v2 * Q2 ^ 2) = (u2 * P2 + v2 * Q2 ^ 2) + 1 by ring, huv2,
          CharTwo.add_self_eq_zero])
    rwa [CharTwo.neg_eq] at h
  have hsq : (1 + X * u2 * Q2) * (1 + X * u2 * Q2) = 1 + X ^ 2 * u2 ^ 2 * Q2 ^ 2 := by
    rw [← sq, CharTwo.add_sq, one_pow]; ring
  calc
    u2 * (1 + X * u2 * Q2) * (P2 + X * Q2) + (X ^ 2 * u2 ^ 2 + (1 + X * u2 * Q2) * v2) * Q2 ^ 2
        = (1 + X * u2 * Q2) * (u2 * P2 + X * u2 * Q2) +
            (X ^ 2 * u2 ^ 2 + (1 + X * u2 * Q2) * v2) * Q2 ^ 2 := by ring
    _ = (1 + X * u2 * Q2) * ((1 + v2 * Q2 ^ 2) + X * u2 * Q2) +
            (X ^ 2 * u2 ^ 2 + (1 + X * u2 * Q2) * v2) * Q2 ^ 2 := by rw [h1]
    _ = (1 + X * u2 * Q2) * (1 + X * u2 * Q2) +
            (X ^ 2 * u2 ^ 2 * Q2 ^ 2) +
            ((1 + X * u2 * Q2) * v2 * Q2 ^ 2 + (1 + X * u2 * Q2) * v2 * Q2 ^ 2) := by ring
    _ = (1 + X ^ 2 * u2 ^ 2 * Q2 ^ 2) + X ^ 2 * u2 ^ 2 * Q2 ^ 2 + 0 := by
          rw [hsq, CharTwo.add_self_eq_zero]
    _ = 1 + (X ^ 2 * u2 ^ 2 * Q2 ^ 2 + X ^ 2 * u2 ^ 2 * Q2 ^ 2) := by ring
    _ = 1 := by rw [CharTwo.add_self_eq_zero, add_zero]

/-- If `IsCoprime P Q`, then `liftPQ P Q` is separable. -/
theorem separable_liftPQ {P Q : K[X]} (hcop : IsCoprime P Q) :
    (liftPQ P Q).Separable := by
  obtain ⟨U, V, hUV⟩ := exists_bezout_liftPQ hcop
  rw [separable_def, derivative_liftPQ]
  exact ⟨U, V * Q.comp (X ^ 2), by rw [mul_assoc V, ← sq]; exact hUV⟩

/-- Congruence of `hasseNum (liftPQ P Q) * U` modulo `Q(t²)²` when `Q² ∣ (P₁ - P₂)`. -/
theorem hasseNum_liftPQ_mul_congr {P₁ P₂ Q U₁ V₁ U₂ V₂ : K[X]}
    (hmod : Q ^ 2 ∣ (P₁ - P₂))
    (h1 : U₁ * liftPQ P₁ Q + V₁ * (Q.comp (X ^ 2)) ^ 2 = 1)
    (h2 : U₂ * liftPQ P₂ Q + V₂ * (Q.comp (X ^ 2)) ^ 2 = 1) :
    (Q.comp (X ^ 2)) ^ 2 ∣
      (hasseNum (liftPQ P₁ Q) * U₁ - hasseNum (liftPQ P₂ Q) * U₂) := by
  set Q2 := Q.comp (X ^ 2)
  set R₁ := liftPQ P₁ Q
  set R₂ := liftPQ P₂ Q
  obtain ⟨W, hW⟩ := hmod
  -- `Q² ∣ (P₁' - P₂')` in char 2 because `(Q²)' = 0`.
  have hderiv_sub : P₁.derivative - P₂.derivative = Q ^ 2 * W.derivative := by
    have h := congrArg Polynomial.derivative hW
    rw [map_sub, derivative_mul, deriv_sq_eq_zero, zero_mul, zero_add] at h
    exact h
  have hR_sub : Q2 ^ 2 ∣ (R₁ - R₂) := by
    refine ⟨W.comp (X ^ 2), ?_⟩
    have h := congrArg (fun f : K[X] => f.comp (X ^ 2)) hW
    rw [sub_comp, mul_comp, pow_comp] at h
    calc
      R₁ - R₂ = P₁.comp (X ^ 2) - P₂.comp (X ^ 2) := by simp [R₁, R₂, liftPQ]
      _ = Q2 ^ 2 * W.comp (X ^ 2) := h
  have hD2_sub : Q2 ^ 2 ∣ (hasseDeriv 2 R₁ - hasseDeriv 2 R₂) := by
    refine ⟨W.derivative.comp (X ^ 2), ?_⟩
    have h := congrArg (fun f : K[X] => f.comp (X ^ 2)) hderiv_sub
    rw [sub_comp, mul_comp, pow_comp] at h
    calc
      hasseDeriv 2 R₁ - hasseDeriv 2 R₂
          = P₁.derivative.comp (X ^ 2) - P₂.derivative.comp (X ^ 2) := by
              simp [R₁, R₂, hasseDeriv_two_liftPQ]
      _ = Q2 ^ 2 * W.derivative.comp (X ^ 2) := h
  have hH_sub : Q2 ^ 2 ∣ (hasseNum R₁ - hasseNum R₂) := by
    have h1' : R₁.derivative = Q2 := derivative_liftPQ P₁ Q
    have h2' : R₂.derivative = Q2 := derivative_liftPQ P₂ Q
    have h13 : hasseDeriv 3 R₁ = Q.derivative.comp (X ^ 2) := hasseDeriv_three_liftPQ P₁ Q
    have h23 : hasseDeriv 3 R₂ = Q.derivative.comp (X ^ 2) := hasseDeriv_three_liftPQ P₂ Q
    have hcube : Q2 ^ 2 ∣ ((hasseDeriv 2 R₁) ^ 3 - (hasseDeriv 2 R₂) ^ 3) := by
      have hid : (hasseDeriv 2 R₁) ^ 3 - (hasseDeriv 2 R₂) ^ 3 =
          (hasseDeriv 2 R₁ - hasseDeriv 2 R₂) *
            ((hasseDeriv 2 R₁) ^ 2 + hasseDeriv 2 R₁ * hasseDeriv 2 R₂ + (hasseDeriv 2 R₂) ^ 2) := by
        ring
      rw [hid]
      exact dvd_mul_of_dvd_left hD2_sub _
    have hmid : Q2 ^ 2 ∣ (Q2 * hasseDeriv 2 R₁ * Q.derivative.comp (X ^ 2) -
        Q2 * hasseDeriv 2 R₂ * Q.derivative.comp (X ^ 2)) := by
      have hid : Q2 * hasseDeriv 2 R₁ * Q.derivative.comp (X ^ 2) -
          Q2 * hasseDeriv 2 R₂ * Q.derivative.comp (X ^ 2) =
          Q2 * Q.derivative.comp (X ^ 2) * (hasseDeriv 2 R₁ - hasseDeriv 2 R₂) := by ring
      rw [hid]
      exact dvd_mul_of_dvd_right hD2_sub _
    have htail : Q2 ^ 2 ∣ (Q2 ^ 2 * hasseDeriv 4 R₁ - Q2 ^ 2 * hasseDeriv 4 R₂) :=
      ⟨hasseDeriv 4 R₁ - hasseDeriv 4 R₂, by ring⟩
    have hsum : hasseNum R₁ - hasseNum R₂ =
        X ^ 3 * (((hasseDeriv 2 R₁) ^ 3 - (hasseDeriv 2 R₂) ^ 3) +
          (Q2 * hasseDeriv 2 R₁ * Q.derivative.comp (X ^ 2) -
            Q2 * hasseDeriv 2 R₂ * Q.derivative.comp (X ^ 2)) +
          (Q2 ^ 2 * hasseDeriv 4 R₁ - Q2 ^ 2 * hasseDeriv 4 R₂)) := by
      simp only [hasseNum, h1', h2', h13, h23]
      ring
    rw [hsum]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_add hcube hmid) htail) _
  have hU_sub : Q2 ^ 2 ∣ (U₁ - U₂) := by
    have hid : U₁ - U₂ =
        U₁ * (1 - U₂ * R₂) - U₂ * (1 - U₁ * R₁) - U₁ * U₂ * (R₁ - R₂) := by ring
    have h1a : 1 - U₁ * R₁ = V₁ * Q2 ^ 2 := by linear_combination -h1
    have h2a : 1 - U₂ * R₂ = V₂ * Q2 ^ 2 := by linear_combination -h2
    rw [hid, h1a, h2a]
    exact dvd_sub
      (dvd_sub (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
        (dvd_mul_of_dvd_right (dvd_mul_left _ _) _))
      (dvd_mul_of_dvd_right hR_sub _)
  have hprod : hasseNum R₁ * U₁ - hasseNum R₂ * U₂ =
      (hasseNum R₁ - hasseNum R₂) * U₁ + hasseNum R₂ * (U₁ - U₂) := by ring
  rw [hprod]
  exact dvd_add (dvd_mul_of_dvd_left hH_sub _) (dvd_mul_of_dvd_right hU_sub _)

/-- Canonical finite-pole boundary term `resInf (Q(t²)²) (hasseNum (liftPQ P Q) * U)` for
`IsCoprime P Q`, independent of the Bézout inverse `U` and depending only on `P mod Q²`. -/
def finiteBoundaryTerm (P Q : K[X]) : K :=
  if h : IsCoprime P Q then
    resInf ((Q.comp (X ^ 2)) ^ 2) (hasseNum (liftPQ P Q) * (exists_bezout_liftPQ h).choose)
  else 0

theorem finiteBoundaryTerm_eq_resInf {P Q U V : K[X]} (hcop : IsCoprime P Q)
    (hbez : U * liftPQ P Q + V * (Q.comp (X ^ 2)) ^ 2 = 1) :
    finiteBoundaryTerm P Q = resInf ((Q.comp (X ^ 2)) ^ 2) (hasseNum (liftPQ P Q) * U) := by
  unfold finiteBoundaryTerm
  rw [dite_eq_left hcop]
  have hspec := (exists_bezout_liftPQ hcop).choose_spec
  obtain ⟨V₀, hbez₀⟩ := hspec
  exact resInf_congr_of_dvd_sub (hasseNum_liftPQ_mul_congr (by simp : Q ^ 2 ∣ (P - P)) hbez₀ hbez)

/-- **Congruence invariance of `finiteBoundaryTerm P Q`:** depends solely on `P mod Q²`. -/
theorem finiteBoundaryTerm_congr {P₁ P₂ Q : K[X]}
    (hcop₁ : IsCoprime P₁ Q) (hcop₂ : IsCoprime P₂ Q) (hmod : Q ^ 2 ∣ (P₁ - P₂)) :
    finiteBoundaryTerm P₁ Q = finiteBoundaryTerm P₂ Q := by
  obtain ⟨U₁, V₁, h1⟩ := exists_bezout_liftPQ hcop₁
  obtain ⟨U₂, V₂, h2⟩ := exists_bezout_liftPQ hcop₂
  rw [finiteBoundaryTerm_eq_resInf hcop₁ h1, finiteBoundaryTerm_eq_resInf hcop₂ h2]
  exact resInf_congr_of_dvd_sub (hasseNum_liftPQ_mul_congr hmod h1 h2)

omit [CharP K 2] in
/-- Helper: `coeff (n - 1)` of `f.derivative` equals `(n : K) * f.coeff n` for `n ≥ 1`. -/
private theorem coeff_derivative_pred (f : K[X]) {n : ℕ} (hn : 1 ≤ n) :
    f.derivative.coeff (n - 1) = (n : K) * f.coeff n := by
  rw [coeff_derivative, show n - 1 + 1 = n by omega, mul_comm]
  congr 1
  rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]

omit [CharP K 2] in
/-- Helper: `resInf D A` when `A.natDegree < D.natDegree` and `D ≠ 0`. -/
private theorem resInf_of_natDegree_lt {D A : K[X]} (hD : D ≠ 0)
    (hlt : A.natDegree < D.natDegree) :
    resInf D A = A.coeff (D.natDegree - 1) / D.leadingCoeff := by
  have hdeg : A.degree < D.degree := by
    by_cases hA : A = 0
    · rw [hA, degree_zero, degree_eq_natDegree hD]; exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hA, degree_eq_natDegree hD]; exact_mod_cast hlt
  rw [resInf, (Polynomial.mod_eq_self_iff hD).mpr hdeg]

omit [CharP K 2] in
/-- Helper: coefficient of `X^(d₁ + d₂)` in `f * g` when `f.natDegree ≤ d₁` and `g.natDegree ≤ d₂`. -/
private theorem coeff_mul_add_of_natDegree_le {f g : K[X]} {d₁ d₂ : ℕ}
    (hf : f.natDegree ≤ d₁) (hg : g.natDegree ≤ d₂) :
    (f * g).coeff (d₁ + d₂) = f.coeff d₁ * g.coeff d₂ := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
  · intro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_cases ha : d₁ < a
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf ha), zero_mul]
    · have hb : d₂ < b := by
        by_contra hble
        apply hne
        ext <;> omega
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg hb), mul_zero]
  · intro h
    exact (h (Finset.mem_antidiagonal.mpr rfl)).elim

omit [CharP K 2] in
private theorem natDegree_hasseDeriv_le (k : ℕ) (f : K[X]) :
    (hasseDeriv k f).natDegree ≤ f.natDegree - k := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  rw [hasseDeriv_coeff]
  have hlt : f.natDegree < m + k := by omega
  rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero]

omit [CharP K 2] in
private theorem natDegree_deriv_le (f : K[X]) :
    f.derivative.natDegree ≤ f.natDegree - 1 :=
  natDegree_derivative_le f

/-- Helper: `resInf (P^3) (X^2 * (P')^3) = (P.natDegree : K)` for `0 < P.natDegree`. -/
private theorem resInf_P_cube_deriv_cube {P : K[X]} (hPpos : 0 < P.natDegree) :
    resInf (P ^ 3) (X ^ 2 * P.derivative ^ 3) = (P.natDegree : K) := by
  have hP : P ≠ 0 := fun h => by rw [h, natDegree_zero] at hPpos; omega
  have hP3 : P ^ 3 ≠ 0 := pow_ne_zero 3 hP
  have hdegD : (P ^ 3).natDegree = 3 * P.natDegree := natDegree_pow P 3
  have hP' : P.derivative.natDegree ≤ P.natDegree - 1 := natDegree_deriv_le P
  have hP'2 : (P.derivative ^ 2).natDegree ≤ 2 * (P.natDegree - 1) :=
    (natDegree_pow_le).trans (Nat.mul_le_mul_left 2 hP')
  have hP'3 : (P.derivative ^ 3).natDegree ≤ 3 * (P.natDegree - 1) :=
    (natDegree_pow_le).trans (Nat.mul_le_mul_left 3 hP')
  have hAdeg : (X ^ 2 * P.derivative ^ 3).natDegree < (P ^ 3).natDegree := by
    have h1 := natDegree_mul_le (p := X ^ 2) (q := P.derivative ^ 3)
    rw [natDegree_X_pow] at h1
    rw [hdegD]; omega
  rw [resInf_of_natDegree_lt hP3 hAdeg, hdegD, leadingCoeff_pow]
  have hc : (X ^ 2 * P.derivative ^ 3).coeff (3 * P.natDegree - 1) =
      ((P.natDegree : K) * P.leadingCoeff) ^ 3 := by
    rw [show 3 * P.natDegree - 1 = 2 + 3 * (P.natDegree - 1) by omega, coeff_X_pow_mul']
    have hge : 2 ≤ 2 + 3 * (P.natDegree - 1) := by omega
    rw [ite_eq_left hge, Nat.add_sub_cancel_left,
      show P.derivative ^ 3 = P.derivative * P.derivative ^ 2 by ring,
      show 3 * (P.natDegree - 1) = (P.natDegree - 1) + 2 * (P.natDegree - 1) by omega,
      coeff_mul_add_of_natDegree_le hP' hP'2,
      show P.derivative ^ 2 = P.derivative * P.derivative by ring,
      show 2 * (P.natDegree - 1) = (P.natDegree - 1) + (P.natDegree - 1) by omega,
      coeff_mul_add_of_natDegree_le hP' hP', coeff_derivative_pred P hPpos, coeff_natDegree]
    ring
  rw [hc, mul_pow, mul_div_cancel_right₀ _ (pow_ne_zero 3 (leadingCoeff_ne_zero.mpr hP))]
  rcases CharTwo.natCast_cases K P.natDegree with h0 | h1
  · rw [h0, zero_pow (by decide)]
  · rw [h1, one_pow]

omit [CharP K 2] in
/-- Helper: `resInf P (X * hasseDeriv 2 P) = (P.natDegree.choose 2 : K)` for `0 < P.natDegree`. -/
private theorem resInf_P_hasseDeriv_two {P : K[X]} (hPpos : 0 < P.natDegree) :
    resInf P (X * hasseDeriv 2 P) = (P.natDegree.choose 2 : K) := by
  have hP : P ≠ 0 := fun h => by rw [h, natDegree_zero] at hPpos; omega
  by_cases h1 : P.natDegree = 1
  · have h0 : hasseDeriv 2 P = 0 := hasseDeriv_eq_zero_of_lt_natDegree P 2 (by omega)
    rw [h0, mul_zero, resInf_zero, h1]
    simp
  have hge2 : 2 ≤ P.natDegree := by omega
  have hD2 : (hasseDeriv 2 P).natDegree ≤ P.natDegree - 2 := natDegree_hasseDeriv_le 2 P
  have hAdeg : (X * hasseDeriv 2 P).natDegree < P.natDegree := by
    have h1 := natDegree_mul_le (p := X) (q := hasseDeriv 2 P)
    rw [natDegree_X] at h1; omega
  rw [resInf_of_natDegree_lt hP hAdeg, show P.natDegree - 1 = (P.natDegree - 2) + 1 by omega,
    coeff_X_mul, hasseDeriv_coeff, show P.natDegree - 2 + 2 = P.natDegree by omega, coeff_natDegree,
    mul_div_cancel_right₀ _ (leadingCoeff_ne_zero.mpr hP)]

omit [CharP K 2] in
/-- Helper: `resInf (P * Q) (X * P' * Q') = (P.natDegree * Q.natDegree : K)`. -/
private theorem resInf_PQ_derivs {P Q : K[X]} (hPpos : 0 < P.natDegree) (hQ : Q ≠ 0) :
    resInf (P * Q) (X * P.derivative * Q.derivative) =
      ((P.natDegree * Q.natDegree : ℕ) : K) := by
  have hP : P ≠ 0 := fun h => by rw [h, natDegree_zero] at hPpos; omega
  by_cases hQ0 : Q.natDegree = 0
  · have hQd : Q.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero hQ0, derivative_C]
    rw [hQd, mul_zero, resInf_zero, hQ0, mul_zero, Nat.cast_zero]
  have hQpos : 0 < Q.natDegree := Nat.pos_of_ne_zero hQ0
  have hPQ : P * Q ≠ 0 := mul_ne_zero hP hQ
  have hP' : P.derivative.natDegree ≤ P.natDegree - 1 := natDegree_deriv_le P
  have hQ' : Q.derivative.natDegree ≤ Q.natDegree - 1 := natDegree_deriv_le Q
  have hdegD : (P * Q).natDegree = P.natDegree + Q.natDegree := natDegree_mul hP hQ
  have hAdeg : (X * P.derivative * Q.derivative).natDegree < (P * Q).natDegree := by
    have h1 := natDegree_mul_le (p := X) (q := P.derivative * Q.derivative)
    have h2 := natDegree_mul_le (p := P.derivative) (q := Q.derivative)
    rw [mul_assoc, hdegD]; rw [natDegree_X] at h1; omega
  rw [resInf_of_natDegree_lt hPQ hAdeg, hdegD, leadingCoeff_mul, mul_assoc,
    show P.natDegree + Q.natDegree - 1 = ((P.natDegree - 1) + (Q.natDegree - 1)) + 1 by omega,
    coeff_X_mul, coeff_mul_add_of_natDegree_le hP' hQ',
    coeff_derivative_pred P hPpos, coeff_derivative_pred Q hQpos,
    coeff_natDegree, coeff_natDegree, Nat.cast_mul]
  have hlc : P.leadingCoeff * Q.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (leadingCoeff_ne_zero.mpr hQ)
  rw [show (P.natDegree : K) * P.leadingCoeff * ((Q.natDegree : K) * Q.leadingCoeff) =
      ((P.natDegree : K) * (Q.natDegree : K)) * (P.leadingCoeff * Q.leadingCoeff) by ring,
    mul_div_cancel_right₀ _ hlc]

/-- Helper: `resInf (P * Q^2) (X^2 * P' * (Q')^2) = (P.natDegree * Q.natDegree : K)`. -/
private theorem resInf_PQ2_derivs {P Q : K[X]} (hPpos : 0 < P.natDegree) (hQ : Q ≠ 0) :
    resInf (P * Q ^ 2) (X ^ 2 * P.derivative * Q.derivative ^ 2) =
      ((P.natDegree * Q.natDegree : ℕ) : K) := by
  have hP : P ≠ 0 := fun h => by rw [h, natDegree_zero] at hPpos; omega
  by_cases hQ0 : Q.natDegree = 0
  · have hQd : Q.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero hQ0, derivative_C]
    rw [hQd, zero_pow (by decide), mul_zero, resInf_zero, hQ0, mul_zero, Nat.cast_zero]
  have hQpos : 0 < Q.natDegree := Nat.pos_of_ne_zero hQ0
  have hPQ2 : P * Q ^ 2 ≠ 0 := mul_ne_zero hP (pow_ne_zero 2 hQ)
  have hP' : P.derivative.natDegree ≤ P.natDegree - 1 := natDegree_deriv_le P
  have hQ' : Q.derivative.natDegree ≤ Q.natDegree - 1 := natDegree_deriv_le Q
  have hQ'2 : (Q.derivative ^ 2).natDegree ≤ 2 * (Q.natDegree - 1) :=
    (natDegree_pow_le).trans (Nat.mul_le_mul_left 2 hQ')
  have hdegD : (P * Q ^ 2).natDegree = P.natDegree + 2 * Q.natDegree := by
    rw [natDegree_mul hP (pow_ne_zero 2 hQ), natDegree_pow]
  have hAdeg : (X ^ 2 * P.derivative * Q.derivative ^ 2).natDegree < (P * Q ^ 2).natDegree := by
    have h1 := natDegree_mul_le (p := X ^ 2) (q := P.derivative * Q.derivative ^ 2)
    have h2 := natDegree_mul_le (p := P.derivative) (q := Q.derivative ^ 2)
    rw [mul_assoc, hdegD]; rw [natDegree_X_pow] at h1; omega
  rw [resInf_of_natDegree_lt hPQ2 hAdeg, hdegD, leadingCoeff_mul, leadingCoeff_pow, mul_assoc,
    show P.natDegree + 2 * Q.natDegree - 1 = 2 + ((P.natDegree - 1) + 2 * (Q.natDegree - 1)) by omega,
    coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ 2 + ((P.natDegree - 1) + 2 * (Q.natDegree - 1))),
    Nat.add_sub_cancel_left, coeff_mul_add_of_natDegree_le hP' hQ'2,
    show Q.derivative ^ 2 = Q.derivative * Q.derivative by ring,
    show 2 * (Q.natDegree - 1) = (Q.natDegree - 1) + (Q.natDegree - 1) by omega,
    coeff_mul_add_of_natDegree_le hQ' hQ',
    coeff_derivative_pred P hPpos, coeff_derivative_pred Q hQpos,
    coeff_natDegree, coeff_natDegree, Nat.cast_mul]
  have hlc : P.leadingCoeff * Q.leadingCoeff ^ 2 ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hP) (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hQ))
  have hqsq : (Q.natDegree : K) ^ 2 = (Q.natDegree : K) := by
    rcases CharTwo.natCast_cases K Q.natDegree with h0 | h1
    · rw [h0, zero_pow (by decide)]
    · rw [h1, one_pow]
  calc
    (P.natDegree : K) * P.leadingCoeff *
        ((Q.natDegree : K) * Q.leadingCoeff * ((Q.natDegree : K) * Q.leadingCoeff)) /
        (P.leadingCoeff * Q.leadingCoeff ^ 2)
        = ((P.natDegree : K) * (Q.natDegree : K) ^ 2) * (P.leadingCoeff * Q.leadingCoeff ^ 2) /
            (P.leadingCoeff * Q.leadingCoeff ^ 2) := by ring
    _ = (P.natDegree : K) * (Q.natDegree : K) ^ 2 := mul_div_cancel_right₀ _ hlc
    _ = (P.natDegree : K) * (Q.natDegree : K) := by rw [hqsq]

/-- Helper: `resInf (P^2 * Q) (X^2 * (P')^2 * Q') = (P.natDegree * Q.natDegree : K)`. -/
private theorem resInf_P2Q_derivs {P Q : K[X]} (hPpos : 0 < P.natDegree) (hQ : Q ≠ 0) :
    resInf (P ^ 2 * Q) (X ^ 2 * P.derivative ^ 2 * Q.derivative) =
      ((P.natDegree * Q.natDegree : ℕ) : K) := by
  have hP : P ≠ 0 := fun h => by rw [h, natDegree_zero] at hPpos; omega
  by_cases hQ0 : Q.natDegree = 0
  · have hQd : Q.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero hQ0, derivative_C]
    rw [hQd, mul_zero, resInf_zero, hQ0, mul_zero, Nat.cast_zero]
  have hQpos : 0 < Q.natDegree := Nat.pos_of_ne_zero hQ0
  have hP2Q : P ^ 2 * Q ≠ 0 := mul_ne_zero (pow_ne_zero 2 hP) hQ
  have hP' : P.derivative.natDegree ≤ P.natDegree - 1 := natDegree_deriv_le P
  have hP'2 : (P.derivative ^ 2).natDegree ≤ 2 * (P.natDegree - 1) :=
    (natDegree_pow_le).trans (Nat.mul_le_mul_left 2 hP')
  have hQ' : Q.derivative.natDegree ≤ Q.natDegree - 1 := natDegree_deriv_le Q
  have hdegD : (P ^ 2 * Q).natDegree = 2 * P.natDegree + Q.natDegree := by
    rw [natDegree_mul (pow_ne_zero 2 hP) hQ, natDegree_pow]
  have hAdeg : (X ^ 2 * P.derivative ^ 2 * Q.derivative).natDegree < (P ^ 2 * Q).natDegree := by
    have h1 := natDegree_mul_le (p := X ^ 2) (q := P.derivative ^ 2 * Q.derivative)
    have h2 := natDegree_mul_le (p := P.derivative ^ 2) (q := Q.derivative)
    rw [mul_assoc, hdegD]; rw [natDegree_X_pow] at h1; omega
  rw [resInf_of_natDegree_lt hP2Q hAdeg, hdegD, leadingCoeff_mul, leadingCoeff_pow, mul_assoc,
    show 2 * P.natDegree + Q.natDegree - 1 = 2 + (2 * (P.natDegree - 1) + (Q.natDegree - 1)) by omega,
    coeff_X_pow_mul', ite_eq_left (by omega : 2 ≤ 2 + (2 * (P.natDegree - 1) + (Q.natDegree - 1))),
    Nat.add_sub_cancel_left, coeff_mul_add_of_natDegree_le hP'2 hQ',
    show P.derivative ^ 2 = P.derivative * P.derivative by ring,
    show 2 * (P.natDegree - 1) = (P.natDegree - 1) + (P.natDegree - 1) by omega,
    coeff_mul_add_of_natDegree_le hP' hP',
    coeff_derivative_pred P hPpos, coeff_derivative_pred Q hQpos,
    coeff_natDegree, coeff_natDegree, Nat.cast_mul]
  have hlc : P.leadingCoeff ^ 2 * Q.leadingCoeff ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hP)) (leadingCoeff_ne_zero.mpr hQ)
  have hpsq : (P.natDegree : K) ^ 2 = (P.natDegree : K) := by
    rcases CharTwo.natCast_cases K P.natDegree with h0 | h1
    · rw [h0, zero_pow (by decide)]
    · rw [h1, one_pow]
  calc
    (P.natDegree : K) * P.leadingCoeff * ((P.natDegree : K) * P.leadingCoeff) *
        ((Q.natDegree : K) * Q.leadingCoeff) / (P.leadingCoeff ^ 2 * Q.leadingCoeff)
        = ((P.natDegree : K) ^ 2 * (Q.natDegree : K)) * (P.leadingCoeff ^ 2 * Q.leadingCoeff) /
            (P.leadingCoeff ^ 2 * Q.leadingCoeff) := by ring
    _ = (P.natDegree : K) ^ 2 * (Q.natDegree : K) := mul_div_cancel_right₀ _ hlc
    _ = (P.natDegree : K) * (Q.natDegree : K) := by rw [hpsq]

omit [CharP K 2] in
/-- Helper: `resInf D A = 0` when `D ≠ 0` and `A.natDegree + 1 < D.natDegree`. -/
private theorem resInf_zero_of_natDegree_add_one_lt {D A : K[X]} (hD : D ≠ 0)
    (hlt : A.natDegree + 1 < D.natDegree) :
    resInf D A = 0 := by
  by_cases hA : A = 0
  · simp [hA]
  · apply resInf_eq_zero_of_degree_add_one_lt hD
    rw [degree_eq_natDegree hA, degree_eq_natDegree hD]
    exact_mod_cast hlt

/-- Explicit even/odd decomposition of `hasseNum (liftPQ P Q)`. -/
theorem hasseNum_liftPQ_eq (P Q : K[X]) :
    let E : K[X] := P.derivative ^ 3 + X * P.derivative * Q.derivative ^ 2 +
      Q * P.derivative * Q.derivative + Q ^ 2 * hasseDeriv 2 P
    let O : K[X] := P.derivative ^ 2 * Q.derivative + X * Q.derivative ^ 3 +
      Q * Q.derivative ^ 2 + Q ^ 2 * hasseDeriv 2 Q
    hasseNum (liftPQ P Q) = (X ^ 2 * O).comp (X ^ 2) + X * (X * E).comp (X ^ 2) := by
  intro E O
  rw [hasseNum, derivative_liftPQ, hasseDeriv_two_liftPQ, hasseDeriv_three_liftPQ,
    hasseDeriv_four_liftPQ]
  simp only [E, O, mul_comp, add_comp, pow_comp, X_comp]
  have h2 : ∀ z : K[X], z + z = 0 := CharTwo.add_self_eq_zero
  set p1 := P.derivative.comp (X ^ 2)
  set q0 := Q.comp (X ^ 2)
  set q1 := Q.derivative.comp (X ^ 2)
  set p2 := (hasseDeriv 2 P).comp (X ^ 2)
  set q2 := (hasseDeriv 2 Q).comp (X ^ 2)
  have hcube : (p1 + X * q1) ^ 3 =
      p1 ^ 3 + X * p1 ^ 2 * q1 + X ^ 2 * p1 * q1 ^ 2 + X ^ 3 * q1 ^ 3 := by
    have hid : (p1 + X * q1) ^ 3 =
        (p1 ^ 3 + X * p1 ^ 2 * q1 + X ^ 2 * p1 * q1 ^ 2 + X ^ 3 * q1 ^ 3) +
          (X * p1 ^ 2 * q1 + X * p1 ^ 2 * q1) +
          (X ^ 2 * p1 * q1 ^ 2 + X ^ 2 * p1 * q1 ^ 2) := by ring
    rw [hid, h2, h2, add_zero, add_zero]
  rw [hcube]
  ring

/-- Core infinity-residue evaluation for `R = liftPQ P Q` when `Q.natDegree < P.natDegree`
and `Q ≠ 0`:
`resInf (Q(t²)² * R) (hasseNum R) = (P.natDegree : K) + (P.natDegree.choose 2 : K)
  + (P.natDegree * Q.natDegree : K) + resInf (P * Q²) (X * (P')^3)`. -/
theorem resInf_hasseNum_liftPQ {P Q : K[X]} (hlt : Q.natDegree < P.natDegree) (hQ : Q ≠ 0) :
    resInf ((Q.comp (X ^ 2)) ^ 2 * liftPQ P Q) (hasseNum (liftPQ P Q)) =
      (P.natDegree : K) + (P.natDegree.choose 2 : K) +
        ((P.natDegree * Q.natDegree : ℕ) : K) +
        resInf (P * Q ^ 2) (X * P.derivative ^ 3) := by
  have hPpos : 0 < P.natDegree := by omega
  have hP : P ≠ 0 := fun h => by rw [h, natDegree_zero] at hPpos; omega
  have hR_deg : (liftPQ P Q).natDegree = 2 * P.natDegree := natDegree_liftPQ_of_lt hlt
  have hR : liftPQ P Q ≠ 0 := fun h => by rw [h, natDegree_zero] at hR_deg; omega
  set P2 := P.comp (X ^ 2)
  set Q2 := Q.comp (X ^ 2)
  set R := liftPQ P Q
  set H := hasseNum R
  have hP2 : P2 ≠ 0 := comp_X_sq_ne_zero hP
  have hQ2 : Q2 ≠ 0 := comp_X_sq_ne_zero hQ
  have hQ2_2 : Q2 ^ 2 ≠ 0 := pow_ne_zero 2 hQ2
  have hP2_3 : P2 ^ 3 ≠ 0 := pow_ne_zero 3 hP2
  set E : K[X] := P.derivative ^ 3 + X * P.derivative * Q.derivative ^ 2 +
    Q * P.derivative * Q.derivative + Q ^ 2 * hasseDeriv 2 P
  set O : K[X] := P.derivative ^ 2 * Q.derivative + X * Q.derivative ^ 3 +
    Q * Q.derivative ^ 2 + Q ^ 2 * hasseDeriv 2 Q
  have hH_eq : H = (X ^ 2 * O).comp (X ^ 2) + X * (X * E).comp (X ^ 2) :=
    hasseNum_liftPQ_eq P Q
  -- Degree bounds on `E`, `O`, and `H`.
  have hP' : P.derivative.natDegree ≤ P.natDegree - 1 := natDegree_deriv_le P
  have hQ' : Q.derivative.natDegree ≤ Q.natDegree - 1 := natDegree_deriv_le Q
  have hP2d : (hasseDeriv 2 P).natDegree ≤ P.natDegree - 2 := natDegree_hasseDeriv_le 2 P
  have hQ2d : (hasseDeriv 2 Q).natDegree ≤ Q.natDegree - 2 := natDegree_hasseDeriv_le 2 Q
  have hE_deg : E.natDegree ≤ 3 * P.natDegree - 3 := by
    have d1 : (P.derivative ^ 3).natDegree ≤ 3 * P.natDegree - 3 := by
      have := (natDegree_pow_le (p := P.derivative) (n := 3)); omega
    have d2 : (X * P.derivative * Q.derivative ^ 2).natDegree ≤ 3 * P.natDegree - 3 := by
      have h1 := natDegree_mul_le (p := X * P.derivative) (q := Q.derivative ^ 2)
      have h2 := natDegree_mul_le (p := X) (q := P.derivative)
      have h3 := natDegree_pow_le (p := Q.derivative) (n := 2)
      rw [natDegree_X] at h2
      by_cases hq0 : Q.derivative = 0
      · simp [hq0]
      · have hQpos : 1 ≤ Q.natDegree := by
          by_contra hc; have : Q.natDegree = 0 := by omega
          rw [eq_C_of_natDegree_eq_zero this, derivative_C] at hq0; exact hq0 rfl
        omega
    have d3 : (Q * P.derivative * Q.derivative).natDegree ≤ 3 * P.natDegree - 3 := by
      have h1 := natDegree_mul_le (p := Q * P.derivative) (q := Q.derivative)
      have h2 := natDegree_mul_le (p := Q) (q := P.derivative)
      by_cases hq0 : Q.derivative = 0
      · simp [hq0]
      · have hQpos : 1 ≤ Q.natDegree := by
          by_contra hc; have : Q.natDegree = 0 := by omega
          rw [eq_C_of_natDegree_eq_zero this, derivative_C] at hq0; exact hq0 rfl
        omega
    have d4 : (Q ^ 2 * hasseDeriv 2 P).natDegree ≤ 3 * P.natDegree - 3 := by
      have h1 := natDegree_mul_le (p := Q ^ 2) (q := hasseDeriv 2 P)
      have h2 := natDegree_pow_le (p := Q) (n := 2)
      by_cases hp2 : hasseDeriv 2 P = 0
      · simp [hp2]
      · have hPge2 : 2 ≤ P.natDegree := by
          by_contra hc
          exact hp2 (hasseDeriv_eq_zero_of_lt_natDegree P 2 (by omega))
        omega
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le d1 d2)) d3)) d4)
  have hO_deg : O.natDegree ≤ 3 * P.natDegree - 4 := by
    have d1 : (P.derivative ^ 2 * Q.derivative).natDegree ≤ 3 * P.natDegree - 4 := by
      have h1 := natDegree_mul_le (p := P.derivative ^ 2) (q := Q.derivative)
      have h2 := natDegree_pow_le (p := P.derivative) (n := 2)
      by_cases hq0 : Q.derivative = 0
      · simp [hq0]
      · have hQpos : 1 ≤ Q.natDegree := by
          by_contra hc; have : Q.natDegree = 0 := by omega
          rw [eq_C_of_natDegree_eq_zero this, derivative_C] at hq0; exact hq0 rfl
        omega
    have d2 : (X * Q.derivative ^ 3).natDegree ≤ 3 * P.natDegree - 4 := by
      have h1 := natDegree_mul_le (p := X) (q := Q.derivative ^ 3)
      have h2 := natDegree_pow_le (p := Q.derivative) (n := 3)
      rw [natDegree_X] at h1
      by_cases hq0 : Q.derivative = 0
      · simp [hq0]
      · have hQpos : 1 ≤ Q.natDegree := by
          by_contra hc; have : Q.natDegree = 0 := by omega
          rw [eq_C_of_natDegree_eq_zero this, derivative_C] at hq0; exact hq0 rfl
        omega
    have d3 : (Q * Q.derivative ^ 2).natDegree ≤ 3 * P.natDegree - 4 := by
      have h1 := natDegree_mul_le (p := Q) (q := Q.derivative ^ 2)
      have h2 := natDegree_pow_le (p := Q.derivative) (n := 2)
      by_cases hq0 : Q.derivative = 0
      · simp [hq0]
      · have hQpos : 1 ≤ Q.natDegree := by
          by_contra hc; have : Q.natDegree = 0 := by omega
          rw [eq_C_of_natDegree_eq_zero this, derivative_C] at hq0; exact hq0 rfl
        omega
    have d4 : (Q ^ 2 * hasseDeriv 2 Q).natDegree ≤ 3 * P.natDegree - 4 := by
      have h1 := natDegree_mul_le (p := Q ^ 2) (q := hasseDeriv 2 Q)
      have h2 := natDegree_pow_le (p := Q) (n := 2)
      by_cases hq2 : hasseDeriv 2 Q = 0
      · simp [hq2]
      · have hQge2 : 2 ≤ Q.natDegree := by
          by_contra hc
          exact hq2 (hasseDeriv_eq_zero_of_lt_natDegree Q 2 (by omega))
        omega
    exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le ((natDegree_add_le _ _).trans (max_le d1 d2)) d3)) d4)
  have hH_deg : H.natDegree ≤ 6 * P.natDegree - 3 := by
    rw [hH_eq]
    have h1 : ((X ^ 2 * O).comp (X ^ 2)).natDegree ≤ 6 * P.natDegree - 3 := by
      rw [natDegree_comp_X_sq]
      by_cases hO0 : O = 0
      · simp [hO0]
      · have hPge2 : 2 ≤ P.natDegree := by
          by_contra hc
          have hP1 : P.natDegree = 1 := by omega
          have hQ0 : Q.natDegree = 0 := by omega
          have hQd0 : Q.derivative = 0 := by rw [eq_C_of_natDegree_eq_zero hQ0, derivative_C]
          have hQ2d0 : hasseDeriv 2 Q = 0 := hasseDeriv_eq_zero_of_lt_natDegree Q 2 (by omega)
          exact hO0 (by simp [O, hQd0, hQ2d0])
        have hm := natDegree_mul_le (p := X ^ 2) (q := O)
        rw [natDegree_X_pow] at hm; omega
    have h2 : (X * (X * E).comp (X ^ 2)).natDegree ≤ 6 * P.natDegree - 3 := by
      by_cases hE0 : E = 0
      · simp [hE0]
      · have hXE : X * E ≠ 0 := mul_ne_zero X_ne_zero hE0
        rw [natDegree_X_mul (comp_X_sq_ne_zero hXE), natDegree_comp_X_sq,
          natDegree_X_mul hE0]
        omega
    exact (natDegree_add_le _ _).trans (max_le h1 h2)
  -- Finite 3-term expansion: `H / (Q2^2 * R) = H / (Q2^2 * P2) + X*H / (Q2*P2^2) + X^2*H / P2^3 + X^3*Q2*H / (P2^3*R)`.
  have h3term :
      resInf (Q2 ^ 2 * R) H =
        resInf (Q2 ^ 2 * P2) H +
        resInf (Q2 * P2 ^ 2) (X * H) +
        resInf (P2 ^ 3) (X ^ 2 * H) +
        resInf (P2 ^ 3 * R) (X ^ 3 * Q2 * H) := by
    have hpoly : P2 ^ 3 * H =
        H * (P2 ^ 2 * R) + (X * H) * (Q2 * P2 * R) + (X ^ 2 * H) * (Q2 ^ 2 * R) +
          (X ^ 3 * Q2 * H) * Q2 ^ 2 := by
      have hid : P2 ^ 3 = (P2 ^ 2 + X * Q2 * P2 + X ^ 2 * Q2 ^ 2) * R + X ^ 3 * Q2 ^ 3 := by
        have h2 : ∀ z : K[X], z + z = 0 := CharTwo.add_self_eq_zero
        have hexp : (P2 ^ 2 + X * Q2 * P2 + X ^ 2 * Q2 ^ 2) * (P2 + X * Q2) + X ^ 3 * Q2 ^ 3 =
            P2 ^ 3 + (X * P2 ^ 2 * Q2 + X * P2 ^ 2 * Q2) +
              (X ^ 2 * P2 * Q2 ^ 2 + X ^ 2 * P2 * Q2 ^ 2) +
              (X ^ 3 * Q2 ^ 3 + X ^ 3 * Q2 ^ 3) := by ring
        change P2 ^ 3 = (P2 ^ 2 + X * Q2 * P2 + X ^ 2 * Q2 ^ 2) * (P2 + X * Q2) + X ^ 3 * Q2 ^ 3
        rw [hexp, h2, h2, h2]; simp
      calc
        P2 ^ 3 * H = ((P2 ^ 2 + X * Q2 * P2 + X ^ 2 * Q2 ^ 2) * R + X ^ 3 * Q2 ^ 3) * H := by
              rw [← hid]
        _ = H * (P2 ^ 2 * R) + (X * H) * (Q2 * P2 * R) + (X ^ 2 * H) * (Q2 ^ 2 * R) +
              (X ^ 3 * Q2 * H) * Q2 ^ 2 := by ring
    have hden_ne : P2 ^ 3 * (Q2 ^ 2 * R) ≠ 0 := mul_ne_zero hP2_3 (mul_ne_zero hQ2_2 hR)
    calc
      resInf (Q2 ^ 2 * R) H
          = resInf (P2 ^ 3 * (Q2 ^ 2 * R)) (P2 ^ 3 * H) :=
            (resInf_mul_left_cancel (mul_ne_zero hQ2_2 hR) hP2_3 H).symm
      _ = resInf (P2 ^ 3 * (Q2 ^ 2 * R))
            (H * (P2 ^ 2 * R) + (X * H) * (Q2 * P2 * R) +
              (X ^ 2 * H) * (Q2 ^ 2 * R) + (X ^ 3 * Q2 * H) * Q2 ^ 2) := by rw [hpoly]
      _ = resInf (P2 ^ 3 * (Q2 ^ 2 * R)) (H * (P2 ^ 2 * R)) +
          resInf (P2 ^ 3 * (Q2 ^ 2 * R)) ((X * H) * (Q2 * P2 * R)) +
          resInf (P2 ^ 3 * (Q2 ^ 2 * R)) ((X ^ 2 * H) * (Q2 ^ 2 * R)) +
          resInf (P2 ^ 3 * (Q2 ^ 2 * R)) ((X ^ 3 * Q2 * H) * Q2 ^ 2) := by
            rw [resInf_add hden_ne, resInf_add hden_ne, resInf_add hden_ne]
      _ = resInf (Q2 ^ 2 * P2) H +
          resInf (Q2 * P2 ^ 2) (X * H) +
          resInf (P2 ^ 3) (X ^ 2 * H) +
          resInf (P2 ^ 3 * R) (X ^ 3 * Q2 * H) := by
            have c1 : P2 ^ 3 * (Q2 ^ 2 * R) = (Q2 ^ 2 * P2) * (P2 ^ 2 * R) := by ring
            have c2 : P2 ^ 3 * (Q2 ^ 2 * R) = (Q2 * P2 ^ 2) * (Q2 * P2 * R) := by ring
            have c3 : P2 ^ 3 * (Q2 ^ 2 * R) = P2 ^ 3 * (Q2 ^ 2 * R) := rfl
            have c4 : P2 ^ 3 * (Q2 ^ 2 * R) = (P2 ^ 3 * R) * Q2 ^ 2 := by ring
            rw [c1, resInf_mul_right_cancel (mul_ne_zero hQ2_2 hP2) (mul_ne_zero (pow_ne_zero 2 hP2) hR),
              ← c1, c2, resInf_mul_right_cancel (mul_ne_zero hQ2 (pow_ne_zero 2 hP2))
                (mul_ne_zero (mul_ne_zero hQ2 hP2) hR),
              ← c2, resInf_mul_right_cancel hP2_3 (mul_ne_zero hQ2_2 hR),
              c4, resInf_mul_right_cancel (mul_ne_zero hP2_3 hR) hQ2_2]
  -- Term 4 vanishes by degree bound `6*p + 2*q + 1 < 8*p`.
  have hterm4 : resInf (P2 ^ 3 * R) (X ^ 3 * Q2 * H) = 0 := by
    apply resInf_zero_of_natDegree_add_one_lt (mul_ne_zero hP2_3 hR)
    have hD : (P2 ^ 3 * R).natDegree = 8 * P.natDegree := by
      rw [natDegree_mul hP2_3 hR, natDegree_pow, natDegree_comp_X_sq, hR_deg]; omega
    have hN : (X ^ 3 * Q2 * H).natDegree ≤ 6 * P.natDegree + 2 * Q.natDegree := by
      have h1 := natDegree_mul_le (p := X ^ 3 * Q2) (q := H)
      have h2 := natDegree_mul_le (p := X ^ 3) (q := Q2)
      rw [natDegree_X_pow, natDegree_comp_X_sq] at h2
      omega
    omega
  -- Term 1: `resInf (Q2^2 * P2) H = resInf (P * Q^2) (X * E)`.
  have hterm1 : resInf (Q2 ^ 2 * P2) H =
      resInf (P * Q ^ 2) (X * P.derivative ^ 3) +
        ((P.natDegree * Q.natDegree : ℕ) : K) +
        ((P.natDegree * Q.natDegree : ℕ) : K) +
        (P.natDegree.choose 2 : K) := by
    have hden : Q2 ^ 2 * P2 = (P * Q ^ 2).comp (X ^ 2) := by
      simp [P2, Q2, mul_comp, pow_comp, mul_comm]
    rw [hden, hH_eq, resInf_comp_X_sq]
    have hPQ2 : P * Q ^ 2 ≠ 0 := mul_ne_zero hP (pow_ne_zero 2 hQ)
    have hexp : X * E =
        X * P.derivative ^ 3 + X ^ 2 * P.derivative * Q.derivative ^ 2 +
          (X * P.derivative * Q.derivative) * Q + (X * hasseDeriv 2 P) * Q ^ 2 := by
      dsimp only [E]; ring
    rw [hexp, resInf_add hPQ2, resInf_add hPQ2, resInf_add hPQ2,
      resInf_PQ2_derivs hPpos hQ,
      show P * Q ^ 2 = (P * Q) * Q by ring,
      resInf_mul_right_cancel (mul_ne_zero hP hQ) hQ,
      resInf_PQ_derivs hPpos hQ,
      show (P * Q) * Q = P * Q ^ 2 by ring,
      resInf_mul_right_cancel hP (pow_ne_zero 2 hQ),
      resInf_P_hasseDeriv_two hPpos]
  -- Term 2: `resInf (Q2 * P2^2) (X * H) = resInf (P^2 * Q) (X^2 * O) = (P.natDegree * Q.natDegree : K)`.
  have hterm2 : resInf (Q2 * P2 ^ 2) (X * H) = ((P.natDegree * Q.natDegree : ℕ) : K) := by
    have hden : Q2 * P2 ^ 2 = (P ^ 2 * Q).comp (X ^ 2) := by
      simp [P2, Q2, mul_comp, pow_comp, mul_comm]
    have hnum : X * H = (X ^ 2 * E).comp (X ^ 2) + X * (X ^ 2 * O).comp (X ^ 2) := by
      rw [hH_eq]
      simp only [mul_comp, pow_comp, X_comp]
      ring
    rw [hden, hnum, resInf_comp_X_sq]
    have hP2Q : P ^ 2 * Q ≠ 0 := mul_ne_zero (pow_ne_zero 2 hP) hQ
    have hDdeg : (P ^ 2 * Q).natDegree = 2 * P.natDegree + Q.natDegree := by
      rw [natDegree_mul (pow_ne_zero 2 hP) hQ, natDegree_pow]
    have hexp : X ^ 2 * O =
        X ^ 2 * P.derivative ^ 2 * Q.derivative +
          (X ^ 3 * Q.derivative ^ 3 + X ^ 2 * Q * Q.derivative ^ 2 + X ^ 2 * Q ^ 2 * hasseDeriv 2 Q) := by
      dsimp only [O]; ring
    rw [hexp, resInf_add hP2Q, resInf_P2Q_derivs hPpos hQ]
    have htail0 : resInf (P ^ 2 * Q)
        (X ^ 3 * Q.derivative ^ 3 + X ^ 2 * Q * Q.derivative ^ 2 + X ^ 2 * Q ^ 2 * hasseDeriv 2 Q) = 0 := by
      apply resInf_zero_of_natDegree_add_one_lt hP2Q
      have d1 : (X ^ 3 * Q.derivative ^ 3).natDegree ≤ 3 * Q.natDegree := by
        by_cases hq0 : Q.derivative = 0
        · simp [hq0]
        · have h1 := natDegree_mul_le (p := X ^ 3) (q := Q.derivative ^ 3)
          have h2 := natDegree_pow_le (p := Q.derivative) (n := 3)
          rw [natDegree_X_pow] at h1
          have hQpos : 1 ≤ Q.natDegree := by
            by_contra hc; have : Q.natDegree = 0 := by omega
            rw [eq_C_of_natDegree_eq_zero this, derivative_C] at hq0; exact hq0 rfl
          omega
      have d2 : (X ^ 2 * Q * Q.derivative ^ 2).natDegree ≤ 3 * Q.natDegree := by
        by_cases hq0 : Q.derivative = 0
        · simp [hq0]
        · have h1 := natDegree_mul_le (p := X ^ 2 * Q) (q := Q.derivative ^ 2)
          have h2 := natDegree_mul_le (p := X ^ 2) (q := Q)
          have h3 := natDegree_pow_le (p := Q.derivative) (n := 2)
          rw [natDegree_X_pow] at h2
          have hQpos : 1 ≤ Q.natDegree := by
            by_contra hc; have : Q.natDegree = 0 := by omega
            rw [eq_C_of_natDegree_eq_zero this, derivative_C] at hq0; exact hq0 rfl
          omega
      have d3 : (X ^ 2 * Q ^ 2 * hasseDeriv 2 Q).natDegree ≤ 3 * Q.natDegree := by
        by_cases hq2 : hasseDeriv 2 Q = 0
        · simp [hq2]
        · have h1 := natDegree_mul_le (p := X ^ 2 * Q ^ 2) (q := hasseDeriv 2 Q)
          have h2 := natDegree_mul_le (p := X ^ 2) (q := Q ^ 2)
          have h3 := natDegree_pow_le (p := Q) (n := 2)
          rw [natDegree_X_pow] at h2
          have hQge2 : 2 ≤ Q.natDegree := by
            by_contra hc; exact hq2 (hasseDeriv_eq_zero_of_lt_natDegree Q 2 (by omega))
          omega
      have htot := (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le d1 d2)) d3)
      rw [hDdeg]; omega
    rw [htail0, add_zero]
  -- Term 3: `resInf (P2^3) (X^2 * H) = resInf (P^3) (X^2 * E) = (P.natDegree : K)`.
  have hterm3 : resInf (P2 ^ 3) (X ^ 2 * H) = (P.natDegree : K) := by
    have hden : P2 ^ 3 = (P ^ 3).comp (X ^ 2) := by simp [P2, pow_comp]
    have hnum : X ^ 2 * H = (X ^ 3 * O).comp (X ^ 2) + X * (X ^ 2 * E).comp (X ^ 2) := by
      rw [hH_eq]
      simp only [mul_comp, pow_comp, X_comp]
      ring
    rw [hden, hnum, resInf_comp_X_sq]
    have hP3 : P ^ 3 ≠ 0 := pow_ne_zero 3 hP
    have hDdeg : (P ^ 3).natDegree = 3 * P.natDegree := natDegree_pow P 3
    have hexp : X ^ 2 * E =
        X ^ 2 * P.derivative ^ 3 +
          (X ^ 3 * P.derivative * Q.derivative ^ 2 + X ^ 2 * Q * P.derivative * Q.derivative +
            X ^ 2 * Q ^ 2 * hasseDeriv 2 P) := by
      dsimp only [E]; ring
    rw [hexp, resInf_add hP3, resInf_P_cube_deriv_cube hPpos]
    have htail0 : resInf (P ^ 3)
        (X ^ 3 * P.derivative * Q.derivative ^ 2 + X ^ 2 * Q * P.derivative * Q.derivative +
          X ^ 2 * Q ^ 2 * hasseDeriv 2 P) = 0 := by
      apply resInf_zero_of_natDegree_add_one_lt hP3
      have d1 : (X ^ 3 * P.derivative * Q.derivative ^ 2).natDegree ≤ P.natDegree + 2 * Q.natDegree := by
        by_cases hq0 : Q.derivative = 0
        · simp [hq0]
        · have h1 := natDegree_mul_le (p := X ^ 3 * P.derivative) (q := Q.derivative ^ 2)
          have h2 := natDegree_mul_le (p := X ^ 3) (q := P.derivative)
          have h3 := natDegree_pow_le (p := Q.derivative) (n := 2)
          rw [natDegree_X_pow] at h2
          have hQpos : 1 ≤ Q.natDegree := by
            by_contra hc; have : Q.natDegree = 0 := by omega
            rw [eq_C_of_natDegree_eq_zero this, derivative_C] at hq0; exact hq0 rfl
          omega
      have d2 : (X ^ 2 * Q * P.derivative * Q.derivative).natDegree ≤ P.natDegree + 2 * Q.natDegree := by
        by_cases hq0 : Q.derivative = 0
        · simp [hq0]
        · have h1 := natDegree_mul_le (p := X ^ 2 * Q * P.derivative) (q := Q.derivative)
          have h2 := natDegree_mul_le (p := X ^ 2 * Q) (q := P.derivative)
          have h3 := natDegree_mul_le (p := X ^ 2) (q := Q)
          rw [natDegree_X_pow] at h3
          have hQpos : 1 ≤ Q.natDegree := by
            by_contra hc; have : Q.natDegree = 0 := by omega
            rw [eq_C_of_natDegree_eq_zero this, derivative_C] at hq0; exact hq0 rfl
          omega
      have d3 : (X ^ 2 * Q ^ 2 * hasseDeriv 2 P).natDegree ≤ P.natDegree + 2 * Q.natDegree := by
        by_cases hp2 : hasseDeriv 2 P = 0
        · simp [hp2]
        · have h1 := natDegree_mul_le (p := X ^ 2 * Q ^ 2) (q := hasseDeriv 2 P)
          have h2 := natDegree_mul_le (p := X ^ 2) (q := Q ^ 2)
          have h3 := natDegree_pow_le (p := Q) (n := 2)
          rw [natDegree_X_pow] at h2
          have hPge2 : 2 ≤ P.natDegree := by
            by_contra hc; exact hp2 (hasseDeriv_eq_zero_of_lt_natDegree P 2 (by omega))
          omega
      have htot := (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le d1 d2)) d3)
      rw [hDdeg]; omega
    rw [htail0, add_zero]
  rw [h3term, hterm1, hterm2, hterm3, hterm4, add_zero]
  have h2 : ∀ z : K, z + z = 0 := CharTwo.add_self_eq_zero
  set pq : K := ((P.natDegree * Q.natDegree : ℕ) : K)
  calc
    resInf (P * Q ^ 2) (X * P.derivative ^ 3) + pq + pq + (P.natDegree.choose 2 : K) + pq +
        (P.natDegree : K)
        = (P.natDegree : K) + (P.natDegree.choose 2 : K) + pq +
            resInf (P * Q ^ 2) (X * P.derivative ^ 3) + (pq + pq) := by ring
    _ = (P.natDegree : K) + (P.natDegree.choose 2 : K) + pq +
            resInf (P * Q ^ 2) (X * P.derivative ^ 3) := by rw [h2, add_zero]

/-- **Exact Berlekamp formula for `R(t) = P(t²) + t Q(t²)` (`berlekamp_PQ_exact`):**
When `Q.natDegree < P.natDegree` and `IsCoprime P Q`, the Berlekamp invariant of `R = liftPQ P Q`
in an algebraically closed extension `L` equals (with no top-coefficient truncation):
`((P.natDegree.choose 2 + P.natDegree * Q.natDegree : ℕ) : K)
  + resInf (P * Q ^ 2) (X * P.derivative ^ 3) + finiteBoundaryTerm P Q`. -/
theorem berlekamp_PQ_exact {L : Type} [Field L] [CharP L 2] [Algebra K L] [IsAlgClosed L]
    {P Q : K[X]} (hlt : Q.natDegree < P.natDegree) (hcop : IsCoprime P Q)
    {l : List L} (hl : (↑l : Multiset L) = (liftPQ P Q).aroots L) :
    CP20.Roots.berlekamp l =
      algebraMap K L (((P.natDegree.choose 2 + P.natDegree * Q.natDegree : ℕ) : K) +
        resInf (P * Q ^ 2) (X * P.derivative ^ 3) +
        finiteBoundaryTerm P Q) := by
  have hQ : Q ≠ 0 := by
    intro h0
    have hunit : IsUnit P := isCoprime_zero_right.mp (h0 ▸ hcop)
    have hP0 := natDegree_eq_zero_of_isUnit hunit
    omega
  obtain ⟨U, V, hbez⟩ := exists_bezout_liftPQ hcop
  have hsep : (liftPQ P Q).Separable := separable_liftPQ hcop
  have hbez' : U * liftPQ P Q + V * (liftPQ P Q).derivative ^ 2 = 1 := by
    rwa [derivative_liftPQ]
  rw [berlekamp_hasse_residue_base hsep hl hbez']
  congr 1
  rw [natDegree_liftPQ_of_lt hlt, derivative_liftPQ, resInf_hasseNum_liftPQ hlt hQ,
    ← finiteBoundaryTerm_eq_resInf hcop hbez,
    natCast_eq_of_mod_two_eq (choose_two_mul_two_mod_two P.natDegree), Nat.cast_add]
  have h2 : (P.natDegree : K) + (P.natDegree : K) = 0 := CharTwo.add_self_eq_zero _
  calc
    (P.natDegree : K) +
        ((P.natDegree : K) + (P.natDegree.choose 2 : K) +
          ((P.natDegree * Q.natDegree : ℕ) : K) +
          resInf (P * Q ^ 2) (X * P.derivative ^ 3)) +
        finiteBoundaryTerm P Q
        = ((P.natDegree : K) + (P.natDegree : K)) +
            (((P.natDegree.choose 2 : K) + ((P.natDegree * Q.natDegree : ℕ) : K)) +
              resInf (P * Q ^ 2) (X * P.derivative ^ 3) +
              finiteBoundaryTerm P Q) := by ring
    _ = ((P.natDegree.choose 2 : K) + ((P.natDegree * Q.natDegree : ℕ) : K)) +
          resInf (P * Q ^ 2) (X * P.derivative ^ 3) +
          finiteBoundaryTerm P Q := by rw [h2, zero_add]

end CharTwoHassePQ

end Layer2LiftPQ

/-! ### Layer 3: Multiplicative Reduction `A₁ * Y = P² + X V₁²` and Exact Sign Law -/

section Layer3ExactSignLaw

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- Every nonzero polynomial `A₀ : K[X]` over a finite field of characteristic 2 factors as
`A₀ = A₁ * E ^ 2` with `A₁` monic and squarefree and `E ≠ 0`. -/
theorem exists_monic_squarefree_mul_sq {A₀ : K[X]} (hA₀ : A₀ ≠ 0) :
    ∃ A₁ E : K[X], A₁.Monic ∧ Squarefree A₁ ∧ E ≠ 0 ∧ A₀ = A₁ * E ^ 2 := by
  generalize hn : A₀.natDegree = n
  induction n using Nat.strong_induction_on generalizing A₀ with
  | h n ih =>
    by_cases hsq : Squarefree A₀
    · obtain ⟨d, hd⟩ := (PerfectRing.bijective_frobenius (R := K) (p := 2)).2 A₀.leadingCoeff
      change d ^ 2 = A₀.leadingCoeff at hd
      have hd0 : d ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by decide)] at hd
        exact leadingCoeff_ne_zero.mpr hA₀ hd.symm
      refine ⟨C (d ^ 2)⁻¹ * A₀, C d, ?_, ?_, C_ne_zero.mpr hd0, ?_⟩
      · rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hd, inv_mul_cancel₀ (pow_ne_zero 2 hd0)]
      · have hassoc : Associated A₀ (C (d ^ 2)⁻¹ * A₀) := by
          refine ⟨(Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hd0)))).unit, ?_⟩
          simp [mul_comm]
        exact hassoc.squarefree_iff.mp hsq
      · rw [← map_pow, mul_comm (C (d ^ 2)⁻¹) A₀, mul_assoc, ← C_mul,
          inv_mul_cancel₀ (pow_ne_zero 2 hd0), C_1, mul_one]
    · rw [Squarefree] at hsq
      push Not at hsq
      obtain ⟨r, hr_dvd, hr_nu⟩ := hsq
      obtain ⟨A₀', hA₀'⟩ := hr_dvd
      have hr0 : r ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_mul] at hA₀'
        exact hA₀ hA₀'
      have hA₀'0 : A₀' ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hA₀'
        exact hA₀ hA₀'
      have hr_deg : 1 ≤ r.natDegree := by
        by_contra hlt
        have h0 : r.natDegree = 0 := by omega
        have hc0 : r.coeff 0 ≠ 0 := by
          intro hc; apply hr0; rw [eq_C_of_natDegree_eq_zero h0, hc, map_zero]
        apply hr_nu
        rw [eq_C_of_natDegree_eq_zero h0]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
      have hlt_deg : A₀'.natDegree < n := by
        rw [← hn, hA₀', natDegree_mul (mul_ne_zero hr0 hr0) hA₀'0, natDegree_mul hr0 hr0]
        omega
      obtain ⟨A₁, E', hmon, hsq₁, hE', hfac⟩ := ih A₀'.natDegree hlt_deg hA₀'0 rfl
      refine ⟨A₁, r * E', hmon, hsq₁, mul_ne_zero hr0 hE', ?_⟩
      rw [hA₀', hfac]
      ring

omit [Fintype K] in
/-- Action of coefficientwise Frobenius on `P.comp (X ^ 2)` in characteristic 2:
`(P.comp (X ^ 2)).map (frobenius K 2) = P ^ 2`. -/
theorem map_frobenius_comp_X_sq (P : K[X]) :
    (P.comp (X ^ 2)).map (frobenius K 2) = P ^ 2 := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [add_comp, Polynomial.map_add, ihp, ihq, CharTwo.add_sq]
  | monomial n a =>
    rw [monomial_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_pow,
      Polynomial.map_X, frobenius_def, ← C_mul_X_pow_eq_monomial, mul_pow, ← C_pow,
      ← pow_mul, ← pow_mul, mul_comm 2 n]

omit [Fintype K] in
/-- Frobenius image of `liftPQ P Q` is `P ^ 2 + X * Q ^ 2`. -/
theorem map_frobenius_liftPQ (P Q : K[X]) :
    (liftPQ P Q).map (frobenius K 2) = P ^ 2 + X * Q ^ 2 := by
  rw [liftPQ, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_X,
    map_frobenius_comp_X_sq, map_frobenius_comp_X_sq]

/-- Coefficientwise Frobenius ring automorphism on `K[X]` over a finite field of char 2. -/
private def frobeniusPolyEquiv : K[X] ≃+* K[X] :=
  let fe : K ≃+* K := RingEquiv.ofBijective (frobenius K 2)
    (PerfectRing.bijective_frobenius (R := K) (p := 2))
  { toFun := Polynomial.map (frobenius K 2)
    invFun := Polynomial.map fe.symm.toRingHom
    left_inv := fun P => by
      rw [Polynomial.map_map]
      have hcomp : fe.symm.toRingHom.comp (frobenius K 2) = RingHom.id K := by
        ext x; exact fe.symm_apply_apply x
      rw [hcomp, Polynomial.map_id]
    right_inv := fun P => by
      rw [Polynomial.map_map]
      have hcomp : (frobenius K 2).comp fe.symm.toRingHom = RingHom.id K := by
        ext x; exact fe.apply_symm_apply x
      rw [hcomp, Polynomial.map_id]
    map_mul' := fun P Q => Polynomial.map_mul (frobenius K 2)
    map_add' := fun P Q => Polynomial.map_add (frobenius K 2) }

private theorem frobeniusPolyEquiv_apply (R : K[X]) :
    frobeniusPolyEquiv R = R.map (frobenius K 2) := rfl

omit [Fintype K] [CharP K 2] in
/-- Any ring automorphism of `K[X]` preserves `Squarefree`. -/
private theorem squarefree_ringEquiv (e : K[X] ≃+* K[X]) (R : K[X]) :
    Squarefree (e R) ↔ Squarefree R := by
  have fwd : ∀ (f : K[X] ≃+* K[X]) (P : K[X]), Squarefree P → Squarefree (f P) := by
    intro f P hP r hr
    obtain ⟨q, hq⟩ := hr
    have h1 : f.symm r * f.symm r ∣ P := by
      refine ⟨f.symm q, ?_⟩
      apply f.injective
      rw [map_mul, map_mul, f.apply_symm_apply, f.apply_symm_apply]
      exact hq
    have hu : IsUnit (f.symm r) := hP (f.symm r) h1
    simpa [f.apply_symm_apply] using hu.map f.toRingHom
  exact ⟨fun h => by simpa using fwd e.symm (e R) h, fwd e R⟩

omit [Fintype K] [CharP K 2] in
/-- Any ring automorphism of `K[X]` preserves the number of irreducible factors. -/
private theorem card_normalizedFactors_ringEquiv (e : K[X] ≃+* K[X]) (R : K[X]) :
    (normalizedFactors (e R)).card = (normalizedFactors R).card := by
  induction R using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ u hu =>
    have heu : IsUnit (e u) := hu.map e.toRingHom
    rw [(associated_one_iff_isUnit.mpr hu).normalizedFactors_eq,
      (associated_one_iff_isUnit.mpr heu).normalizedFactors_eq]
  | h₃ p q hp hq ih =>
    have hep : e p ≠ 0 := fun h => hp (e.injective (by simpa using h))
    have heq_prime : Prime (e q) := (MulEquiv.prime_iff e.toMulEquiv).mpr hq
    have heq_irr : Irreducible (e q) := heq_prime.irreducible
    rw [map_mul, normalizedFactors_mul heq_prime.ne_zero hep,
      normalizedFactors_mul hq.ne_zero hp, Multiset.card_add, Multiset.card_add,
      normalizedFactors_irreducible heq_irr, normalizedFactors_irreducible hq.irreducible,
      Multiset.card_singleton, Multiset.card_singleton, ih]

/-- Coefficientwise Frobenius preserves `CP20.mobius` over a finite field of char 2. -/
theorem mobius_map_frobenius (R : K[X]) :
    CP20.mobius (R.map (frobenius K 2)) = CP20.mobius R := by
  rw [← frobeniusPolyEquiv_apply, CP20.mobius, CP20.mobius,
    squarefree_ringEquiv frobeniusPolyEquiv R,
    card_normalizedFactors_ringEquiv frobeniusPolyEquiv R]

/-- **Exact Möbius sign law for `liftPQ P Q = P(t²) + t Q(t²)`:**
whenever `Q.natDegree < P.natDegree` and `IsCoprime P Q`,
`μ(liftPQ P Q) = ψ((P.natDegree.choose 2 + P.natDegree * Q.natDegree : K)
  + resInf (P * Q²) (X * (P')³) + finiteBoundaryTerm P Q)`. -/
theorem mobius_liftPQ_eq_psi {P Q : K[X]} (hlt : Q.natDegree < P.natDegree) (hcop : IsCoprime P Q) :
    CP20.mobius (liftPQ P Q) =
      psi (((P.natDegree.choose 2 + P.natDegree * Q.natDegree : ℕ) : K) +
        resInf (P * Q ^ 2) (X * P.derivative ^ 3) +
        finiteBoundaryTerm P Q) := by
  let L := AlgebraicClosure K
  have hsep : (liftPQ P Q).Separable := separable_liftPQ hcop
  obtain ⟨l, hl, _, has⟩ := CP20.Roots.sign_order_separable L hsep
  have hberl := berlekamp_PQ_exact hlt hcop hl.roots
  set b : K := ((P.natDegree.choose 2 + P.natDegree * Q.natDegree : ℕ) : K) +
    resInf (P * Q ^ 2) (X * P.derivative ^ 3) + finiteBoundaryTerm P Q
  have hs_as : CP20.Roots.orient l ^ 2 + CP20.Roots.orient l = algebraMap K L b :=
    has.trans hberl
  have hiter : CP20.Roots.fr K L (CP20.Roots.orient l) + CP20.Roots.orient l =
      ((absTrace b).val : L) := by
    rw [CP20.Roots.fr_apply, card_eq_two_pow_finrank K, artin_schreier_iter_sum]
    calc
      ∑ i ∈ Finset.range (finrankTwo K), (CP20.Roots.orient l ^ 2 + CP20.Roots.orient l) ^ (2 ^ i)
          = ∑ i ∈ Finset.range (finrankTwo K), algebraMap K L (b ^ (2 ^ i)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [hs_as, map_pow]
      _ = algebraMap K L (∑ i ∈ Finset.range (finrankTwo K), b ^ (2 ^ i)) := (map_sum _ _ _).symm
      _ = algebraMap K L ((absTrace b).val : K) := by rw [← absTrace_cast_eq_sum_pow]
      _ = ((absTrace b).val : L) := map_natCast _ _
  have hdeg_even : ((liftPQ P Q).natDegree : L) = 0 := by
    rw [natDegree_liftPQ_of_lt hlt, Nat.cast_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul]
  have hcast : ((normalizedFactors (liftPQ P Q)).card : L) = ((absTrace b).val : L) := by
    have hsign := hl.sign
    rw [hiter, hdeg_even, zero_add] at hsign
    exact hsign.symm
  have hmod : (normalizedFactors (liftPQ P Q)).card ≡ (absTrace b).val [MOD 2] :=
    (CharP.natCast_eq_natCast L 2).mp hcast
  rw [CP20.mobius, ite_eq_left hsep.squarefree, psi,
    neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (absTrace b).val]
  exact congrArg (fun a : ℕ => (-1 : ℤ) ^ a) hmod

/-- **Exact Möbius sign law for `P² + X Q²`:**
whenever `Q.natDegree < P.natDegree` and `IsCoprime P Q`,
`μ(P² + X Q²) = ψ((P.natDegree.choose 2 + P.natDegree * Q.natDegree : K)
  + resInf (P * Q²) (X * (P')³) + finiteBoundaryTerm P Q)`. -/
theorem mobius_sq_add_X_mul_sq_eq_psi {P Q : K[X]}
    (hlt : Q.natDegree < P.natDegree) (hcop : IsCoprime P Q) :
    CP20.mobius (P ^ 2 + X * Q ^ 2) =
      psi (((P.natDegree.choose 2 + P.natDegree * Q.natDegree : ℕ) : K) +
        resInf (P * Q ^ 2) (X * P.derivative ^ 3) +
        finiteBoundaryTerm P Q) := by
  rw [← map_frobenius_liftPQ, mobius_map_frobenius, mobius_liftPQ_eq_psi hlt hcop]

omit [Fintype K] in
/-- Algebraic reduction `A₁ * (A₀ * F² + B₀) = (M * F + U₁)² + X * V₁²` in char 2. -/
theorem mul_quad_eq_sq_add_X_mul_sq {A₀ B₀ A₁ E U₁ V₁ F : K[X]}
    (hA₀ : A₀ = A₁ * E ^ 2) (hA₁B₀ : A₁ * B₀ = U₁ ^ 2 + X * V₁ ^ 2) :
    A₁ * (A₀ * F ^ 2 + B₀) = (A₁ * E * F + U₁) ^ 2 + X * V₁ ^ 2 := by
  rw [CharTwo.add_sq, hA₀, mul_add, hA₁B₀]
  ring

/-- Squarefreeness of `A₁ * (A₀ * F² + B₀)` from `IsCoprime (M * F + U₁) V₁`. -/
theorem squarefree_mul_quad_of_isCoprime {A₀ B₀ A₁ E U₁ V₁ F : K[X]}
    (hA₀ : A₀ = A₁ * E ^ 2) (hA₁B₀ : A₁ * B₀ = U₁ ^ 2 + X * V₁ ^ 2)
    (hcop : IsCoprime (A₁ * E * F + U₁) V₁) :
    Squarefree (A₁ * (A₀ * F ^ 2 + B₀)) := by
  rw [mul_quad_eq_sq_add_X_mul_sq hA₀ hA₁B₀, ← map_frobenius_liftPQ, ← frobeniusPolyEquiv_apply]
  exact (squarefree_ringEquiv frobeniusPolyEquiv (liftPQ (A₁ * E * F + U₁) V₁)).mpr
    (separable_liftPQ hcop).squarefree

/-- **Exact single-polynomial Möbius formula for general inseparable quadratics `Y = A₀ F² + B₀`:**
with `A₀ = A₁ * E²` (`Squarefree A₁`), `M = A₁ * E`, `A₁ * B₀ = U₁² + X V₁²`, `P = M * F + U₁`,
whenever `V₁.natDegree < P.natDegree` and `IsCoprime P V₁`:
`μ(A₀ F² + B₀) = μ(A₁) * ψ((P.natDegree.choose 2 + P.natDegree * V₁.natDegree : K)
  + resInf (P * V₁²) (X * (P')³) + finiteBoundaryTerm P V₁)`. -/
theorem mobius_general_quad_formula {A₀ B₀ A₁ E U₁ V₁ F : K[X]}
    (hA₀ : A₀ = A₁ * E ^ 2) (hA₁ : Squarefree A₁) (hA₁B₀ : A₁ * B₀ = U₁ ^ 2 + X * V₁ ^ 2)
    (hlt : V₁.natDegree < (A₁ * E * F + U₁).natDegree)
    (hcop : IsCoprime (A₁ * E * F + U₁) V₁) :
    let P := A₁ * E * F + U₁
    CP20.mobius (A₀ * F ^ 2 + B₀) =
      CP20.mobius A₁ *
        psi (((P.natDegree.choose 2 + P.natDegree * V₁.natDegree : ℕ) : K) +
          resInf (P * V₁ ^ 2) (X * P.derivative ^ 3) +
          finiteBoundaryTerm P V₁) := by
  intro P
  have hsq : Squarefree (A₁ * (A₀ * F ^ 2 + B₀)) :=
    squarefree_mul_quad_of_isCoprime hA₀ hA₁B₀ hcop
  have hmul : CP20.mobius (A₁ * (A₀ * F ^ 2 + B₀)) =
      CP20.mobius A₁ * CP20.mobius (A₀ * F ^ 2 + B₀) := CP20.mobius_mul hsq
  have hA₁_sq : CP20.mobius A₁ * CP20.mobius A₁ = 1 := by
    rw [← sq]; exact CP20.mobius_sq hA₁
  have hY : CP20.mobius (A₀ * F ^ 2 + B₀) = CP20.mobius A₁ * CP20.mobius (P ^ 2 + X * V₁ ^ 2) := by
    rw [← mul_quad_eq_sq_add_X_mul_sq hA₀ hA₁B₀, hmul, ← mul_assoc, hA₁_sq, one_mul]
  rw [hY, mobius_sq_add_X_mul_sq_eq_psi hlt hcop]

omit [Fintype K] [CharP K 2] in
/-- Helper: if `V₁ ∣ (P₁ - P₂)` and `IsCoprime P₁ V₁`, then `IsCoprime P₂ V₁`. -/
theorem isCoprime_of_dvd_sub {P₁ P₂ V₁ : K[X]} (hcop : IsCoprime P₁ V₁) (hdvd : V₁ ∣ (P₁ - P₂)) :
    IsCoprime P₂ V₁ := by
  obtain ⟨a, b, hab⟩ := hcop
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨a, b + a * q, ?_⟩
  have hP₂ : P₂ = P₁ - V₁ * q := by linear_combination -hq
  rw [hP₂]
  linear_combination hab

/-- **Exact Möbius Sign Law without Top-Coefficient Truncation (`mobius_general_quad_exact`):**
For `A₀ = A₁ * E²` (`Squarefree A₁`), `M = A₁ * E`, `A₁ * B₀ = U₁² + X V₁²`, `P_i = M * F_i + U₁`,
whenever `V₁² ∣ (F₁ - F₂)`, `V₁.natDegree < P₁.natDegree`, `P₁.natDegree = P₂.natDegree`,
and `IsCoprime P₁ V₁` (which automatically implies `IsCoprime P₂ V₁`):
`CP20.mobius (A₀ * F₁² + B₀) * psi (resInf (P₁ * V₁²) (X * P₁'³)) =
  CP20.mobius (A₀ * F₂² + B₀) * psi (resInf (P₂ * V₁²) (X * P₂'³))`. -/
theorem mobius_general_quad_exact {A₀ B₀ A₁ E U₁ V₁ F₁ F₂ : K[X]}
    (hA₀ : A₀ = A₁ * E ^ 2) (hA₁ : Squarefree A₁) (hA₁B₀ : A₁ * B₀ = U₁ ^ 2 + X * V₁ ^ 2)
    (hmod : V₁ ^ 2 ∣ (F₁ - F₂))
    (hlt₁ : V₁.natDegree < (A₁ * E * F₁ + U₁).natDegree)
    (hdeg : (A₁ * E * F₁ + U₁).natDegree = (A₁ * E * F₂ + U₁).natDegree)
    (hcop₁ : IsCoprime (A₁ * E * F₁ + U₁) V₁) :
    let P₁ := A₁ * E * F₁ + U₁
    let P₂ := A₁ * E * F₂ + U₁
    CP20.mobius (A₀ * F₁ ^ 2 + B₀) * psi (resInf (P₁ * V₁ ^ 2) (X * P₁.derivative ^ 3)) =
      CP20.mobius (A₀ * F₂ ^ 2 + B₀) * psi (resInf (P₂ * V₁ ^ 2) (X * P₂.derivative ^ 3)) := by
  intro P₁ P₂
  have hlt₂ : V₁.natDegree < P₂.natDegree := hdeg ▸ hlt₁
  have hPmod : V₁ ^ 2 ∣ (P₁ - P₂) := by
    have hdiff : P₁ - P₂ = A₁ * E * (F₁ - F₂) := by dsimp [P₁, P₂]; ring
    rw [hdiff]
    exact dvd_mul_of_dvd_right hmod _
  have hcop₂ : IsCoprime P₂ V₁ :=
    isCoprime_of_dvd_sub hcop₁ ((dvd_pow_self V₁ (by decide : 2 ≠ 0)).trans hPmod)
  have hfin : finiteBoundaryTerm P₁ V₁ = finiteBoundaryTerm P₂ V₁ :=
    finiteBoundaryTerm_congr hcop₁ hcop₂ hPmod
  rw [mobius_general_quad_formula hA₀ hA₁ hA₁B₀ hlt₁ hcop₁,
    mobius_general_quad_formula hA₀ hA₁ hA₁B₀ hlt₂ hcop₂]
  simp only [psi_add]
  have hsq1 : psi (resInf (P₁ * V₁ ^ 2) (X * P₁.derivative ^ 3)) *
      psi (resInf (P₁ * V₁ ^ 2) (X * P₁.derivative ^ 3)) = 1 := by
    rw [← sq]; exact psi_sq_val _
  have hsq2 : psi (resInf (P₂ * V₁ ^ 2) (X * P₂.derivative ^ 3)) *
      psi (resInf (P₂ * V₁ ^ 2) (X * P₂.derivative ^ 3)) = 1 := by
    rw [← sq]; exact psi_sq_val _
  calc
    CP20.mobius A₁ *
        (psi ((P₁.natDegree.choose 2 + P₁.natDegree * V₁.natDegree : ℕ) : K) *
          psi (resInf (P₁ * V₁ ^ 2) (X * P₁.derivative ^ 3)) *
          psi (finiteBoundaryTerm P₁ V₁)) *
        psi (resInf (P₁ * V₁ ^ 2) (X * P₁.derivative ^ 3))
        = CP20.mobius A₁ *
            psi ((P₁.natDegree.choose 2 + P₁.natDegree * V₁.natDegree : ℕ) : K) *
            psi (finiteBoundaryTerm P₁ V₁) *
            (psi (resInf (P₁ * V₁ ^ 2) (X * P₁.derivative ^ 3)) *
              psi (resInf (P₁ * V₁ ^ 2) (X * P₁.derivative ^ 3))) := by ring
    _ = CP20.mobius A₁ *
          psi ((P₂.natDegree.choose 2 + P₂.natDegree * V₁.natDegree : ℕ) : K) *
          psi (finiteBoundaryTerm P₂ V₁) *
          (psi (resInf (P₂ * V₁ ^ 2) (X * P₂.derivative ^ 3)) *
            psi (resInf (P₂ * V₁ ^ 2) (X * P₂.derivative ^ 3))) := by
          rw [hsq1, hsq2, hdeg, hfin]
    _ = CP20.mobius A₁ *
          (psi ((P₂.natDegree.choose 2 + P₂.natDegree * V₁.natDegree : ℕ) : K) *
            psi (resInf (P₂ * V₁ ^ 2) (X * P₂.derivative ^ 3)) *
            psi (finiteBoundaryTerm P₂ V₁)) *
          psi (resInf (P₂ * V₁ ^ 2) (X * P₂.derivative ^ 3)) := by ring

end Layer3ExactSignLaw

/-! ### Layer 4: Appendix A Standard Form `phiAppendixA` and Sharp Boundary `(S = M V₁², J)` -/

section Layer4AppendixA

section RationalSplitting

variable {K : Type} [Field K] [CharP K 2]

/-- Sharp top-coefficient truncation depth `J = max(0, 2 deg U₁ - 2 deg V₁ - 1)` in `ℕ`. -/
def appendixAJ (U₁ V₁ : K[X]) : ℕ :=
  2 * U₁.natDegree - (2 * V₁.natDegree + 1)

/-- Appendix A standard residue functional
`Φ(F) = resInf (V₁² * F) (M * U₁ * (F')² + X * M² * (F')³)`. -/
def phiAppendixA (M U₁ V₁ F : K[X]) : K :=
  resInf (V₁ ^ 2 * F) (M * U₁ * F.derivative ^ 2 + X * M ^ 2 * F.derivative ^ 3)

/-- Local polynomial numerator `Q_loc(F)` over denominator `S = M * V₁²`, depending only on
`F mod (M * V₁²)`. -/
def appendixAQloc (M U₁ F : K[X]) : K[X] :=
  U₁ * M.derivative ^ 2 * F +
    X * M.derivative ^ 3 * F ^ 2 +
    X * M * M.derivative ^ 2 * F * F.derivative +
    X * M ^ 2 * M.derivative * F.derivative ^ 2

/-- Numerator of the top-coefficient remainder `R_top(Z)`. -/
def appendixARtopNum (U₁ Z : K[X]) : K[X] :=
  X * (Z ^ 2 * U₁.derivative ^ 2 * Z.derivative +
    Z ^ 2 * U₁.derivative ^ 3 +
    Z * U₁ * U₁.derivative * Z.derivative ^ 2 +
    U₁ ^ 2 * Z.derivative ^ 3)

/-- Top-coefficient remainder `R_top(Z) = resInf (V₁² * Z² * (Z + U₁)) (appendixARtopNum U₁ Z)`. -/
def appendixARtop (U₁ V₁ Z : K[X]) : K :=
  resInf (V₁ ^ 2 * Z ^ 2 * (Z + U₁)) (appendixARtopNum U₁ Z)

/-- **Exact 3-way rational splitting identity for `resInf (P * V₁²) (X * (P')³)`:**
for `P = M * F + U₁` with `M ≠ 0`, `V₁ ≠ 0`, `F ≠ 0`, `P ≠ 0`:
`resInf (P * V₁²) (X * (P')³) = phiAppendixA M U₁ V₁ F + resInf (M * V₁²) (appendixAQloc M U₁ F)
  + appendixARtop U₁ V₁ (M * F)`. -/
theorem resInf_PV1_split {M U₁ V₁ F : K[X]}
    (hM : M ≠ 0) (hV₁ : V₁ ≠ 0) (hF : F ≠ 0) (hP : M * F + U₁ ≠ 0) :
    resInf ((M * F + U₁) * V₁ ^ 2) (X * (M * F + U₁).derivative ^ 3) =
      phiAppendixA M U₁ V₁ F +
        resInf (M * V₁ ^ 2) (appendixAQloc M U₁ F) +
        appendixARtop U₁ V₁ (M * F) := by
  set Z := M * F
  set P := Z + U₁
  have hZ : Z ≠ 0 := mul_ne_zero hM hF
  have hV₁2 : V₁ ^ 2 ≠ 0 := pow_ne_zero 2 hV₁
  have hZ2 : Z ^ 2 ≠ 0 := pow_ne_zero 2 hZ
  have hD : V₁ ^ 2 * Z ^ 2 * P ≠ 0 := mul_ne_zero (mul_ne_zero hV₁2 hZ2) hP
  -- Step 1: split `P = Z + U₁` using `appendixA_resInf_Phi_rat_eq`.
  have hstep1 : resInf (P * V₁ ^ 2) (X * P.derivative ^ 3) =
      resInf (V₁ ^ 2 * Z) (U₁ * Z.derivative ^ 2 + X * Z.derivative ^ 3) +
        appendixARtop U₁ V₁ Z := by
    rw [← appendixA_resInf_Phi_rat_eq U₁ V₁ Z hV₁ hZ, appendixARtop]
    have hA : resInf (P * V₁ ^ 2) (X * P.derivative ^ 3) =
        resInf (V₁ ^ 2 * Z ^ 2 * P) (Z ^ 2 * (X * P.derivative ^ 3)) := by
      rw [show V₁ ^ 2 * Z ^ 2 * P = Z ^ 2 * (P * V₁ ^ 2) by ring]
      exact (resInf_mul_left_cancel (mul_ne_zero hP hV₁2) hZ2 _).symm
    have hB : resInf (V₁ ^ 2 * Z ^ 2)
        (X * U₁.derivative * Z.derivative ^ 2 * Z + X * Z.derivative ^ 3 * Z +
          X * U₁ * Z.derivative ^ 3) =
        resInf (V₁ ^ 2 * Z ^ 2 * P)
          ((X * U₁.derivative * Z.derivative ^ 2 * Z + X * Z.derivative ^ 3 * Z +
            X * U₁ * Z.derivative ^ 3) * P) :=
      (resInf_mul_right_cancel (mul_ne_zero hV₁2 hZ2) hP _).symm
    rw [hA, hB, ← resInf_add hD]
    congr 1
    have hP' : P.derivative = Z.derivative + U₁.derivative := by simp [P]
    rw [hP']
    have h2 : ∀ z : K[X], z + z = 0 := CharTwo.add_self_eq_zero
    have hcube : (Z.derivative + U₁.derivative) ^ 3 =
        Z.derivative ^ 3 + Z.derivative ^ 2 * U₁.derivative +
          Z.derivative * U₁.derivative ^ 2 + U₁.derivative ^ 3 := by
      have hid : (Z.derivative + U₁.derivative) ^ 3 =
          (Z.derivative ^ 3 + Z.derivative ^ 2 * U₁.derivative +
            Z.derivative * U₁.derivative ^ 2 + U₁.derivative ^ 3) +
            (Z.derivative ^ 2 * U₁.derivative + Z.derivative ^ 2 * U₁.derivative) +
            (Z.derivative * U₁.derivative ^ 2 + Z.derivative * U₁.derivative ^ 2) := by ring
      rw [hid, h2, h2, add_zero, add_zero]
    rw [hcube]
    dsimp only [appendixARtopNum, P]
    have hsum :
        (X * U₁.derivative * Z.derivative ^ 2 * Z + X * Z.derivative ^ 3 * Z +
            X * U₁ * Z.derivative ^ 3) * (Z + U₁) +
          X * (Z ^ 2 * U₁.derivative ^ 2 * Z.derivative + Z ^ 2 * U₁.derivative ^ 3 +
            Z * U₁ * U₁.derivative * Z.derivative ^ 2 + U₁ ^ 2 * Z.derivative ^ 3) =
        Z ^ 2 * (X * (Z.derivative ^ 3 + Z.derivative ^ 2 * U₁.derivative +
            Z.derivative * U₁.derivative ^ 2 + U₁.derivative ^ 3)) +
          (X * U₁ * Z * Z.derivative ^ 3 + X * U₁ * Z * Z.derivative ^ 3) +
          (X * Z * U₁ * U₁.derivative * Z.derivative ^ 2 + X * Z * U₁ * U₁.derivative * Z.derivative ^ 2) +
          (X * U₁ ^ 2 * Z.derivative ^ 3 + X * U₁ ^ 2 * Z.derivative ^ 3) := by ring
    rw [hsum, h2, h2, h2, add_zero, add_zero, add_zero]
  -- Step 2: expand `Z = M * F` into `phiAppendixA` plus local term over `M * V₁²`.
  have hstep2 : resInf (V₁ ^ 2 * Z) (U₁ * Z.derivative ^ 2 + X * Z.derivative ^ 3) =
      phiAppendixA M U₁ V₁ F + resInf (M * V₁ ^ 2) (appendixAQloc M U₁ F) := by
    have hMV1F : M * V₁ ^ 2 * F ≠ 0 := mul_ne_zero (mul_ne_zero hM hV₁2) hF
    have h1 : resInf (V₁ ^ 2 * Z) (U₁ * Z.derivative ^ 2 + X * Z.derivative ^ 3) =
        resInf (M * V₁ ^ 2 * F) (U₁ * Z.derivative ^ 2 + X * Z.derivative ^ 3) := by
      rw [show V₁ ^ 2 * Z = M * V₁ ^ 2 * F by dsimp [Z]; ring]
    have h2 : phiAppendixA M U₁ V₁ F =
        resInf (M * V₁ ^ 2 * F) (M * (M * U₁ * F.derivative ^ 2 + X * M ^ 2 * F.derivative ^ 3)) := by
      rw [phiAppendixA, show M * V₁ ^ 2 * F = M * (V₁ ^ 2 * F) by ring]
      exact (resInf_mul_left_cancel (mul_ne_zero hV₁2 hF) hM _).symm
    have h3 : resInf (M * V₁ ^ 2) (appendixAQloc M U₁ F) =
        resInf (M * V₁ ^ 2 * F) (appendixAQloc M U₁ F * F) :=
      (resInf_mul_right_cancel (mul_ne_zero hM hV₁2) hF _).symm
    rw [h1, h2, h3, ← resInf_add hMV1F]
    congr 1
    have hZ' : Z.derivative = M.derivative * F + M * F.derivative := by
      dsimp [Z]; rw [derivative_mul]
    rw [hZ', CharTwo.add_sq]
    have h2z : ∀ z : K[X], z + z = 0 := CharTwo.add_self_eq_zero
    have hcube : (M.derivative * F + M * F.derivative) ^ 3 =
        (M.derivative * F) ^ 3 + (M.derivative * F) ^ 2 * (M * F.derivative) +
          (M.derivative * F) * (M * F.derivative) ^ 2 + (M * F.derivative) ^ 3 := by
      have hid : (M.derivative * F + M * F.derivative) ^ 3 =
          ((M.derivative * F) ^ 3 + (M.derivative * F) ^ 2 * (M * F.derivative) +
            (M.derivative * F) * (M * F.derivative) ^ 2 + (M * F.derivative) ^ 3) +
            ((M.derivative * F) ^ 2 * (M * F.derivative) + (M.derivative * F) ^ 2 * (M * F.derivative)) +
            ((M.derivative * F) * (M * F.derivative) ^ 2 + (M.derivative * F) * (M * F.derivative) ^ 2) := by
        ring
      rw [hid, h2z, h2z, add_zero, add_zero]
    rw [hcube]
    dsimp only [appendixAQloc]
    ring
  rw [hstep1, hstep2]

/-- **Local congruence invariance:** `resInf (M * V₁²) (appendixAQloc M U₁ F)` depends solely
on `F mod (M * V₁²)`. -/
theorem resInf_appendixAQloc_congr {M U₁ V₁ F₁ F₂ : K[X]}
    (hmod : (M * V₁ ^ 2) ∣ (F₁ - F₂)) :
    resInf (M * V₁ ^ 2) (appendixAQloc M U₁ F₁) =
      resInf (M * V₁ ^ 2) (appendixAQloc M U₁ F₂) := by
  apply resInf_congr_of_dvd_sub
  obtain ⟨H, hH⟩ := hmod
  -- Differentiate `F₁ - F₂ = M * V₁² * H` in char 2: `V₁² ∣ (F₁' - F₂')`.
  have hderiv : F₁.derivative - F₂.derivative = V₁ ^ 2 * (M.derivative * H + M * H.derivative) := by
    have hd := congrArg Polynomial.derivative hH
    rw [map_sub, derivative_mul, derivative_mul, deriv_sq_eq_zero, mul_zero, add_zero] at hd
    calc
      F₁.derivative - F₂.derivative = M.derivative * V₁ ^ 2 * H + M * V₁ ^ 2 * H.derivative := hd
      _ = V₁ ^ 2 * (M.derivative * H + M * H.derivative) := by ring
  have hV2_F : V₁ ^ 2 ∣ (F₁ - F₂) := (dvd_mul_left (V₁ ^ 2) M).trans ⟨H, hH⟩
  have hV2_F' : V₁ ^ 2 ∣ (F₁.derivative - F₂.derivative) := ⟨_, hderiv⟩
  have ht1 : (M * V₁ ^ 2) ∣ (U₁ * M.derivative ^ 2 * F₁ - U₁ * M.derivative ^ 2 * F₂) := by
    rw [← mul_sub]; exact dvd_mul_of_dvd_right ⟨H, hH⟩ _
  have ht2 : (M * V₁ ^ 2) ∣ (X * M.derivative ^ 3 * F₁ ^ 2 - X * M.derivative ^ 3 * F₂ ^ 2) := by
    have hid : X * M.derivative ^ 3 * F₁ ^ 2 - X * M.derivative ^ 3 * F₂ ^ 2 =
        X * M.derivative ^ 3 * (F₁ + F₂) * (F₁ - F₂) := by ring
    rw [hid]; exact dvd_mul_of_dvd_right ⟨H, hH⟩ _
  have ht3 : (M * V₁ ^ 2) ∣
      (X * M * M.derivative ^ 2 * F₁ * F₁.derivative -
        X * M * M.derivative ^ 2 * F₂ * F₂.derivative) := by
    have hid : X * M * M.derivative ^ 2 * F₁ * F₁.derivative -
        X * M * M.derivative ^ 2 * F₂ * F₂.derivative =
        X * M.derivative ^ 2 * (M * ((F₁ - F₂) * F₁.derivative + F₂ * (F₁.derivative - F₂.derivative))) := by
      ring
    rw [hid]
    have hinner : V₁ ^ 2 ∣ ((F₁ - F₂) * F₁.derivative + F₂ * (F₁.derivative - F₂.derivative)) :=
      dvd_add (dvd_mul_of_dvd_left hV2_F _) (dvd_mul_of_dvd_right hV2_F' _)
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left M hinner) _
  have ht4 : (M * V₁ ^ 2) ∣
      (X * M ^ 2 * M.derivative * F₁.derivative ^ 2 -
        X * M ^ 2 * M.derivative * F₂.derivative ^ 2) := by
    have hid : X * M ^ 2 * M.derivative * F₁.derivative ^ 2 -
        X * M ^ 2 * M.derivative * F₂.derivative ^ 2 =
        X * M * M.derivative * (F₁.derivative + F₂.derivative) *
          (M * (F₁.derivative - F₂.derivative)) := by ring
    rw [hid]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left M hV2_F') _
  have htot : appendixAQloc M U₁ F₁ - appendixAQloc M U₁ F₂ =
      (U₁ * M.derivative ^ 2 * F₁ - U₁ * M.derivative ^ 2 * F₂) +
      (X * M.derivative ^ 3 * F₁ ^ 2 - X * M.derivative ^ 3 * F₂ ^ 2) +
      (X * M * M.derivative ^ 2 * F₁ * F₁.derivative -
        X * M * M.derivative ^ 2 * F₂ * F₂.derivative) +
      (X * M ^ 2 * M.derivative * F₁.derivative ^ 2 -
        X * M ^ 2 * M.derivative * F₂.derivative ^ 2) := by
    dsimp only [appendixAQloc]; ring
  rw [htot]
  exact dvd_add (dvd_add (dvd_add ht1 ht2) ht3) ht4

omit [CharP K 2] in
/-- Helper: degree bound on `appendixARtopNum U₁ Z`. -/
private theorem natDegree_appendixARtopNum_le {U₁ Z : K[X]} {dZ : ℕ}
    (hZdeg : Z.natDegree = dZ) (hU : U₁.natDegree < dZ) :
    (appendixARtopNum U₁ Z).natDegree ≤ 3 * dZ + 2 * U₁.natDegree - 2 := by
  have hZ' : Z.derivative.natDegree ≤ dZ - 1 := by rw [← hZdeg]; exact natDegree_derivative_le Z
  have hU' : U₁.derivative.natDegree ≤ U₁.natDegree - 1 := natDegree_derivative_le U₁
  have h1 : (Z ^ 2 * U₁.derivative ^ 2 * Z.derivative).natDegree ≤ 3 * dZ + 2 * U₁.natDegree - 3 := by
    by_cases hU'0 : U₁.derivative = 0
    · simp [hU'0]
    · have hUpos : 1 ≤ U₁.natDegree := by
        by_contra hc; have h0 : U₁.natDegree = 0 := by omega
        rw [eq_C_of_natDegree_eq_zero h0, derivative_C] at hU'0; exact hU'0 rfl
      have a1 := natDegree_mul_le (p := Z ^ 2 * U₁.derivative ^ 2) (q := Z.derivative)
      have a2 := natDegree_mul_le (p := Z ^ 2) (q := U₁.derivative ^ 2)
      have a3 := natDegree_pow_le (p := Z) (n := 2)
      have a4 := natDegree_pow_le (p := U₁.derivative) (n := 2)
      omega
  have h2 : (Z ^ 2 * U₁.derivative ^ 3).natDegree ≤ 3 * dZ + 2 * U₁.natDegree - 3 := by
    by_cases hU'0 : U₁.derivative = 0
    · simp [hU'0]
    · have hUpos : 1 ≤ U₁.natDegree := by
        by_contra hc; have h0 : U₁.natDegree = 0 := by omega
        rw [eq_C_of_natDegree_eq_zero h0, derivative_C] at hU'0; exact hU'0 rfl
      have a1 := natDegree_mul_le (p := Z ^ 2) (q := U₁.derivative ^ 3)
      have a2 := natDegree_pow_le (p := Z) (n := 2)
      have a3 := natDegree_pow_le (p := U₁.derivative) (n := 3)
      omega
  have h3 : (Z * U₁ * U₁.derivative * Z.derivative ^ 2).natDegree ≤ 3 * dZ + 2 * U₁.natDegree - 3 := by
    by_cases hU'0 : U₁.derivative = 0
    · simp [hU'0]
    · have hUpos : 1 ≤ U₁.natDegree := by
        by_contra hc; have h0 : U₁.natDegree = 0 := by omega
        rw [eq_C_of_natDegree_eq_zero h0, derivative_C] at hU'0; exact hU'0 rfl
      have a1 := natDegree_mul_le (p := Z * U₁ * U₁.derivative) (q := Z.derivative ^ 2)
      have a2 := natDegree_mul_le (p := Z * U₁) (q := U₁.derivative)
      have a3 := natDegree_mul_le (p := Z) (q := U₁)
      have a4 := natDegree_pow_le (p := Z.derivative) (n := 2)
      omega
  have h4 : (U₁ ^ 2 * Z.derivative ^ 3).natDegree ≤ 3 * dZ + 2 * U₁.natDegree - 3 := by
    have a1 := natDegree_mul_le (p := U₁ ^ 2) (q := Z.derivative ^ 3)
    have a2 := natDegree_pow_le (p := U₁) (n := 2)
    have a3 := natDegree_pow_le (p := Z.derivative) (n := 3)
    omega
  have hsum := (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le ((natDegree_add_le _ _).trans (max_le h1 h2)) h3)) h4)
  have hmul := natDegree_mul_le (p := X)
    (q := Z ^ 2 * U₁.derivative ^ 2 * Z.derivative + Z ^ 2 * U₁.derivative ^ 3 +
      Z * U₁ * U₁.derivative * Z.derivative ^ 2 + U₁ ^ 2 * Z.derivative ^ 3)
  rw [natDegree_X] at hmul
  dsimp only [appendixARtopNum]
  omega

omit [CharP K 2] in
/-- Helper: when `deg U₁ ≤ deg V₁` (so `J = 0`), `appendixARtop U₁ V₁ Z = 0` identically. -/
theorem appendixARtop_eq_zero_of_le {U₁ V₁ Z : K[X]} {dZ : ℕ}
    (hV₁ : V₁ ≠ 0) (hZdeg : Z.natDegree = dZ)
    (hU : U₁.natDegree < dZ) (hUV : U₁.natDegree ≤ V₁.natDegree) :
    appendixARtop U₁ V₁ Z = 0 := by
  have hZ : Z ≠ 0 := fun h => by rw [h, natDegree_zero] at hZdeg; omega
  have hPdeg : (Z + U₁).natDegree = dZ := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), hZdeg]
  have hP : Z + U₁ ≠ 0 := fun h => by rw [h, natDegree_zero] at hPdeg; omega
  have hD : V₁ ^ 2 * Z ^ 2 * (Z + U₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hV₁) (pow_ne_zero 2 hZ)) hP
  apply resInf_zero_of_natDegree_add_one_lt hD
  have hDdeg : (V₁ ^ 2 * Z ^ 2 * (Z + U₁)).natDegree = 2 * V₁.natDegree + 3 * dZ := by
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero 2 hV₁) (pow_ne_zero 2 hZ)) hP,
      natDegree_mul (pow_ne_zero 2 hV₁) (pow_ne_zero 2 hZ),
      natDegree_pow, natDegree_pow, hZdeg, hPdeg]
    omega
  have hN := natDegree_appendixARtopNum_le hZdeg hU
  omega

/-- **Top-coefficient invariance of `appendixARtop` at the sharp threshold `J = appendixAJ U₁ V₁`:**
if `Z₁, Z₂` both have degree `dZ > max(deg U₁, deg V₁)` and `deg(Z₁ - Z₂) < dZ - J`,
then `appendixARtop U₁ V₁ Z₁ = appendixARtop U₁ V₁ Z₂`. -/
theorem appendixARtop_congr {U₁ V₁ Z₁ Z₂ : K[X]} {dZ : ℕ}
    (hV₁ : V₁ ≠ 0) (hZ₁deg : Z₁.natDegree = dZ) (hZ₂deg : Z₂.natDegree = dZ)
    (hU : U₁.natDegree < dZ) (hV : V₁.natDegree < dZ)
    (hdiff : (Z₁ - Z₂).degree < ((dZ - appendixAJ U₁ V₁ : ℕ) : WithBot ℕ)) :
    appendixARtop U₁ V₁ Z₁ = appendixARtop U₁ V₁ Z₂ := by
  by_cases hUV : U₁.natDegree ≤ V₁.natDegree
  · rw [appendixARtop_eq_zero_of_le hV₁ hZ₁deg hU hUV,
      appendixARtop_eq_zero_of_le hV₁ hZ₂deg hU hUV]
  have hUgtV : V₁.natDegree < U₁.natDegree := by omega
  have hUpos : 1 ≤ U₁.natDegree := by omega
  have hJeq : appendixAJ U₁ V₁ = 2 * U₁.natDegree - 2 * V₁.natDegree - 1 := by
    unfold appendixAJ; omega
  set Δ := Z₂ - Z₁
  by_cases hΔ0 : Δ = 0
  · have heq : Z₁ = Z₂ := (sub_eq_zero.mp hΔ0).symm
    subst heq; rfl
  have hΔ_deg_lt : Δ.natDegree < dZ - appendixAJ U₁ V₁ := by
    have hsub : Δ = Z₁ - Z₂ := by
      dsimp only [Δ]; rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm]
    rw [hsub] at hΔ0 ⊢
    exact (natDegree_lt_iff_degree_lt hΔ0).mpr hdiff
  have hΔ_bound : Δ.natDegree + 2 * U₁.natDegree ≤ dZ + 2 * V₁.natDegree := by omega
  have hΔ_lt_dZ : Δ.natDegree < dZ := by omega
  have hZ₂_eq : Z₂ = Z₁ + Δ := by dsimp only [Δ]; ring
  have hZ₁ : Z₁ ≠ 0 := fun h => by rw [h, natDegree_zero] at hZ₁deg; omega
  have hZ₂ : Z₂ ≠ 0 := fun h => by rw [h, natDegree_zero] at hZ₂deg; omega
  have hP₁deg : (Z₁ + U₁).natDegree = dZ := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), hZ₁deg]
  have hP₂deg : (Z₂ + U₁).natDegree = dZ := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), hZ₂deg]
  have hP₁ : Z₁ + U₁ ≠ 0 := fun h => by rw [h, natDegree_zero] at hP₁deg; omega
  have hP₂ : Z₂ + U₁ ≠ 0 := fun h => by rw [h, natDegree_zero] at hP₂deg; omega
  set D₁ := V₁ ^ 2 * Z₁ ^ 2 * (Z₁ + U₁)
  set D₂ := V₁ ^ 2 * Z₂ ^ 2 * (Z₂ + U₁)
  set N₁ := appendixARtopNum U₁ Z₁
  set N₂ := appendixARtopNum U₁ Z₂
  have hD₁ : D₁ ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hV₁) (pow_ne_zero 2 hZ₁)) hP₁
  have hD₂ : D₂ ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hV₁) (pow_ne_zero 2 hZ₂)) hP₂
  have hD₁deg : D₁.natDegree = 2 * V₁.natDegree + 3 * dZ := by
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero 2 hV₁) (pow_ne_zero 2 hZ₁)) hP₁,
      natDegree_mul (pow_ne_zero 2 hV₁) (pow_ne_zero 2 hZ₁),
      natDegree_pow, natDegree_pow, hZ₁deg, hP₁deg]; omega
  have hD₂deg : D₂.natDegree = 2 * V₁.natDegree + 3 * dZ := by
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero 2 hV₁) (pow_ne_zero 2 hZ₂)) hP₂,
      natDegree_mul (pow_ne_zero 2 hV₁) (pow_ne_zero 2 hZ₂),
      natDegree_pow, natDegree_pow, hZ₂deg, hP₂deg]; omega
  -- Goal: `resInf D₁ N₁ + resInf D₂ N₂ = 0`, proved via `resInf (D₁ * D₂) (N₁ * D₂ + N₂ * D₁) = 0`.
  have hsum_zero : resInf D₁ N₁ + resInf D₂ N₂ = 0 := by
    rw [← resInf_mul_add_eq hD₁ hD₂ N₁ N₂]
    apply resInf_zero_of_natDegree_add_one_lt (mul_ne_zero hD₁ hD₂)
    have hD12deg : (D₁ * D₂).natDegree = 4 * V₁.natDegree + 6 * dZ := by
      rw [natDegree_mul hD₁ hD₂, hD₁deg, hD₂deg]; omega
    -- Bound `deg(D₂ + D₁) ≤ 2 * deg V₁ + 2 * dZ + deg Δ`.
    have hDdiff_deg : (D₂ + D₁).natDegree ≤ 2 * V₁.natDegree + 2 * dZ + Δ.natDegree := by
      have h2 : ∀ z : K[X], z + z = 0 := CharTwo.add_self_eq_zero
      have hDsum : D₂ + D₁ = V₁ ^ 2 * (Z₁ ^ 2 * Δ + Z₁ * Δ ^ 2 + Δ ^ 3 + U₁ * Δ ^ 2) := by
        dsimp only [D₁, D₂]
        rw [hZ₂_eq, CharTwo.add_sq]
        have hexp : V₁ ^ 2 * (Z₁ ^ 2 + Δ ^ 2) * (Z₁ + Δ + U₁) + V₁ ^ 2 * Z₁ ^ 2 * (Z₁ + U₁) =
            V₁ ^ 2 * (Z₁ ^ 2 * Δ + Z₁ * Δ ^ 2 + Δ ^ 3 + U₁ * Δ ^ 2) +
              (V₁ ^ 2 * Z₁ ^ 3 + V₁ ^ 2 * Z₁ ^ 3) +
              (V₁ ^ 2 * Z₁ ^ 2 * U₁ + V₁ ^ 2 * Z₁ ^ 2 * U₁) := by ring
        rw [hexp, h2, h2, add_zero, add_zero]
      rw [hDsum]
      have b1 : (Z₁ ^ 2 * Δ).natDegree ≤ 2 * dZ + Δ.natDegree := by
        have a1 := natDegree_mul_le (p := Z₁ ^ 2) (q := Δ)
        have a2 := natDegree_pow_le (p := Z₁) (n := 2); omega
      have b2 : (Z₁ * Δ ^ 2).natDegree ≤ 2 * dZ + Δ.natDegree := by
        have a1 := natDegree_mul_le (p := Z₁) (q := Δ ^ 2)
        have a2 := natDegree_pow_le (p := Δ) (n := 2); omega
      have b3 : (Δ ^ 3).natDegree ≤ 2 * dZ + Δ.natDegree := by
        have a1 := natDegree_pow_le (p := Δ) (n := 3); omega
      have b4 : (U₁ * Δ ^ 2).natDegree ≤ 2 * dZ + Δ.natDegree := by
        have a1 := natDegree_mul_le (p := U₁) (q := Δ ^ 2)
        have a2 := natDegree_pow_le (p := Δ) (n := 2); omega
      have bsum := (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le ((natDegree_add_le _ _).trans (max_le b1 b2)) b3)) b4)
      have bmul := natDegree_mul_le (p := V₁ ^ 2) (q := Z₁ ^ 2 * Δ + Z₁ * Δ ^ 2 + Δ ^ 3 + U₁ * Δ ^ 2)
      have bV := natDegree_pow_le (p := V₁) (n := 2)
      omega
    -- Bound `deg(N₂ + N₁) ≤ 2 * dZ + 2 * deg U₁ - 2 + deg Δ`.
    have hNdiff_deg : (N₂ + N₁).natDegree ≤ 2 * dZ + 2 * U₁.natDegree - 2 + Δ.natDegree := by
      have h2 : ∀ z : K[X], z + z = 0 := CharTwo.add_self_eq_zero
      have hZ₂' : Z₂.derivative = Z₁.derivative + Δ.derivative := by rw [hZ₂_eq, map_add]
      have hZ₁' : Z₁.derivative.natDegree ≤ dZ - 1 := by rw [← hZ₁deg]; exact natDegree_derivative_le Z₁
      have hΔ' : Δ.derivative.natDegree ≤ Δ.natDegree - 1 := natDegree_derivative_le Δ
      have hU' : U₁.derivative.natDegree ≤ U₁.natDegree - 1 := natDegree_derivative_le U₁
      have hNsum : N₂ + N₁ =
          X * (U₁.derivative ^ 2 * (Z₁ ^ 2 * Δ.derivative + Δ ^ 2 * Z₁.derivative + Δ ^ 2 * Δ.derivative) +
            U₁.derivative ^ 3 * Δ ^ 2 +
            U₁ * U₁.derivative * (Z₁ * Δ.derivative ^ 2 + Δ * Z₁.derivative ^ 2 + Δ * Δ.derivative ^ 2) +
            U₁ ^ 2 * (Z₁.derivative ^ 2 * Δ.derivative + Z₁.derivative * Δ.derivative ^ 2 + Δ.derivative ^ 3)) := by
        dsimp only [N₁, N₂, appendixARtopNum]
        rw [hZ₂_eq, map_add, CharTwo.add_sq, CharTwo.add_sq]
        have hcube : (Z₁.derivative + Δ.derivative) ^ 3 =
            Z₁.derivative ^ 3 + Z₁.derivative ^ 2 * Δ.derivative +
              Z₁.derivative * Δ.derivative ^ 2 + Δ.derivative ^ 3 := by
          have hid : (Z₁.derivative + Δ.derivative) ^ 3 =
              (Z₁.derivative ^ 3 + Z₁.derivative ^ 2 * Δ.derivative +
                Z₁.derivative * Δ.derivative ^ 2 + Δ.derivative ^ 3) +
                (Z₁.derivative ^ 2 * Δ.derivative + Z₁.derivative ^ 2 * Δ.derivative) +
                (Z₁.derivative * Δ.derivative ^ 2 + Z₁.derivative * Δ.derivative ^ 2) := by ring
          rw [hid, h2, h2, add_zero, add_zero]
        rw [hcube]
        have hexp :
            X * ((Z₁ ^ 2 + Δ ^ 2) * U₁.derivative ^ 2 * (Z₁.derivative + Δ.derivative) +
                (Z₁ ^ 2 + Δ ^ 2) * U₁.derivative ^ 3 +
                (Z₁ + Δ) * U₁ * U₁.derivative * (Z₁.derivative ^ 2 + Δ.derivative ^ 2) +
                U₁ ^ 2 * (Z₁.derivative ^ 3 + Z₁.derivative ^ 2 * Δ.derivative +
                  Z₁.derivative * Δ.derivative ^ 2 + Δ.derivative ^ 3)) +
              X * (Z₁ ^ 2 * U₁.derivative ^ 2 * Z₁.derivative + Z₁ ^ 2 * U₁.derivative ^ 3 +
                Z₁ * U₁ * U₁.derivative * Z₁.derivative ^ 2 + U₁ ^ 2 * Z₁.derivative ^ 3) =
            X * (U₁.derivative ^ 2 * (Z₁ ^ 2 * Δ.derivative + Δ ^ 2 * Z₁.derivative + Δ ^ 2 * Δ.derivative) +
                U₁.derivative ^ 3 * Δ ^ 2 +
                U₁ * U₁.derivative * (Z₁ * Δ.derivative ^ 2 + Δ * Z₁.derivative ^ 2 + Δ * Δ.derivative ^ 2) +
                U₁ ^ 2 * (Z₁.derivative ^ 2 * Δ.derivative + Z₁.derivative * Δ.derivative ^ 2 + Δ.derivative ^ 3)) +
              (X * Z₁ ^ 2 * U₁.derivative ^ 2 * Z₁.derivative + X * Z₁ ^ 2 * U₁.derivative ^ 2 * Z₁.derivative) +
              (X * Z₁ ^ 2 * U₁.derivative ^ 3 + X * Z₁ ^ 2 * U₁.derivative ^ 3) +
              (X * Z₁ * U₁ * U₁.derivative * Z₁.derivative ^ 2 + X * Z₁ * U₁ * U₁.derivative * Z₁.derivative ^ 2) +
              (X * U₁ ^ 2 * Z₁.derivative ^ 3 + X * U₁ ^ 2 * Z₁.derivative ^ 3) := by ring
        rw [hexp, h2, h2, h2, h2, add_zero, add_zero, add_zero, add_zero]
      rw [hNsum]
      set B : ℕ := 2 * dZ + 2 * U₁.natDegree - 3 + Δ.natDegree
      -- Piece 1: `U₁'^2 * (Z₁^2 * Δ' + Δ^2 * Z₁' + Δ^2 * Δ')`.
      have p1 : (U₁.derivative ^ 2 * (Z₁ ^ 2 * Δ.derivative + Δ ^ 2 * Z₁.derivative + Δ ^ 2 * Δ.derivative)).natDegree ≤ B := by
        have c1 : (Z₁ ^ 2 * Δ.derivative).natDegree ≤ 2 * dZ + Δ.natDegree - 1 := by
          by_cases h0 : Δ.derivative = 0
          · simp [h0]
          · have hΔpos : 1 ≤ Δ.natDegree := by
              by_contra hc; have : Δ.natDegree = 0 := by omega
              rw [eq_C_of_natDegree_eq_zero this, derivative_C] at h0; exact h0 rfl
            have a1 := natDegree_mul_le (p := Z₁ ^ 2) (q := Δ.derivative)
            have a2 := natDegree_pow_le (p := Z₁) (n := 2); omega
        have c2 : (Δ ^ 2 * Z₁.derivative).natDegree ≤ 2 * dZ + Δ.natDegree - 1 := by
          have a1 := natDegree_mul_le (p := Δ ^ 2) (q := Z₁.derivative)
          have a2 := natDegree_pow_le (p := Δ) (n := 2); omega
        have c3 : (Δ ^ 2 * Δ.derivative).natDegree ≤ 2 * dZ + Δ.natDegree - 1 := by
          by_cases h0 : Δ.derivative = 0
          · simp [h0]
          · have hΔpos : 1 ≤ Δ.natDegree := by
              by_contra hc; have : Δ.natDegree = 0 := by omega
              rw [eq_C_of_natDegree_eq_zero this, derivative_C] at h0; exact h0 rfl
            have a1 := natDegree_mul_le (p := Δ ^ 2) (q := Δ.derivative)
            have a2 := natDegree_pow_le (p := Δ) (n := 2); omega
        have csum := (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le c1 c2)) c3)
        have a1 := natDegree_mul_le (p := U₁.derivative ^ 2)
          (q := Z₁ ^ 2 * Δ.derivative + Δ ^ 2 * Z₁.derivative + Δ ^ 2 * Δ.derivative)
        have a2 := natDegree_pow_le (p := U₁.derivative) (n := 2)
        omega
      -- Piece 2: `U₁'^3 * Δ^2`.
      have p2 : (U₁.derivative ^ 3 * Δ ^ 2).natDegree ≤ B := by
        have a1 := natDegree_mul_le (p := U₁.derivative ^ 3) (q := Δ ^ 2)
        have a2 := natDegree_pow_le (p := U₁.derivative) (n := 3)
        have a3 := natDegree_pow_le (p := Δ) (n := 2)
        omega
      -- Piece 3: `U₁ * U₁' * (Z₁ * Δ'^2 + Δ * Z₁'^2 + Δ * Δ'^2)`.
      have p3 : (U₁ * U₁.derivative * (Z₁ * Δ.derivative ^ 2 + Δ * Z₁.derivative ^ 2 + Δ * Δ.derivative ^ 2)).natDegree ≤ B := by
        have c1 : (Z₁ * Δ.derivative ^ 2).natDegree ≤ 2 * dZ + Δ.natDegree - 2 := by
          by_cases h0 : Δ.derivative = 0
          · simp [h0]
          · have hΔpos : 1 ≤ Δ.natDegree := by
              by_contra hc; have : Δ.natDegree = 0 := by omega
              rw [eq_C_of_natDegree_eq_zero this, derivative_C] at h0; exact h0 rfl
            have a1 := natDegree_mul_le (p := Z₁) (q := Δ.derivative ^ 2)
            have a2 := natDegree_pow_le (p := Δ.derivative) (n := 2); omega
        have c2 : (Δ * Z₁.derivative ^ 2).natDegree ≤ 2 * dZ + Δ.natDegree - 2 := by
          have a1 := natDegree_mul_le (p := Δ) (q := Z₁.derivative ^ 2)
          have a2 := natDegree_pow_le (p := Z₁.derivative) (n := 2); omega
        have c3 : (Δ * Δ.derivative ^ 2).natDegree ≤ 2 * dZ + Δ.natDegree - 2 := by
          by_cases h0 : Δ.derivative = 0
          · simp [h0]
          · have hΔpos : 1 ≤ Δ.natDegree := by
              by_contra hc; have : Δ.natDegree = 0 := by omega
              rw [eq_C_of_natDegree_eq_zero this, derivative_C] at h0; exact h0 rfl
            have a1 := natDegree_mul_le (p := Δ) (q := Δ.derivative ^ 2)
            have a2 := natDegree_pow_le (p := Δ.derivative) (n := 2); omega
        have csum := (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le c1 c2)) c3)
        have a1 := natDegree_mul_le (p := U₁ * U₁.derivative)
          (q := Z₁ * Δ.derivative ^ 2 + Δ * Z₁.derivative ^ 2 + Δ * Δ.derivative ^ 2)
        have a2 := natDegree_mul_le (p := U₁) (q := U₁.derivative)
        omega
      -- Piece 4: `U₁^2 * (Z₁'^2 * Δ' + Z₁' * Δ'^2 + Δ'^3)`.
      have p4 : (U₁ ^ 2 * (Z₁.derivative ^ 2 * Δ.derivative + Z₁.derivative * Δ.derivative ^ 2 + Δ.derivative ^ 3)).natDegree ≤ B := by
        by_cases h0 : Δ.derivative = 0
        · simp [h0]
        · have hΔpos : 1 ≤ Δ.natDegree := by
            by_contra hc; have : Δ.natDegree = 0 := by omega
            rw [eq_C_of_natDegree_eq_zero this, derivative_C] at h0; exact h0 rfl
          have c1 : (Z₁.derivative ^ 2 * Δ.derivative).natDegree ≤ 2 * dZ + Δ.natDegree - 3 := by
            have a1 := natDegree_mul_le (p := Z₁.derivative ^ 2) (q := Δ.derivative)
            have a2 := natDegree_pow_le (p := Z₁.derivative) (n := 2); omega
          have c2 : (Z₁.derivative * Δ.derivative ^ 2).natDegree ≤ 2 * dZ + Δ.natDegree - 3 := by
            have a1 := natDegree_mul_le (p := Z₁.derivative) (q := Δ.derivative ^ 2)
            have a2 := natDegree_pow_le (p := Δ.derivative) (n := 2); omega
          have c3 : (Δ.derivative ^ 3).natDegree ≤ 2 * dZ + Δ.natDegree - 3 := by
            have a1 := natDegree_pow_le (p := Δ.derivative) (n := 3); omega
          have csum := (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le c1 c2)) c3)
          have a1 := natDegree_mul_le (p := U₁ ^ 2)
            (q := Z₁.derivative ^ 2 * Δ.derivative + Z₁.derivative * Δ.derivative ^ 2 + Δ.derivative ^ 3)
          have a2 := natDegree_pow_le (p := U₁) (n := 2)
          omega
      have ptot := (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le ((natDegree_add_le _ _).trans (max_le p1 p2)) p3)) p4)
      have hXmul := natDegree_mul_le (p := X)
        (q := U₁.derivative ^ 2 * (Z₁ ^ 2 * Δ.derivative + Δ ^ 2 * Z₁.derivative + Δ ^ 2 * Δ.derivative) +
          U₁.derivative ^ 3 * Δ ^ 2 +
          U₁ * U₁.derivative * (Z₁ * Δ.derivative ^ 2 + Δ * Z₁.derivative ^ 2 + Δ * Δ.derivative ^ 2) +
          U₁ ^ 2 * (Z₁.derivative ^ 2 * Δ.derivative + Z₁.derivative * Δ.derivative ^ 2 + Δ.derivative ^ 3))
      rw [natDegree_X] at hXmul
      omega
    -- Combine both parts of `N₁ * D₂ + N₂ * D₁ = N₁ * (D₂ + D₁) + (N₂ + N₁) * D₁`.
    have hsplit_num : N₁ * D₂ + N₂ * D₁ = N₁ * (D₂ + D₁) + (N₂ + N₁) * D₁ := by
      have h2 : N₁ * D₁ + N₁ * D₁ = 0 := CharTwo.add_self_eq_zero _
      calc
        N₁ * D₂ + N₂ * D₁ = N₁ * D₂ + N₂ * D₁ + (N₁ * D₁ + N₁ * D₁) := by rw [h2, add_zero]
        _ = N₁ * (D₂ + D₁) + (N₂ + N₁) * D₁ := by ring
    rw [hsplit_num]
    have hN₁_deg : N₁.natDegree ≤ 3 * dZ + 2 * U₁.natDegree - 2 :=
      natDegree_appendixARtopNum_le hZ₁deg hU
    have hpart1 : (N₁ * (D₂ + D₁)).natDegree ≤ 4 * V₁.natDegree + 6 * dZ - 2 := by
      have hm := natDegree_mul_le (p := N₁) (q := D₂ + D₁)
      omega
    have hpart2 : ((N₂ + N₁) * D₁).natDegree ≤ 4 * V₁.natDegree + 6 * dZ - 2 := by
      have hm := natDegree_mul_le (p := N₂ + N₁) (q := D₁)
      omega
    have htot := (natDegree_add_le _ _).trans (max_le hpart1 hpart2)
    rw [hD12deg]; omega
  have heq := eq_neg_of_add_eq_zero_left hsum_zero
  rwa [CharTwo.neg_eq] at heq

end RationalSplitting

section FinalAppendixASignLaw

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- **Pairwise Appendix A Boundary Sign Law (`mobius_general_quad_appendixA_eq`):**
For `A₀ = A₁ * E²` (`Squarefree A₁`, `E ≠ 0`), `M = A₁ * E`, `A₁ * B₀ = U₁² + X V₁²` (`V₁ ≠ 0`),
and degree `n` satisfying `max(deg U₁, deg V₁) < deg M + n`:
if `F₁, F₂ : K[X]` have `F₁.natDegree = n`, `F₂.natDegree = n`, `F₁ ≠ 0`, `F₂ ≠ 0`,
`IsCoprime (M * F₁ + U₁) V₁`, `(M * V₁²) ∣ (F₁ - F₂)`, and
`(F₁ - F₂).degree < ((n - appendixAJ U₁ V₁ : ℕ) : WithBot ℕ)`, then:
`CP20.mobius (A₀ * F₁² + B₀) * psi (phiAppendixA M U₁ V₁ F₁) =
  CP20.mobius (A₀ * F₂² + B₀) * psi (phiAppendixA M U₁ V₁ F₂)`. -/
theorem mobius_general_quad_appendixA_eq {A₀ B₀ A₁ E U₁ V₁ F₁ F₂ : K[X]} {n : ℕ}
    (hA₀ : A₀ = A₁ * E ^ 2) (hA₁ : Squarefree A₁) (hE : E ≠ 0)
    (hA₁B₀ : A₁ * B₀ = U₁ ^ 2 + X * V₁ ^ 2) (hV₁ : V₁ ≠ 0)
    (hn : max U₁.natDegree V₁.natDegree < (A₁ * E).natDegree + n)
    (hF₁_deg : F₁.natDegree = n) (hF₁_ne : F₁ ≠ 0)
    (hF₂_deg : F₂.natDegree = n) (hF₂_ne : F₂ ≠ 0)
    (hcop₁ : IsCoprime (A₁ * E * F₁ + U₁) V₁)
    (hmod : (A₁ * E * V₁ ^ 2) ∣ (F₁ - F₂))
    (htop : (F₁ - F₂).degree < ((n - appendixAJ U₁ V₁ : ℕ) : WithBot ℕ)) :
    CP20.mobius (A₀ * F₁ ^ 2 + B₀) * psi (phiAppendixA (A₁ * E) U₁ V₁ F₁) =
      CP20.mobius (A₀ * F₂ ^ 2 + B₀) * psi (phiAppendixA (A₁ * E) U₁ V₁ F₂) := by
  set M := A₁ * E
  have hM : M ≠ 0 := mul_ne_zero hA₁.ne_zero hE
  set dZ := M.natDegree + n
  have hUlt : U₁.natDegree < dZ := lt_of_le_of_lt (le_max_left _ _) hn
  have hVlt : V₁.natDegree < dZ := lt_of_le_of_lt (le_max_right _ _) hn
  have hZ₁deg : (M * F₁).natDegree = dZ := by rw [natDegree_mul hM hF₁_ne, hF₁_deg]
  have hZ₂deg : (M * F₂).natDegree = dZ := by rw [natDegree_mul hM hF₂_ne, hF₂_deg]
  have hP₁deg : (M * F₁ + U₁).natDegree = dZ := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), hZ₁deg]
  have hP₂deg : (M * F₂ + U₁).natDegree = dZ := by
    rw [natDegree_add_eq_left_of_natDegree_lt (by omega), hZ₂deg]
  have hP₁ne : M * F₁ + U₁ ≠ 0 := fun h => by rw [h, natDegree_zero] at hP₁deg; omega
  have hP₂ne : M * F₂ + U₁ ≠ 0 := fun h => by rw [h, natDegree_zero] at hP₂deg; omega
  have hmodV2 : V₁ ^ 2 ∣ (F₁ - F₂) := (dvd_mul_left (V₁ ^ 2) M).trans hmod
  have hexact := mobius_general_quad_exact hA₀ hA₁ hA₁B₀ hmodV2
    (by rw [hP₁deg]; exact hVlt) (hP₁deg.trans hP₂deg.symm) hcop₁
  dsimp only at hexact
  rw [resInf_PV1_split hM hV₁ hF₁_ne hP₁ne, resInf_PV1_split hM hV₁ hF₂_ne hP₂ne] at hexact
  have hloc : resInf (M * V₁ ^ 2) (appendixAQloc M U₁ F₁) =
      resInf (M * V₁ ^ 2) (appendixAQloc M U₁ F₂) :=
    resInf_appendixAQloc_congr hmod
  have hZdiff : (M * F₁ - M * F₂).degree < ((dZ - appendixAJ U₁ V₁ : ℕ) : WithBot ℕ) := by
    rw [← mul_sub]
    by_cases h0 : F₁ - F₂ = 0
    · rw [h0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
    · have hFdiff_nat : (F₁ - F₂).natDegree < n - appendixAJ U₁ V₁ :=
        (natDegree_lt_iff_degree_lt h0).mpr htop
      have hne : M * (F₁ - F₂) ≠ 0 := mul_ne_zero hM h0
      rw [degree_eq_natDegree hne, natDegree_mul hM h0]
      exact_mod_cast (show M.natDegree + (F₁ - F₂).natDegree < dZ - appendixAJ U₁ V₁ by omega)
  have htop_eq : appendixARtop U₁ V₁ (M * F₁) = appendixARtop U₁ V₁ (M * F₂) :=
    appendixARtop_congr hV₁ hZ₁deg hZ₂deg hUlt hVlt hZdiff
  simp only [psi_add] at hexact
  rw [hloc, htop_eq] at hexact
  set c : ℤ := psi (resInf (M * V₁ ^ 2) (appendixAQloc M U₁ F₂)) *
    psi (appendixARtop U₁ V₁ (M * F₂))
  have hc_sq : c * c = 1 := by
    dsimp only [c]
    have h1 : psi (resInf (M * V₁ ^ 2) (appendixAQloc M U₁ F₂)) *
        psi (resInf (M * V₁ ^ 2) (appendixAQloc M U₁ F₂)) = 1 := by
      rw [← sq]; exact psi_sq_val _
    have h2 : psi (appendixARtop U₁ V₁ (M * F₂)) *
        psi (appendixARtop U₁ V₁ (M * F₂)) = 1 := by
      rw [← sq]; exact psi_sq_val _
    calc
      _ = (psi (resInf (M * V₁ ^ 2) (appendixAQloc M U₁ F₂)) *
            psi (resInf (M * V₁ ^ 2) (appendixAQloc M U₁ F₂))) *
          (psi (appendixARtop U₁ V₁ (M * F₂)) *
            psi (appendixARtop U₁ V₁ (M * F₂))) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := one_mul 1
  have hmul : (CP20.mobius (A₀ * F₁ ^ 2 + B₀) * psi (phiAppendixA M U₁ V₁ F₁)) * c =
      (CP20.mobius (A₀ * F₂ ^ 2 + B₀) * psi (phiAppendixA M U₁ V₁ F₂)) * c := by
    dsimp only [c]
    linear_combination hexact
  calc
    CP20.mobius (A₀ * F₁ ^ 2 + B₀) * psi (phiAppendixA M U₁ V₁ F₁)
        = (CP20.mobius (A₀ * F₁ ^ 2 + B₀) * psi (phiAppendixA M U₁ V₁ F₁)) * c * c := by
          rw [mul_assoc, hc_sq, mul_one]
    _ = (CP20.mobius (A₀ * F₂ ^ 2 + B₀) * psi (phiAppendixA M U₁ V₁ F₂)) * c * c := by
          rw [hmul]
    _ = CP20.mobius (A₀ * F₂ ^ 2 + B₀) * psi (phiAppendixA M U₁ V₁ F₂) := by
          rw [mul_assoc, hc_sq, mul_one]

/-- **Final Appendix A Boundary Sign Law (`mobius_general_quad_appendixA`):**
Fix `A₀ = A₁ * E²` (`Squarefree A₁`, `E ≠ 0`), `M = A₁ * E`, `A₁ * B₀ = U₁² + X V₁²` (`V₁ ≠ 0`),
degree `n` with `max(deg U₁, deg V₁) < deg M + n`, admissible residue class `r mod (M * V₁²)`
with `IsCoprime (M * r + U₁) V₁`, and top-coefficient target `T_top` fixing the top `J + 1`
coefficients (`J = max(0, 2 deg U₁ - 2 deg V₁ - 1)`).
Then there exists a constant `σ ∈ {1, -1}` depending only on the boundary class such that for
every `F : K[X]` in this boundary class (`F.natDegree = n`, `F ≠ 0`, `(M * V₁²) ∣ (F - r)`,
`(F - T_top).degree < n - J`):
`CP20.mobius (A₀ * F² + B₀) = σ * psi (phiAppendixA M U₁ V₁ F)`. -/
theorem mobius_general_quad_appendixA {A₀ B₀ A₁ E U₁ V₁ r T_top : K[X]} {n : ℕ}
    (hA₀ : A₀ = A₁ * E ^ 2) (hA₁ : Squarefree A₁) (hE : E ≠ 0)
    (hA₁B₀ : A₁ * B₀ = U₁ ^ 2 + X * V₁ ^ 2) (hV₁ : V₁ ≠ 0)
    (hn : max U₁.natDegree V₁.natDegree < (A₁ * E).natDegree + n)
    (hcop_r : IsCoprime (A₁ * E * r + U₁) V₁) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      ∀ F : K[X],
        F.natDegree = n → F ≠ 0 →
        (A₁ * E * V₁ ^ 2) ∣ (F - r) →
        (F - T_top).degree < ((n - appendixAJ U₁ V₁ : ℕ) : WithBot ℕ) →
        CP20.mobius (A₀ * F ^ 2 + B₀) = σ * psi (phiAppendixA (A₁ * E) U₁ V₁ F) := by
  let inClass (F : K[X]) : Prop :=
    F.natDegree = n ∧ F ≠ 0 ∧ (A₁ * E * V₁ ^ 2) ∣ (F - r) ∧
      (F - T_top).degree < ((n - appendixAJ U₁ V₁ : ℕ) : WithBot ℕ)
  by_cases hex : ∃ F₀ : K[X], inClass F₀
  · obtain ⟨F₀, hF₀_deg, hF₀_ne, hF₀_mod, hF₀_top⟩ := hex
    have hcop₀ : IsCoprime (A₁ * E * F₀ + U₁) V₁ := by
      have hdvd : V₁ ∣ ((A₁ * E * r + U₁) - (A₁ * E * F₀ + U₁)) := by
        have h1 : (A₁ * E * r + U₁) - (A₁ * E * F₀ + U₁) = -(A₁ * E * (F₀ - r)) := by ring
        rw [h1]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right
          ((dvd_pow_self V₁ (by decide : 2 ≠ 0)).trans ((dvd_mul_left (V₁ ^ 2) (A₁ * E)).trans hF₀_mod)) _)
      exact isCoprime_of_dvd_sub hcop_r hdvd
    set σ : ℤ := CP20.mobius (A₀ * F₀ ^ 2 + B₀) * psi (phiAppendixA (A₁ * E) U₁ V₁ F₀)
    refine ⟨σ, ?_, ?_⟩
    · have hsq_mul : Squarefree (A₁ * (A₀ * F₀ ^ 2 + B₀)) :=
        squarefree_mul_quad_of_isCoprime hA₀ hA₁B₀ hcop₀
      have hsq_Y : Squarefree (A₀ * F₀ ^ 2 + B₀) :=
        hsq_mul.squarefree_of_dvd (dvd_mul_left _ _)
      have hσsq : σ ^ 2 = 1 := by
        dsimp only [σ]
        rw [mul_pow, CP20.mobius_sq hsq_Y, psi_sq_val, mul_one]
      exact sq_eq_one_iff.mp hσsq
    · intro F hF_deg hF_ne hF_mod hF_top
      have hmod12 : (A₁ * E * V₁ ^ 2) ∣ (F₀ - F) := by
        have hsub : F₀ - F = (F₀ - r) - (F - r) := by ring
        rw [hsub]
        exact dvd_sub hF₀_mod hF_mod
      have htop12 : (F₀ - F).degree < ((n - appendixAJ U₁ V₁ : ℕ) : WithBot ℕ) := by
        have hsub : F₀ - F = (F₀ - T_top) - (F - T_top) := by ring
        rw [hsub]
        exact (degree_sub_le _ _).trans_lt (max_lt hF₀_top hF_top)
      have heq := mobius_general_quad_appendixA_eq hA₀ hA₁ hE hA₁B₀ hV₁ hn
        hF₀_deg hF₀_ne hF_deg hF_ne hcop₀ hmod12 htop12
      have hpsisq : psi (phiAppendixA (A₁ * E) U₁ V₁ F) * psi (phiAppendixA (A₁ * E) U₁ V₁ F) = 1 := by
        rw [← sq]; exact psi_sq_val _
      calc
        CP20.mobius (A₀ * F ^ 2 + B₀)
            = CP20.mobius (A₀ * F ^ 2 + B₀) *
                (psi (phiAppendixA (A₁ * E) U₁ V₁ F) * psi (phiAppendixA (A₁ * E) U₁ V₁ F)) := by
              rw [hpsisq, mul_one]
        _ = (CP20.mobius (A₀ * F ^ 2 + B₀) * psi (phiAppendixA (A₁ * E) U₁ V₁ F)) *
              psi (phiAppendixA (A₁ * E) U₁ V₁ F) := by ring
        _ = σ * psi (phiAppendixA (A₁ * E) U₁ V₁ F) := by rw [← heq]
  · refine ⟨1, Or.inl rfl, fun F hdeg hne hmod htop => (hex ⟨F, hdeg, hne, hmod, htop⟩).elim⟩

/-- **Top-level Appendix A theorem directly from coprime `(A₀, B₀)` with `B₀ / A₀` non-square:**
automatically extracts `A₀ = A₁ * E²` (`A₁` monic squarefree, `E ≠ 0`) and
`A₁ * B₀ = U₁² + X V₁²` (`V₁ ≠ 0`), and provides the sharp Appendix A boundary sign law. -/
theorem mobius_general_quad_appendixA_of_coprime {A₀ B₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀)
    (hnonsq : ¬ ∃ q : RatFunc K,
      algebraMap K[X] (RatFunc K) B₀ / algebraMap K[X] (RatFunc K) A₀ = q ^ 2) :
    ∃ A₁ E U₁ V₁ : K[X],
      A₁.Monic ∧ Squarefree A₁ ∧ E ≠ 0 ∧ V₁ ≠ 0 ∧
      A₀ = A₁ * E ^ 2 ∧ A₁ * B₀ = U₁ ^ 2 + X * V₁ ^ 2 ∧
      ∀ (n : ℕ) (r T_top : K[X]),
        max U₁.natDegree V₁.natDegree < (A₁ * E).natDegree + n →
        IsCoprime (A₁ * E * r + U₁) V₁ →
        ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
          ∀ F : K[X],
            F.natDegree = n → F ≠ 0 →
            (A₁ * E * V₁ ^ 2) ∣ (F - r) →
            (F - T_top).degree < ((n - appendixAJ U₁ V₁ : ℕ) : WithBot ℕ) →
            CP20.mobius (A₀ * F ^ 2 + B₀) = σ * psi (phiAppendixA (A₁ * E) U₁ V₁ F) := by
  obtain ⟨A₁, E, hmon, hsq₁, hE, hfac⟩ := exists_monic_squarefree_mul_sq hA₀
  obtain ⟨⟨U₁, V₁⟩, hdecomp, _⟩ := exists_unique_quad_decomp A₁ B₀
  have hV₁ : V₁ ≠ 0 := by
    intro h0
    apply hnonsq
    have hAB_decomp : A₀ * B₀ = (E * U₁) ^ 2 + X * (E * V₁) ^ 2 := by
      calc
        A₀ * B₀ = E ^ 2 * (A₁ * B₀) := by rw [hfac]; ring
        _ = E ^ 2 * (U₁ ^ 2 + X * V₁ ^ 2) := by rw [hdecomp]
        _ = (E * U₁) ^ 2 + X * (E * V₁) ^ 2 := by ring
    exact (decomp_v_eq_zero_iff_div_isSquare_ratFunc hA₀ hcop hAB_decomp).mp (by simp [h0])
  exact ⟨A₁, E, U₁, V₁, hmon, hsq₁, hE, hV₁, hfac, hdecomp,
    fun n r T_top hn hcop_r => mobius_general_quad_appendixA hfac hsq₁ hE hdecomp hV₁ hn hcop_r⟩

end FinalAppendixASignLaw

end Layer4AppendixA

end BHQ4

#print axioms BHQ4.p3_eq_e1_e2_e3
#print axioms BHQ4.berlekamp_eq_choose_add_invCube
#print axioms BHQ4.berlekamp_hasse_residue
#print axioms BHQ4.berlekamp_hasse_residue_base
#print axioms BHQ4.finiteBoundaryTerm_congr
#print axioms BHQ4.berlekamp_PQ_exact
#print axioms BHQ4.mobius_general_quad_formula
#print axioms BHQ4.mobius_general_quad_exact
#print axioms BHQ4.resInf_PV1_split
#print axioms BHQ4.resInf_appendixAQloc_congr
#print axioms BHQ4.appendixARtop_congr
#print axioms BHQ4.mobius_general_quad_appendixA_eq
#print axioms BHQ4.mobius_general_quad_appendixA
#print axioms BHQ4.mobius_general_quad_appendixA_of_coprime
