import BHQ4.Reciprocal
import BHQ4.Folding
import BHQ4.SignLaw
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic.FieldSimp

/-!
# General Inseparable Quadratics `Y = A₀ F² + B₀` (CP20-Q4 §10 & Appendix A)

This module provides a Lean formalization of the characteristic-2 algebraic
theorems underlying `CP20-Q4 §10` (extension to general inseparable quadratics
`Y = A₀ F² + B₀`) and `CP20-Q4 Appendix A` (characteristic-2 residue kernel
identity), together with the referee fix for the top-coefficient compression step:

1. **Squarefreeness and bad modulus `S₀` for `Y = A₀ F² + B₀`:**
   - Wronskian `wronskian A₀ B₀ := A₀ * B₀' + A₀' * B₀ = (A₀ * B₀)'`,
   - Exact derivative identity `A₀ * Y' + A₀' * Y = wronskian A₀ B₀`,
   - Any repeated factor `P ^ 2 ∣ Y` satisfies `P ^ 2 ∣ wronskian A₀ B₀` and hence
     `P ∣ A₀ * wronskian A₀ B₀`,
   - `IsCoprime Y (A₀ * wronskian A₀ B₀) → Squarefree Y`.
2. **Unique decomposition `A₀ * B₀ = u₀² + X * v₀²`, non-square criterion, and unique
   root modulo `L`:**
   - Existence and uniqueness of `(u₀, v₀)` via `exists_unique_char2_decomp_fintype`,
   - `wronskian A₀ B₀ = v₀ ^ 2`,
   - `v₀ = 0 ↔ ∃ R : K[X], A₀ * B₀ = R ^ 2`, and (when `A₀ ≠ 0`, in particular when
     `IsCoprime A₀ B₀`) equivalence with `B₀ / A₀` being a square in `RatFunc K`
     (and any fraction field of `K[X]`),
   - For monic squarefree `L` with `IsCoprime L A₀`: equivalence
     `L ∣ (A₀ * R ^ 2 + B₀) ↔ L ∣ (A₀ * R - u₀ - v₀ * sqrtMod L)` and existence/uniqueness
     of the canonical representative `quadRootMod A₀ B₀ L` of degree `< L.degree`.
3. **Modified reciprocal identity (`CP20-Q4 §10`):**
   - For `B = C ^ 2 + X * D ^ 2`, `w = A₀ * S`, `u = S * u₀`, `v = S * v₀`,
     `Squarefree (A * B)`, and `A * B ∣ (A₀ * R ^ 2 + B₀)`: existence of `Q` with
     `R * w * D - u * D - v * C = B * Q`,
   - Congruence modulo `A * w * D` (and `A * D`) without assuming `IsCoprime A D`:
     `(A * D) ∣ (B * Q - (R_A * w * D - u * D - v * C))`,
   - Local inverse modulo `D`: `D ∣ C * (C * Q - v)`, and under `IsCoprime C D`,
     `D ∣ (C * Q - v)` (generalizing `1 / C` to `v / C`),
   - Second-term `resInf` splitting (`CP20-Q4 §10`, `Q' = (R' S - f₀) / L`).
4. **Bateman–Horn singular-series local-factor cancellation (`CP20-Q4 §10` end):**
   - Exact finite-product identity over any finite prime set `S_primes` containing
     all monic irreducible factors of `A₀`:
     `(∏_{P ∈ S_primes, P ∤ A₀} (1 - |P|⁻¹)) * (∏_{P ∈ S_primes} (1 - |P|⁻¹)⁻¹) =
       ∏_{P ∣ A₀} (1 - |P|⁻¹)⁻¹`.
5. **Appendix A characteristic-2 residue kernel identity (`CP20-Q4 Appendix A`):**
   - Vanishing of the residue at infinity of any exact rational derivative:
     `resInf (G ^ 2) (N' * G - N * G') = 0` for all `G ≠ 0`,
   - Characteristic-2 quotient-rule identity for `(X * D * F'^2 / F)'`,
   - Exact `resInf` identity matching `CP20-Q4.tex` lines 436–440 (both polynomial
     and rational `D = u / v²`, `C = 1 / v²` forms).
6. **Referee fix for the `CP20-Q4 §10` top-coefficient compression step:**
   - Exact even/odd coefficient formulas for `B = C ^ 2 + X * D ^ 2`,
   - Fixing `D` and prescribing the top coefficients of `B` (degrees `≥ M`) is
     equivalent to uniquely prescribing the coefficients of `C` of degrees
     `≥ (M + 1) / 2` (given odd-degree compatibility with `D`),
   - The remaining valid `C` form an explicit affine subspace `C₀ + lowDegPoly K ((M + 1) / 2)`
     in bijection with `lowDegPoly K ((M + 1) / 2)` of exact cardinality `|K| ^ ((M + 1) / 2)`.
-/

noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid

namespace BHQ4

/-! ### 1. Squarefreeness and bad modulus `S₀` for `Y = A₀ * F ^ 2 + B₀` -/

section GeneralQuadraticSquarefree

variable {K : Type*} [Field K] [CharP K 2]

/-- The Wronskian `W₀ = A₀ * B₀' + A₀' * B₀` (equals `A₀ * B₀' - A₀' * B₀` in char 2). -/
def wronskian (A₀ B₀ : K[X]) : K[X] :=
  A₀ * B₀.derivative + A₀.derivative * B₀

omit [CharP K 2] in
/-- In characteristic 2, the Wronskian `A₀ * B₀' + A₀' * B₀` equals `(A₀ * B₀)'`. -/
theorem wronskian_eq_deriv_mul (A₀ B₀ : K[X]) :
    wronskian A₀ B₀ = (A₀ * B₀).derivative := by
  rw [wronskian, derivative_mul]
  ring

/-- Exact characteristic-2 derivative identity for `Y = A₀ * F ^ 2 + B₀`:
`A₀ * Y' + A₀' * Y = wronskian A₀ B₀`. -/
theorem wronskian_quad_eq (A₀ B₀ F : K[X]) :
    A₀ * (A₀ * F ^ 2 + B₀).derivative + A₀.derivative * (A₀ * F ^ 2 + B₀) =
      wronskian A₀ B₀ := by
  have hderiv : (A₀ * F ^ 2 + B₀).derivative = A₀.derivative * F ^ 2 + B₀.derivative := by
    rw [map_add, derivative_mul, deriv_sq_eq_zero, mul_zero, add_zero]
  rw [hderiv, wronskian]
  have h2 : A₀ * A₀.derivative * F ^ 2 + A₀ * A₀.derivative * F ^ 2 = 0 :=
    CharTwo.add_self_eq_zero (A₀ * A₀.derivative * F ^ 2)
  calc
    A₀ * (A₀.derivative * F ^ 2 + B₀.derivative) + A₀.derivative * (A₀ * F ^ 2 + B₀)
        = (A₀ * A₀.derivative * F ^ 2 + A₀ * A₀.derivative * F ^ 2) +
            (A₀ * B₀.derivative + A₀.derivative * B₀) := by ring
    _ = A₀ * B₀.derivative + A₀.derivative * B₀ := by rw [h2, zero_add]

/-- Any repeated factor `P ^ 2 ∣ A₀ * F ^ 2 + B₀` also satisfies `P ^ 2 ∣ wronskian A₀ B₀`. -/
theorem sq_dvd_wronskian_of_sq_dvd_quad {A₀ B₀ F P : K[X]}
    (hP : P ^ 2 ∣ A₀ * F ^ 2 + B₀) :
    P ^ 2 ∣ wronskian A₀ B₀ := by
  obtain ⟨Q, hQ⟩ := hP
  have hY' : (A₀ * F ^ 2 + B₀).derivative = P ^ 2 * Q.derivative := by
    rw [hQ, derivative_mul, deriv_sq_eq_zero, zero_mul, zero_add]
  rw [← wronskian_quad_eq A₀ B₀ F, hY', hQ]
  refine ⟨A₀ * Q.derivative + A₀.derivative * Q, ?_⟩
  ring

/-- Any repeated factor `P ^ 2 ∣ A₀ * F ^ 2 + B₀` divides the bad modulus `A₀ * W₀`. -/
theorem dvd_bad_modulus_of_sq_dvd_quad {A₀ B₀ F P : K[X]}
    (hP : P ^ 2 ∣ A₀ * F ^ 2 + B₀) :
    P ∣ A₀ * wronskian A₀ B₀ := by
  have h1 : P ∣ P ^ 2 := dvd_pow_self P (by decide : 2 ≠ 0)
  have h2 : P ∣ wronskian A₀ B₀ := h1.trans (sq_dvd_wronskian_of_sq_dvd_quad hP)
  exact dvd_mul_of_dvd_right h2 A₀

/-- If `Y = A₀ * F ^ 2 + B₀` is coprime to the bad modulus `A₀ * W₀`, then `Y` is squarefree. -/
theorem squarefree_quad_of_isCoprime_badMod {A₀ B₀ F : K[X]}
    (hcop : IsCoprime (A₀ * F ^ 2 + B₀) (A₀ * wronskian A₀ B₀)) :
    Squarefree (A₀ * F ^ 2 + B₀) := by
  intro r hr
  have hr2 : r ^ 2 ∣ A₀ * F ^ 2 + B₀ := by rwa [sq]
  have hrY : r ∣ A₀ * F ^ 2 + B₀ := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hr2
  have hrBad : r ∣ A₀ * wronskian A₀ B₀ := dvd_bad_modulus_of_sq_dvd_quad hr2
  obtain ⟨a, b, hab⟩ := hcop
  have hr1 : r ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right hrY a) (dvd_mul_of_dvd_right hrBad b)
  exact isUnit_of_dvd_one hr1

/-- Even stronger: coprimality of `Y = A₀ * F ^ 2 + B₀` with `wronskian A₀ B₀` already implies
`Squarefree Y`. -/
theorem squarefree_quad_of_isCoprime_wronskian {A₀ B₀ F : K[X]}
    (hcop : IsCoprime (A₀ * F ^ 2 + B₀) (wronskian A₀ B₀)) :
    Squarefree (A₀ * F ^ 2 + B₀) := by
  intro r hr
  have hr2 : r ^ 2 ∣ A₀ * F ^ 2 + B₀ := by rwa [sq]
  have hrY : r ∣ A₀ * F ^ 2 + B₀ := (dvd_pow_self r (by decide : 2 ≠ 0)).trans hr2
  have hrW : r ∣ wronskian A₀ B₀ :=
    (dvd_pow_self r (by decide : 2 ≠ 0)).trans (sq_dvd_wronskian_of_sq_dvd_quad hr2)
  obtain ⟨a, b, hab⟩ := hcop
  have hr1 : r ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right hrY a) (dvd_mul_of_dvd_right hrW b)
  exact isUnit_of_dvd_one hr1

end GeneralQuadraticSquarefree

/-! ### 2. Unique decomposition `A₀ * B₀ = u₀² + X * v₀²`, non-square criterion, and `quadRootMod` -/

section GeneralQuadraticDecomp

variable {K : Type*} [Field K] [CharP K 2]

/-- Over a finite field `K` of characteristic 2, `A₀ * B₀` admits a unique decomposition
`A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2`. -/
theorem exists_unique_quad_decomp [Fintype K] (A₀ B₀ : K[X]) :
    ∃! p : K[X] × K[X], A₀ * B₀ = p.1 ^ 2 + X * p.2 ^ 2 :=
  exists_unique_char2_decomp_fintype (A₀ * B₀)

/-- In characteristic 2, if `A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2`, then
`wronskian A₀ B₀ = v₀ ^ 2`. -/
theorem wronskian_eq_sq_of_decomp {A₀ B₀ u₀ v₀ : K[X]}
    (hdecomp : A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2) :
    wronskian A₀ B₀ = v₀ ^ 2 := by
  rw [wronskian_eq_deriv_mul, hdecomp, deriv_char2_decomp]

/-- For `A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2`, we have `v₀ = 0` iff `A₀ * B₀` is a square in `K[X]`. -/
theorem decomp_v_eq_zero_iff_exists_sq {A₀ B₀ u₀ v₀ : K[X]}
    (hdecomp : A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2) :
    v₀ = 0 ↔ ∃ R : K[X], A₀ * B₀ = R ^ 2 := by
  constructor
  · intro hv
    refine ⟨u₀, ?_⟩
    rw [hdecomp, hv, zero_pow (by decide), mul_zero, add_zero]
  · rintro ⟨R, hR⟩
    have hdiff : (R + u₀) ^ 2 + X * v₀ ^ 2 = 0 := by
      rw [CharTwo.add_sq]
      have hsum : R ^ 2 + (u₀ ^ 2 + X * v₀ ^ 2) = 0 := by
        rw [← hR, ← hdecomp, CharTwo.add_self_eq_zero]
      calc
        R ^ 2 + u₀ ^ 2 + X * v₀ ^ 2 = R ^ 2 + (u₀ ^ 2 + X * v₀ ^ 2) := by ring
        _ = 0 := hsum
    exact ((char2_sq_add_X_mul_sq_eq_zero_iff (R + u₀) v₀).mp hdiff).2

/-- Consequently, `wronskian A₀ B₀ = 0` iff `A₀ * B₀` is a square in `K[X]`. -/
theorem wronskian_eq_zero_iff_exists_sq {A₀ B₀ u₀ v₀ : K[X]}
    (hdecomp : A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2) :
    wronskian A₀ B₀ = 0 ↔ ∃ R : K[X], A₀ * B₀ = R ^ 2 := by
  rw [wronskian_eq_sq_of_decomp hdecomp, sq_eq_zero_iff,
    decomp_v_eq_zero_iff_exists_sq hdecomp]

/-- In any fraction field `F` of `K[X]`, assuming `A₀ ≠ 0` and `A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2`,
`A₀ * B₀` is a square in `K[X]` iff `B₀ / A₀` is a square in `F`. -/
theorem exists_sq_mul_iff_div_isSquare_fractionRing {F : Type*} [Field F] [Algebra K[X] F]
    [IsFractionRing K[X] F] {A₀ B₀ u₀ v₀ : K[X]} (hA₀ : A₀ ≠ 0)
    (hdecomp : A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2) :
    (∃ R : K[X], A₀ * B₀ = R ^ 2) ↔
      ∃ q : F, algebraMap K[X] F B₀ / algebraMap K[X] F A₀ = q ^ 2 := by
  have hA₀F : algebraMap K[X] F A₀ ≠ 0 := by
    intro h0
    exact hA₀ (IsFractionRing.injective K[X] F (by simpa using h0))
  constructor
  · rintro ⟨R, hR⟩
    refine ⟨algebraMap K[X] F R / algebraMap K[X] F A₀, ?_⟩
    rw [div_pow, ← map_pow, ← hR, map_mul, sq]
    field_simp [hA₀F]
  · rintro ⟨q, hq⟩
    obtain ⟨P, Q, hQmem, hqeq⟩ := IsFractionRing.div_surjective (A := K[X]) q
    have hQ : Q ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hQmem
    have hQF : algebraMap K[X] F Q ≠ 0 := by
      intro h0
      exact hQ (IsFractionRing.injective K[X] F (by simpa using h0))
    have hEqF : algebraMap K[X] F (B₀ * Q ^ 2) = algebraMap K[X] F (A₀ * P ^ 2) := by
      rw [map_mul, map_mul, map_pow, map_pow]
      have h1 : algebraMap K[X] F B₀ / algebraMap K[X] F A₀ =
          (algebraMap K[X] F P / algebraMap K[X] F Q) ^ 2 := by
        rw [hqeq, hq]
      rw [div_pow] at h1
      have h2 := (div_eq_div_iff hA₀F (pow_ne_zero 2 hQF)).mp h1
      linear_combination h2
    have hEq : B₀ * Q ^ 2 = A₀ * P ^ 2 := IsFractionRing.injective K[X] F hEqF
    have hmul : A₀ * B₀ * Q ^ 2 = (A₀ * P) ^ 2 := by
      calc
        A₀ * B₀ * Q ^ 2 = A₀ * (B₀ * Q ^ 2) := by ring
        _ = A₀ * (A₀ * P ^ 2) := by rw [hEq]
        _ = (A₀ * P) ^ 2 := by ring
    have hdiff : (A₀ * P + u₀ * Q) ^ 2 + X * (v₀ * Q) ^ 2 = 0 := by
      have h1 : (A₀ * P + u₀ * Q) ^ 2 = (A₀ * P) ^ 2 + u₀ ^ 2 * Q ^ 2 := by
        rw [CharTwo.add_sq]
        ring
      have h2 : X * (v₀ * Q) ^ 2 = X * (v₀ ^ 2 * Q ^ 2) := by
        ring
      rw [h1, h2]
      have hsum : (A₀ * P) ^ 2 + (u₀ ^ 2 + X * v₀ ^ 2) * Q ^ 2 = 0 := by
        rw [← hdecomp, ← hmul, CharTwo.add_self_eq_zero]
      calc
        (A₀ * P) ^ 2 + u₀ ^ 2 * Q ^ 2 + X * (v₀ ^ 2 * Q ^ 2)
            = (A₀ * P) ^ 2 + (u₀ ^ 2 + X * v₀ ^ 2) * Q ^ 2 := by ring
        _ = 0 := hsum
    have hvQ : v₀ * Q = 0 :=
      ((char2_sq_add_X_mul_sq_eq_zero_iff (A₀ * P + u₀ * Q) (v₀ * Q)).mp hdiff).2
    have hv : v₀ = 0 := (mul_eq_zero.mp hvQ).resolve_right hQ
    exact (decomp_v_eq_zero_iff_exists_sq hdecomp).mp hv

/-- Specialization to `RatFunc K` with `IsCoprime A₀ B₀`:
`v₀ = 0` iff `B₀ / A₀` is a square in the rational function field `RatFunc K`. -/
theorem decomp_v_eq_zero_iff_div_isSquare_ratFunc {A₀ B₀ u₀ v₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (_hcop : IsCoprime A₀ B₀)
    (hdecomp : A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2) :
    v₀ = 0 ↔ ∃ q : RatFunc K,
      algebraMap K[X] (RatFunc K) B₀ / algebraMap K[X] (RatFunc K) A₀ = q ^ 2 :=
  (decomp_v_eq_zero_iff_exists_sq hdecomp).trans
    (exists_sq_mul_iff_div_isSquare_fractionRing (F := RatFunc K) hA₀ hdecomp)

end GeneralQuadraticDecomp

section GeneralQuadraticModL

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
/-- Core algebraic identity linking `A₀ * R ^ 2 + B₀` and `A₀ * R - u₀ - v₀ * r` in char 2. -/
theorem char2_linear_root_sq_identity {A₀ B₀ u₀ v₀ R r : K[X]}
    (hdecomp : A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2) :
    (A₀ * R - u₀ - v₀ * r) ^ 2 =
      A₀ * (A₀ * R ^ 2 + B₀) + v₀ ^ 2 * (r ^ 2 + X) := by
  have hsq : (A₀ * R - u₀ - v₀ * r) ^ 2 = A₀ ^ 2 * R ^ 2 + u₀ ^ 2 + v₀ ^ 2 * r ^ 2 := by
    rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, CharTwo.add_sq, CharTwo.add_sq,
      mul_pow, mul_pow]
  rw [hsq]
  have h2Xv2 : X * v₀ ^ 2 + X * v₀ ^ 2 = 0 := CharTwo.add_self_eq_zero (X * v₀ ^ 2)
  calc
    A₀ ^ 2 * R ^ 2 + u₀ ^ 2 + v₀ ^ 2 * r ^ 2
        = A₀ ^ 2 * R ^ 2 + u₀ ^ 2 + v₀ ^ 2 * r ^ 2 + (X * v₀ ^ 2 + X * v₀ ^ 2) := by
            rw [h2Xv2, add_zero]
    _ = A₀ ^ 2 * R ^ 2 + (u₀ ^ 2 + X * v₀ ^ 2) + v₀ ^ 2 * (r ^ 2 + X) := by ring
    _ = A₀ ^ 2 * R ^ 2 + A₀ * B₀ + v₀ ^ 2 * (r ^ 2 + X) := by rw [← hdecomp]
    _ = A₀ * (A₀ * R ^ 2 + B₀) + v₀ ^ 2 * (r ^ 2 + X) := by ring

/-- When `L` is monic, squarefree, and coprime to `A₀`, divisibility
`L ∣ (A₀ * R ^ 2 + B₀)` is equivalent to the linear congruence
`L ∣ (A₀ * R - u₀ - v₀ * sqrtMod L)`. -/
theorem dvd_quad_iff_dvd_linear_sqrtMod {A₀ B₀ u₀ v₀ L : K[X]}
    (hdecomp : A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2)
    (hL : L.Monic) (hsq : Squarefree L) (hcop : IsCoprime L A₀) (R : K[X]) :
    L ∣ (A₀ * R ^ 2 + B₀) ↔ L ∣ (A₀ * R - u₀ - v₀ * sqrtMod L) := by
  have hr : L ∣ ((sqrtMod L) ^ 2 + X) := sqrtMod_dvd hL hsq
  have hid := char2_linear_root_sq_identity (R := R) (r := sqrtMod L) hdecomp
  constructor
  · intro hQ
    have hsq_dvd : L ∣ (A₀ * R - u₀ - v₀ * sqrtMod L) ^ 2 := by
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_right hQ A₀) (dvd_mul_of_dvd_right hr (v₀ ^ 2))
    exact dvd_of_squarefree_dvd_sq hsq hsq_dvd
  · intro hlin
    have hsq_dvd : L ∣ (A₀ * R - u₀ - v₀ * sqrtMod L) ^ 2 := by
      rw [sq]
      exact dvd_mul_of_dvd_left hlin _
    have hprod_dvd : L ∣ A₀ * (A₀ * R ^ 2 + B₀) := by
      have hsub : A₀ * (A₀ * R ^ 2 + B₀) =
          (A₀ * R - u₀ - v₀ * sqrtMod L) ^ 2 - v₀ ^ 2 * ((sqrtMod L) ^ 2 + X) := by
        linear_combination -hid
      rw [hsub]
      exact dvd_sub hsq_dvd (dvd_mul_of_dvd_right hr (v₀ ^ 2))
    exact hcop.dvd_of_dvd_mul_left hprod_dvd

/-- Existence and uniqueness of the remainder representative `R_L` (`deg R_L < deg L`)
satisfying `L ∣ (A₀ * R_L ^ 2 + B₀)` for monic squarefree `L` coprime to `A₀`. -/
theorem existsUnique_quadRootMod {A₀ B₀ L : K[X]}
    (hL : L.Monic) (hsq : Squarefree L) (hcop : IsCoprime L A₀) :
    ∃! R : K[X], R.degree < L.degree ∧ L ∣ (A₀ * R ^ 2 + B₀) := by
  obtain ⟨⟨u₀, v₀⟩, hdecomp, _⟩ := exists_unique_quad_decomp A₀ B₀
  have ⟨a, b, hab⟩ := hcop
  let T : K[X] := u₀ + v₀ * sqrtMod L
  let R₀ : K[X] := (b * T) % L
  have hR₀deg : R₀.degree < L.degree := Polynomial.degree_mod_lt (b * T) hL.ne_zero
  have hR₀lin : L ∣ (A₀ * R₀ - u₀ - v₀ * sqrtMod L) := by
    have hmod_dvd : L ∣ (b * T - R₀) := by
      refine ⟨(b * T) / L, ?_⟩
      have h := EuclideanDomain.div_add_mod (b * T) L
      exact (eq_sub_of_add_eq h).symm
    have heq : A₀ * R₀ - u₀ - v₀ * sqrtMod L =
        -A₀ * (b * T - R₀) - L * (a * T) := by
      have h1 : A₀ * b = 1 - a * L := by linear_combination hab
      calc
        A₀ * R₀ - u₀ - v₀ * sqrtMod L = A₀ * R₀ - T := by dsimp [T]; ring
        _ = -A₀ * (b * T - R₀) + (A₀ * b - 1) * T := by ring
        _ = -A₀ * (b * T - R₀) + ((1 - a * L) - 1) * T := by rw [h1]
        _ = -A₀ * (b * T - R₀) - L * (a * T) := by ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_right hmod_dvd (-A₀)) (dvd_mul_right L (a * T))
  have hR₀dvd : L ∣ (A₀ * R₀ ^ 2 + B₀) :=
    (dvd_quad_iff_dvd_linear_sqrtMod hdecomp hL hsq hcop R₀).mpr hR₀lin
  refine ⟨R₀, ⟨hR₀deg, hR₀dvd⟩, ?_⟩
  rintro R ⟨hRdeg, hRdvd⟩
  have hRlin : L ∣ (A₀ * R - u₀ - v₀ * sqrtMod L) :=
    (dvd_quad_iff_dvd_linear_sqrtMod hdecomp hL hsq hcop R).mp hRdvd
  have hdiff_mul : L ∣ A₀ * (R - R₀) := by
    have hsub := dvd_sub hRlin hR₀lin
    rwa [show (A₀ * R - u₀ - v₀ * sqrtMod L) - (A₀ * R₀ - u₀ - v₀ * sqrtMod L) =
        A₀ * (R - R₀) by ring] at hsub
  have hdiff : L ∣ (R - R₀) := hcop.dvd_of_dvd_mul_left hdiff_mul
  have hlt : (R - R₀).degree < L.degree :=
    (degree_sub_le R R₀).trans_lt (max_lt hRdeg hR₀deg)
  by_contra hne
  exact (not_le_of_gt hlt) (degree_le_of_dvd hdiff (sub_ne_zero.mpr hne))

/-- The canonical root representative `R_L` of `A₀ * R ^ 2 + B₀ ≡ 0 (mod L)` with
`deg R_L < deg L`, when `L` is monic, squarefree, and coprime to `A₀`. -/
def quadRootMod (A₀ B₀ L : K[X]) : K[X] :=
  if h : L.Monic ∧ Squarefree L ∧ IsCoprime L A₀ then
    (existsUnique_quadRootMod (A₀ := A₀) (B₀ := B₀) h.1 h.2.1 h.2.2).exists.choose
  else 0

theorem quadRootMod_spec {A₀ B₀ L : K[X]}
    (hL : L.Monic) (hsq : Squarefree L) (hcop : IsCoprime L A₀) :
    (quadRootMod A₀ B₀ L).degree < L.degree ∧
      L ∣ (A₀ * (quadRootMod A₀ B₀ L) ^ 2 + B₀) := by
  unfold quadRootMod
  rw [dite_eq_left ⟨hL, hsq, hcop⟩]
  exact (existsUnique_quadRootMod (A₀ := A₀) (B₀ := B₀) hL hsq hcop).exists.choose_spec

theorem quadRootMod_degree_lt {A₀ B₀ L : K[X]}
    (hL : L.Monic) (hsq : Squarefree L) (hcop : IsCoprime L A₀) :
    (quadRootMod A₀ B₀ L).degree < L.degree :=
  (quadRootMod_spec hL hsq hcop).1

theorem quadRootMod_dvd {A₀ B₀ L : K[X]}
    (hL : L.Monic) (hsq : Squarefree L) (hcop : IsCoprime L A₀) :
    L ∣ (A₀ * (quadRootMod A₀ B₀ L) ^ 2 + B₀) :=
  (quadRootMod_spec hL hsq hcop).2

theorem quadRootMod_linear_dvd {A₀ B₀ u₀ v₀ L : K[X]}
    (hdecomp : A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2)
    (hL : L.Monic) (hsq : Squarefree L) (hcop : IsCoprime L A₀) :
    L ∣ (A₀ * quadRootMod A₀ B₀ L - u₀ - v₀ * sqrtMod L) :=
  (dvd_quad_iff_dvd_linear_sqrtMod hdecomp hL hsq hcop _).mp (quadRootMod_dvd hL hsq hcop)

/-- Congruence characterization of `L ∣ (A₀ * R ^ 2 + B₀)` via `quadRootMod A₀ B₀ L`. -/
theorem dvd_quad_iff_dvd_sub_quadRootMod {A₀ B₀ L : K[X]}
    (hL : L.Monic) (hsq : Squarefree L) (hcop : IsCoprime L A₀) (R : K[X]) :
    L ∣ (A₀ * R ^ 2 + B₀) ↔ L ∣ (R - quadRootMod A₀ B₀ L) := by
  obtain ⟨⟨u₀, v₀⟩, hdecomp, _⟩ := exists_unique_quad_decomp A₀ B₀
  rw [dvd_quad_iff_dvd_linear_sqrtMod hdecomp hL hsq hcop R]
  have hRL := quadRootMod_linear_dvd hdecomp hL hsq hcop
  constructor
  · intro hR
    have hmul : L ∣ A₀ * (R - quadRootMod A₀ B₀ L) := by
      have hsub := dvd_sub hR hRL
      rwa [show (A₀ * R - u₀ - v₀ * sqrtMod L) -
          (A₀ * quadRootMod A₀ B₀ L - u₀ - v₀ * sqrtMod L) =
          A₀ * (R - quadRootMod A₀ B₀ L) by ring] at hsub
    exact hcop.dvd_of_dvd_mul_left hmul
  · intro hsub
    have hmul : L ∣ A₀ * (R - quadRootMod A₀ B₀ L) := dvd_mul_of_dvd_right hsub A₀
    have heq : A₀ * R - u₀ - v₀ * sqrtMod L =
        A₀ * (R - quadRootMod A₀ B₀ L) +
          (A₀ * quadRootMod A₀ B₀ L - u₀ - v₀ * sqrtMod L) := by ring
    rw [heq]
    exact dvd_add hmul hRL

end GeneralQuadraticModL

/-! ### 3. General modified reciprocal identity (`CP20-Q4 §10`) -/

section GeneralReciprocal

/-- Existence of the modified reciprocal quotient `Q` in characteristic 2:
if `A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2`, `B = C ^ 2 + X * D ^ 2`, `Squarefree (A * B)`,
and `A * B ∣ (A₀ * R ^ 2 + B₀)`, then with `w = A₀ * S`, `u = S * u₀`, `v = S * v₀`,
we have `B ∣ (R * w * D - u * D - v * C)`. -/
theorem dvd_general_reciprocal_num {K : Type*} [Field K] [CharP K 2]
    {A₀ B₀ u₀ v₀ S A B C D R : K[X]}
    (hdecomp : A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2)
    (hB : B = C ^ 2 + X * D ^ 2)
    (hsqAB : Squarefree (A * B))
    (hroot : A * B ∣ (A₀ * R ^ 2 + B₀)) :
    let w := A₀ * S
    let u := S * u₀
    let v := S * v₀
    B ∣ (R * w * D - u * D - v * C) := by
  intro w u v
  have hsqB : Squarefree B := hsqAB.squarefree_of_dvd (dvd_mul_left B A)
  have hBroot : B ∣ (A₀ * R ^ 2 + B₀) := (dvd_mul_left B A).trans hroot
  have hsq_id : (R * w * D - u * D - v * C) ^ 2 =
      S ^ 2 * D ^ 2 * A₀ * (A₀ * R ^ 2 + B₀) + S ^ 2 * v₀ ^ 2 * B := by
    have h1 : (R * w * D - u * D - v * C) ^ 2 =
        R ^ 2 * w ^ 2 * D ^ 2 + u ^ 2 * D ^ 2 + v ^ 2 * C ^ 2 := by
      rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, CharTwo.add_sq, CharTwo.add_sq]
      ring
    have hC2 : C ^ 2 = B + X * D ^ 2 := by
      have h2X : X * D ^ 2 + X * D ^ 2 = 0 := CharTwo.add_self_eq_zero (X * D ^ 2)
      calc
        C ^ 2 = C ^ 2 + (X * D ^ 2 + X * D ^ 2) := by rw [h2X, add_zero]
        _ = (C ^ 2 + X * D ^ 2) + X * D ^ 2 := by ring
        _ = B + X * D ^ 2 := by rw [← hB]
    rw [h1, hC2]
    dsimp only [w, u, v]
    rw [mul_pow, mul_pow, mul_pow]
    calc
      R ^ 2 * (A₀ ^ 2 * S ^ 2) * D ^ 2 + S ^ 2 * u₀ ^ 2 * D ^ 2 +
          S ^ 2 * v₀ ^ 2 * (B + X * D ^ 2)
          = S ^ 2 * D ^ 2 * (A₀ ^ 2 * R ^ 2 + (u₀ ^ 2 + X * v₀ ^ 2)) +
              S ^ 2 * v₀ ^ 2 * B := by ring
      _ = S ^ 2 * D ^ 2 * (A₀ ^ 2 * R ^ 2 + A₀ * B₀) + S ^ 2 * v₀ ^ 2 * B := by
            rw [← hdecomp]
      _ = S ^ 2 * D ^ 2 * A₀ * (A₀ * R ^ 2 + B₀) + S ^ 2 * v₀ ^ 2 * B := by ring
  have hB_dvd_sq : B ∣ (R * w * D - u * D - v * C) ^ 2 := by
    rw [hsq_id]
    exact dvd_add (dvd_mul_of_dvd_right hBroot _) (dvd_mul_left B _)
  -- Deduce `B ∣ (R * w * D - u * D - v * C)` from `Squarefree B`
  by_cases hB0 : B = 0
  · subst hB0
    simpa [sq] using hB_dvd_sq
  by_cases hN0 : R * w * D - u * D - v * C = 0
  · rw [hN0]
    exact dvd_zero B
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hB0 hN0,
    Multiset.le_iff_subset ((squarefree_iff_nodup_normalizedFactors hB0).mp hsqB)]
  intro P hP
  obtain ⟨hPirr, hPmon, hPdvdB⟩ := (Polynomial.mem_normalizedFactors_iff hB0).mp hP
  have hPdvdN : P ∣ (R * w * D - u * D - v * C) :=
    (irreducible_iff_prime.mp hPirr).dvd_of_dvd_pow (hPdvdB.trans hB_dvd_sq)
  exact (Polynomial.mem_normalizedFactors_iff hN0).mpr ⟨hPirr, hPmon, hPdvdN⟩

/-- Part (a1) of the modified reciprocal identity (`CP20-Q4 §10`):
if `A ∣ (R - R_A)` and `R * w * D - u * D - v * C = B * Q`, then
`(A * w * D) ∣ (B * Q - (R_A * w * D - u * D - v * C))` (no `IsCoprime A D` needed). -/
theorem general_reciprocal_mod_AwD {R_ring : Type*} [CommRing R_ring]
    {A B C D R R_A w u v Q : R_ring}
    (hcong : A ∣ (R - R_A))
    (hQ : R * w * D - u * D - v * C = B * Q) :
    (A * w * D) ∣ (B * Q - (R_A * w * D - u * D - v * C)) := by
  obtain ⟨K₁, hK₁⟩ := hcong
  refine ⟨K₁, ?_⟩
  calc
    B * Q - (R_A * w * D - u * D - v * C)
        = (R * w * D - u * D - v * C) - (R_A * w * D - u * D - v * C) := by rw [← hQ]
    _ = (R - R_A) * w * D := by ring
    _ = (A * K₁) * w * D := by rw [hK₁]
    _ = A * w * D * K₁ := by ring

/-- Part (a2) of the modified reciprocal identity (`CP20-Q4 §10`):
`(A * D) ∣ (B * Q - (R_A * w * D - u * D - v * C))`. -/
theorem general_reciprocal_mod_AD {R_ring : Type*} [CommRing R_ring]
    {A B C D R R_A w u v Q : R_ring}
    (hcong : A ∣ (R - R_A))
    (hQ : R * w * D - u * D - v * C = B * Q) :
    (A * D) ∣ (B * Q - (R_A * w * D - u * D - v * C)) := by
  have h1 := general_reciprocal_mod_AwD hcong hQ
  have h2 : A * D ∣ A * w * D := ⟨w, by ring⟩
  exact h2.trans h1

/-- Part (b1) of the modified reciprocal identity (`CP20-Q4 §10`):
in characteristic 2, if `B = C ^ 2 + X * D ^ 2` and `R * w * D - u * D - v * C = B * Q`,
then `D ∣ (C * (C * Q - v))`. -/
theorem general_reciprocal_mul_C {K : Type*} [Field K] [CharP K 2]
    {B C D R w u v Q : K[X]}
    (hB : B = C ^ 2 + X * D ^ 2)
    (hQ : R * w * D - u * D - v * C = B * Q) :
    D ∣ (C * (C * Q - v)) := by
  refine ⟨R * w - u - X * D * Q, ?_⟩
  have h2vC : v * C + v * C = 0 := CharTwo.add_self_eq_zero (v * C)
  have hEq : C ^ 2 * Q = R * w * D - u * D - v * C - X * D ^ 2 * Q := by
    have hBQ : (C ^ 2 + X * D ^ 2) * Q = R * w * D - u * D - v * C := by
      rw [← hB, ← hQ]
    linear_combination hBQ
  calc
    C * (C * Q - v) = C ^ 2 * Q - v * C := by ring
    _ = (R * w * D - u * D - v * C - X * D ^ 2 * Q) - v * C := by rw [hEq]
    _ = D * (R * w - u - X * D * Q) - (v * C + v * C) := by ring
    _ = D * (R * w - u - X * D * Q) := by rw [h2vC, sub_zero]

/-- Part (b2) of the modified reciprocal identity (`CP20-Q4 §10`):
under `IsCoprime C D`, `D ∣ (C * Q - v)` (i.e., `Q ≡ v * C⁻¹ (mod D)`). -/
theorem general_reciprocal_mod_D {K : Type*} [Field K] [CharP K 2]
    {B C D R w u v Q : K[X]}
    (hB : B = C ^ 2 + X * D ^ 2)
    (hQ : R * w * D - u * D - v * C = B * Q)
    (hcop : IsCoprime C D) :
    D ∣ (C * Q - v) :=
  hcop.symm.dvd_of_dvd_mul_left (general_reciprocal_mul_C hB hQ)

/-- Combined `CP20-Q4 §10` modified reciprocal theorem:
from `A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2`, `B = C ^ 2 + X * D ^ 2`, `Squarefree (A * B)`,
`IsCoprime (A * B) (A₀ * S)`, `A * B ∣ (A₀ * R ^ 2 + B₀)`, and `A ∣ (R - R_A)`,
there exists `Q : K[X]` satisfying `R * w * D - u * D - v * C = B * Q` together with:
1. `(A * w * D) ∣ (B * Q - (R_A * w * D - u * D - v * C))` and
   `(A * D) ∣ (B * Q - (R_A * w * D - u * D - v * C))`,
2. `D ∣ (C * (C * Q - v))`,
3. `IsCoprime C D` (automatically from `Squarefree B` when `B ≠ 0`) and `D ∣ (C * Q - v)`. -/
theorem general_reciprocal_identity {K : Type*} [Field K] [CharP K 2]
    {A₀ B₀ u₀ v₀ S A B C D R R_A : K[X]}
    (hdecomp : A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2)
    (hB : B = C ^ 2 + X * D ^ 2)
    (hB0 : B ≠ 0)
    (hsqAB : Squarefree (A * B))
    (_hcop_w : IsCoprime (A * B) (A₀ * S))
    (hroot : A * B ∣ (A₀ * R ^ 2 + B₀))
    (hcong : A ∣ (R - R_A)) :
    let w := A₀ * S
    let u := S * u₀
    let v := S * v₀
    ∃ Q : K[X],
      R * w * D - u * D - v * C = B * Q ∧
      (A * w * D) ∣ (B * Q - (R_A * w * D - u * D - v * C)) ∧
      (A * D) ∣ (B * Q - (R_A * w * D - u * D - v * C)) ∧
      D ∣ (C * (C * Q - v)) ∧
      D ∣ (C * Q - v) := by
  intro w u v
  obtain ⟨Q, hQ⟩ := dvd_general_reciprocal_num (S := S) hdecomp hB hsqAB hroot
  have hQ' : R * w * D - u * D - v * C = B * Q := hQ
  have hsqB : Squarefree B := hsqAB.squarefree_of_dvd (dvd_mul_left B A)
  have hcopCD : IsCoprime C D := by
    rw [hB] at hsqB hB0
    exact (squarefree_char2_decomp_iff C D hB0).mp hsqB
  exact ⟨Q, hQ',
    general_reciprocal_mod_AwD hcong hQ',
    general_reciprocal_mod_AD hcong hQ',
    general_reciprocal_mul_C hB hQ',
    general_reciprocal_mod_D hB hQ' hcopCD⟩

end GeneralReciprocal

/-! ### 4. Bateman–Horn singular-series local-factor cancellation (`CP20-Q4 §10` end) -/

section BatemanHornSingularSeries

/-- Pure finite-product cancellation in any field `F`:
for any `s : Finset α`, predicate `p`, and `f : α → F` nonvanishing on `s`,
`(∏_{x ∈ s, ¬ p x} f x) * (∏_{x ∈ s} (f x)⁻¹) = ∏_{x ∈ s, p x} (f x)⁻¹`. -/
theorem finset_prod_filter_not_mul_inv {α F : Type*} [Field F]
    (s : Finset α) (p : α → Prop) (f : α → F)
    (hf : ∀ x ∈ s, f x ≠ 0) :
    (∏ x ∈ s.filter (fun x => ¬ p x), f x) * (∏ x ∈ s, (f x)⁻¹) =
      ∏ x ∈ s.filter p, (f x)⁻¹ := by
  have hsplit : ∏ x ∈ s, (f x)⁻¹ =
      (∏ x ∈ s.filter p, (f x)⁻¹) * (∏ x ∈ s.filter (fun x => ¬ p x), (f x)⁻¹) :=
    (Finset.prod_filter_mul_prod_filter_not s p (fun x => (f x)⁻¹)).symm
  rw [hsplit]
  have hcancel :
      (∏ x ∈ s.filter (fun x => ¬ p x), f x) *
        (∏ x ∈ s.filter (fun x => ¬ p x), (f x)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun x hx => ?_
    exact mul_inv_cancel₀ (hf x (Finset.mem_filter.mp hx).1)
  calc
    (∏ x ∈ s.filter (fun x => ¬ p x), f x) *
        ((∏ x ∈ s.filter p, (f x)⁻¹) * (∏ x ∈ s.filter (fun x => ¬ p x), (f x)⁻¹))
        = (∏ x ∈ s.filter p, (f x)⁻¹) *
            ((∏ x ∈ s.filter (fun x => ¬ p x), f x) *
              (∏ x ∈ s.filter (fun x => ¬ p x), (f x)⁻¹)) := by ring
    _ = (∏ x ∈ s.filter p, (f x)⁻¹) * 1 := by rw [hcancel]
    _ = ∏ x ∈ s.filter p, (f x)⁻¹ := mul_one _

/-- Polynomial norm `|P| = |K| ^ deg(P)` in `ℝ`. -/
def polyNorm (K : Type*) [Semiring K] [Fintype K] (P : K[X]) : ℝ :=
  (Fintype.card K : ℝ) ^ P.natDegree

/-- Bateman–Horn local Euler factor `1 - |P|⁻¹` for a polynomial `P ∈ K[X]`. -/
def eulerLocalFactor (K : Type*) [Semiring K] [Fintype K] (P : K[X]) : ℝ :=
  1 - (polyNorm K P)⁻¹

theorem polyNorm_gt_one {K : Type*} [Field K] [Fintype K] {P : K[X]}
    (hdeg : 0 < P.natDegree) :
    (1 : ℝ) < polyNorm K P := by
  unfold polyNorm
  have hcard : (1 : ℝ) < (Fintype.card K : ℝ) := by
    have h1 : 1 < Fintype.card K := Fintype.one_lt_card
    exact_mod_cast h1
  exact one_lt_pow₀ hcard hdeg.ne'

theorem eulerLocalFactor_pos {K : Type*} [Field K] [Fintype K] {P : K[X]}
    (hdeg : 0 < P.natDegree) :
    0 < eulerLocalFactor K P := by
  unfold eulerLocalFactor
  have hgt : (1 : ℝ) < polyNorm K P := polyNorm_gt_one hdeg
  have hinv : (polyNorm K P)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  linarith

theorem eulerLocalFactor_ne_zero {K : Type*} [Field K] [Fintype K] {P : K[X]}
    (hdeg : 0 < P.natDegree) :
    eulerLocalFactor K P ≠ 0 :=
  (eulerLocalFactor_pos hdeg).ne'

/-- Finite-product cancellation for `eulerLocalFactor K` on any finite set of
nonconstant polynomials `S_primes`. -/
theorem bateman_horn_local_factor_cancel {K : Type*} [Field K] [Fintype K]
    (A₀ : K[X]) (S_primes : Finset K[X])
    (hdeg : ∀ P ∈ S_primes, 0 < P.natDegree) :
    (∏ P ∈ S_primes.filter (fun P => ¬ P ∣ A₀), eulerLocalFactor K P) *
      (∏ P ∈ S_primes, (eulerLocalFactor K P)⁻¹) =
      ∏ P ∈ S_primes.filter (fun P => P ∣ A₀), (eulerLocalFactor K P)⁻¹ :=
  finset_prod_filter_not_mul_inv S_primes (fun P => P ∣ A₀) (eulerLocalFactor K)
    (fun P hP => eulerLocalFactor_ne_zero (hdeg P hP))

/-- Exact Bateman–Horn singular-series constant simplification (`CP20-Q4 §10` end):
for any finite set `S_primes` of monic irreducible polynomials containing all monic
irreducible factors of `A₀` (`A₀ ≠ 0`),
`(∏_{P ∈ S_primes, P ∤ A₀} (1 - |P|⁻¹)) * (∏_{P ∈ S_primes} (1 - |P|⁻¹)⁻¹) =
  ∏_{P ∣ A₀} (1 - |P|⁻¹)⁻¹`. -/
theorem bateman_horn_singular_series_eq {K : Type*} [Field K] [Fintype K]
    {A₀ : K[X]} (hA₀ : A₀ ≠ 0) (S_primes : Finset K[X])
    (hprime : ∀ P ∈ S_primes, Irreducible P ∧ P.Monic)
    (hsub : (normalizedFactors A₀).toFinset ⊆ S_primes) :
    (∏ P ∈ S_primes.filter (fun P => ¬ P ∣ A₀), eulerLocalFactor K P) *
      (∏ P ∈ S_primes, (eulerLocalFactor K P)⁻¹) =
      ∏ P ∈ (normalizedFactors A₀).toFinset, (eulerLocalFactor K P)⁻¹ := by
  have hdeg : ∀ P ∈ S_primes, 0 < P.natDegree := by
    intro P hP
    by_contra h0
    have hdeg0 : P.natDegree = 0 := by omega
    have hPirr : Irreducible P := (hprime P hP).1
    have hc0 : P.coeff 0 ≠ 0 := by
      intro hc
      apply hPirr.ne_zero
      rw [eq_C_of_natDegree_eq_zero hdeg0, hc, map_zero]
    have hunit : IsUnit P := by
      rw [eq_C_of_natDegree_eq_zero hdeg0]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
    exact hPirr.not_isUnit hunit
  rw [bateman_horn_local_factor_cancel A₀ S_primes hdeg]
  have hfilt : S_primes.filter (fun P => P ∣ A₀) = (normalizedFactors A₀).toFinset := by
    ext P
    simp only [Finset.mem_filter, Multiset.mem_toFinset,
      Polynomial.mem_normalizedFactors_iff hA₀]
    constructor
    · rintro ⟨hPS, hPdvd⟩
      exact ⟨(hprime P hPS).1, (hprime P hPS).2, hPdvd⟩
    · rintro ⟨hPirr, hPmon, hPdvd⟩
      have hmem : P ∈ (normalizedFactors A₀).toFinset := by
        rw [Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hA₀]
        exact ⟨hPirr, hPmon, hPdvd⟩
      exact ⟨hsub hmem, hPdvd⟩
  rw [hfilt]

end BatemanHornSingularSeries

/-! ### 5. Appendix A characteristic-2 residue kernel identity (`CP20-Q4` Appendix A) -/

section AppendixAResidueKernel

variable {K : Type} [Field K]

/-- Adding a multiple of the denominator does not change `resInf`. -/
theorem resInf_add_mul_left {F : K[X]} (hF : F ≠ 0) (A Q : K[X]) :
    resInf F (A + F * Q) = resInf F A := by
  symm
  rw [← atInfinity_iff_eq_resInf hF]
  obtain ⟨R, hd, hdeg, hc⟩ := atInfinity_resInf hF A
  refine ⟨R, ?_, hdeg, hc⟩
  rw [show A + F * Q - R = (A - R) + F * Q by ring]
  exact dvd_add hd (dvd_mul_right F Q)

/-- Cancelling a common nonzero factor on the right in `resInf (F * G) (A * G) = resInf F A`. -/
theorem resInf_mul_right_cancel {F G : K[X]} (hF : F ≠ 0) (hG : G ≠ 0) (A : K[X]) :
    resInf (F * G) (A * G) = resInf F A := by
  have hFG : F * G ≠ 0 := mul_ne_zero hF hG
  symm
  rw [← atInfinity_iff_eq_resInf hFG]
  by_cases hFn : F.natDegree = 0
  · -- `F` is a nonzero constant, so `resInf F A = 0` and `(F * G) ∣ (A * G)`.
    have hFunit : IsUnit F := by
      rw [eq_C_of_natDegree_eq_zero hFn]
      have hc0 : F.coeff 0 ≠ 0 := by
        intro hc
        apply hF
        rw [eq_C_of_natDegree_eq_zero hFn, hc, map_zero]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
    have hres0 : resInf F A = 0 := by
      have hd : F ∣ A := hFunit.dvd
      have hmod : A % F = 0 := EuclideanDomain.mod_eq_zero.mpr hd
      simp [resInf, hmod]
    rw [hres0]
    refine ⟨0, ?_, ?_, by simp⟩
    · rw [sub_zero]
      exact mul_dvd_mul hFunit.dvd dvd_rfl
    · rw [degree_zero]
      exact WithBot.bot_lt_coe _
  · have hFpos : 0 < F.natDegree := Nat.pos_of_ne_zero hFn
    obtain ⟨R, hd, hdeg, hc⟩ := atInfinity_resInf hF A
    obtain ⟨hdeg_lt, hcoeff⟩ := CP20.Roots.top_product (G := G) hFpos hdeg
    refine ⟨R * G, ?_, ?_, ?_⟩
    · rw [← sub_mul]
      exact mul_dvd_mul hd dvd_rfl
    · rw [natDegree_mul hF hG]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast hdeg_lt)
    · rw [natDegree_mul hF hG, leadingCoeff_mul, hcoeff, hc]
      ring

/-- Cancelling a common nonzero factor on the left in `resInf (G * F) (G * A) = resInf F A`. -/
theorem resInf_mul_left_cancel {F G : K[X]} (hF : F ≠ 0) (hG : G ≠ 0) (A : K[X]) :
    resInf (G * F) (G * A) = resInf F A := by
  rw [mul_comm G F, mul_comm G A]
  exact resInf_mul_right_cancel hF hG A

/-- Second-term residue splitting from `CP20-Q4 §10` (lines 354–355):
if `R' * S - f₀ = L * Q'` with `S ≠ 0` and `L ≠ 0`, then in characteristic 2,
`resInf L (h * R') = resInf (S * L) (h * f₀) + resInf S (h * Q')` and
`S ∣ (L * Q' + f₀)`. -/
theorem general_reciprocal_second_term_resInf [CharP K 2]
    {S L f₀ R' Q' h : K[X]} (hS : S ≠ 0) (hL : L ≠ 0)
    (hQ' : R' * S - f₀ = L * Q') :
    resInf L (h * R') = resInf (S * L) (h * f₀) + resInf S (h * Q') ∧
      S ∣ (L * Q' + f₀) := by
  have hSL : S * L ≠ 0 := mul_ne_zero hS hL
  have hEq : S * (h * R') = h * f₀ + (h * Q') * L := by
    have h1 : R' * S = f₀ + L * Q' := by linear_combination hQ'
    calc
      S * (h * R') = h * (R' * S) := by ring
      _ = h * (f₀ + L * Q') := by rw [h1]
      _ = h * f₀ + (h * Q') * L := by ring
  constructor
  · calc
      resInf L (h * R') = resInf (S * L) (S * (h * R')) :=
        (resInf_mul_left_cancel hL hS (h * R')).symm
      _ = resInf (S * L) (h * f₀ + (h * Q') * L) := by rw [hEq]
      _ = resInf (S * L) (h * f₀) + resInf (S * L) ((h * Q') * L) :=
        resInf_add hSL _ _
      _ = resInf (S * L) (h * f₀) + resInf S (h * Q') := by
        rw [resInf_mul_right_cancel hS hL (h * Q')]
  · refine ⟨R', ?_⟩
    rw [CharTwo.sub_eq_add] at hQ'
    have h2f : f₀ + f₀ = 0 := CharTwo.add_self_eq_zero f₀
    calc
      L * Q' + f₀ = (R' * S + f₀) + f₀ := by rw [← hQ']
      _ = R' * S + (f₀ + f₀) := by ring
      _ = S * R' := by rw [h2f, add_zero, mul_comm]

/-- **Vanishing of the residue at infinity of any exact rational derivative** (valid over
any field `K`, for all `N, G : K[X]` with `G ≠ 0`):
`resInf (G ^ 2) (N' * G - N * G') = 0`. -/
theorem resInf_total_deriv_eq_zero {G : K[X]} (hG : G ≠ 0) (N : K[X]) :
    resInf (G ^ 2) (N.derivative * G - N * G.derivative) = 0 := by
  have hG2 : G ^ 2 ≠ 0 := pow_ne_zero 2 hG
  set Q := N / G
  set R := N % G
  have hN : N = G * Q + R := (EuclideanDomain.div_add_mod N G).symm
  have hRdeg : R.degree < G.degree := Polynomial.degree_mod_lt N hG
  have hsplit : N.derivative * G - N * G.derivative =
      (R.derivative * G - R * G.derivative) + G ^ 2 * Q.derivative := by
    have hdN : N.derivative = G.derivative * Q + G * Q.derivative + R.derivative := by
      rw [hN, map_add, derivative_mul]
    rw [hdN, hN]
    ring
  rw [hsplit, resInf_add_mul_left hG2]
  set M := R.derivative * G - R * G.derivative
  have hdegG2 : (G ^ 2).natDegree = 2 * G.natDegree := by
    rw [natDegree_pow]
  by_cases hR0 : R = 0
  · have hM0 : M = 0 := by simp [M, hR0]
    rw [hM0, resInf_zero]
  · have hRltG : R.natDegree < G.natDegree := by
      rw [degree_eq_natDegree hR0, degree_eq_natDegree hG] at hRdeg
      exact_mod_cast hRdeg
    have hGpos : 1 ≤ G.natDegree := by omega
    have h1 : (R.derivative * G).natDegree ≤ 2 * G.natDegree - 2 := by
      by_cases hRd0 : R.derivative = 0
      · simp [hRd0]
      · have hRd : R.derivative.natDegree ≤ R.natDegree - 1 := natDegree_derivative_le R
        have hRpos : 1 ≤ R.natDegree := by
          by_contra h0
          have hR0' : R.natDegree = 0 := by omega
          rw [eq_C_of_natDegree_eq_zero hR0', derivative_C] at hRd0
          exact hRd0 rfl
        have hmul := natDegree_mul_le (p := R.derivative) (q := G)
        omega
    have h2 : (R * G.derivative).natDegree ≤ 2 * G.natDegree - 2 := by
      by_cases hGd0 : G.derivative = 0
      · simp [hGd0]
      · have hGd : G.derivative.natDegree ≤ G.natDegree - 1 := natDegree_derivative_le G
        have hmul := natDegree_mul_le (p := R) (q := G.derivative)
        omega
    have hM_nat : M.natDegree ≤ 2 * G.natDegree - 2 :=
      (natDegree_sub_le _ _).trans (max_le h1 h2)
    have hM_deg : M.degree < ((G ^ 2).natDegree : WithBot ℕ) := by
      rw [hdegG2]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast (show M.natDegree < 2 * G.natDegree by omega))
    have hM_lt_top : M.natDegree < (G ^ 2).natDegree - 1 := by
      rw [hdegG2]; omega
    symm
    rw [← atInfinity_iff_eq_resInf hG2]
    refine ⟨M, by simp, hM_deg, ?_⟩
    rw [mul_zero, coeff_eq_zero_of_natDegree_lt hM_lt_top]

/-- Characteristic-2 additive form of `resInf_total_deriv_eq_zero`:
`resInf (G ^ 2) (N' * G + N * G') = 0`. -/
theorem resInf_total_deriv_add_eq_zero [CharP K 2] {G : K[X]} (hG : G ≠ 0) (N : K[X]) :
    resInf (G ^ 2) (N.derivative * G + N * G.derivative) = 0 := by
  simpa [CharTwo.sub_eq_add] using resInf_total_deriv_eq_zero hG N

/-- Characteristic-2 numerator derivative for Appendix A (`CP20-Q4.tex` line 439):
`(X * D * F' ^ 2)' = (D + X * D') * F' ^ 2`. -/
theorem appendixA_deriv_num_eq [CharP K 2] (D F : K[X]) :
    (X * D * F.derivative ^ 2).derivative = (D + X * D.derivative) * F.derivative ^ 2 := by
  rw [derivative_mul, deriv_sq_eq_zero, mul_zero, add_zero, derivative_mul, derivative_X, one_mul]

/-- Characteristic-2 quotient-rule numerator identity for `(X * D * F'^2 / F)'`
(`CP20-Q4.tex` lines 436–439):
`(X * D * F'^2)' * F + (X * D * F'^2) * F' = (D + X * D') * F'^2 * F + X * D * F'^3`. -/
theorem appendixA_quotient_deriv_identity [CharP K 2] (D F : K[X]) :
    (X * D * F.derivative ^ 2).derivative * F + (X * D * F.derivative ^ 2) * F.derivative =
      (D + X * D.derivative) * F.derivative ^ 2 * F + X * D * F.derivative ^ 3 := by
  rw [appendixA_deriv_num_eq]
  ring

/-- Core Appendix A residue identity (`CP20-Q4.tex` line 439):
`[X * D' * F'^2 / F + X * D * F'^3 / F^2] = [D * F'^2 / F]`. -/
theorem appendixA_resInf_kernel_eq [CharP K 2] (D F : K[X]) (hF : F ≠ 0) :
    resInf (F ^ 2) (X * D.derivative * F.derivative ^ 2 * F + X * D * F.derivative ^ 3) =
      resInf F (D * F.derivative ^ 2) := by
  have hF2 : F ^ 2 ≠ 0 := pow_ne_zero 2 hF
  have hzero := resInf_total_deriv_add_eq_zero hF (X * D * F.derivative ^ 2)
  rw [appendixA_quotient_deriv_identity] at hzero
  have hsplit : (D + X * D.derivative) * F.derivative ^ 2 * F + X * D * F.derivative ^ 3 =
      (D * F.derivative ^ 2) * F +
        (X * D.derivative * F.derivative ^ 2 * F + X * D * F.derivative ^ 3) := by ring
  rw [hsplit, resInf_add hF2, sq, resInf_mul_right_cancel hF hF, ← sq] at hzero
  have heq := eq_neg_of_add_eq_zero_right hzero
  rwa [CharTwo.neg_eq] at heq

/-- Full Appendix A `Φ(F)` residue identity (`CP20-Q4.tex` lines 436–439) for polynomial `D, C`:
`[X * D' * F'^2 / F + X * C * F'^3 / F + X * D * F'^3 / F^2] = [D * F'^2 / F + X * C * F'^3 / F]`. -/
theorem appendixA_resInf_Phi_eq [CharP K 2] (D C F : K[X]) (hF : F ≠ 0) :
    resInf (F ^ 2)
        (X * D.derivative * F.derivative ^ 2 * F +
          X * C * F.derivative ^ 3 * F +
          X * D * F.derivative ^ 3) =
      resInf F (D * F.derivative ^ 2 + X * C * F.derivative ^ 3) := by
  have hF2 : F ^ 2 ≠ 0 := pow_ne_zero 2 hF
  have hregroup :
      X * D.derivative * F.derivative ^ 2 * F +
          X * C * F.derivative ^ 3 * F +
          X * D * F.derivative ^ 3 =
        (X * D.derivative * F.derivative ^ 2 * F + X * D * F.derivative ^ 3) +
          (X * C * F.derivative ^ 3) * F := by ring
  rw [hregroup, resInf_add hF2, appendixA_resInf_kernel_eq D F hF,
    show F ^ 2 = F * F by ring, resInf_mul_right_cancel hF hF, resInf_add hF]

/-- Full Appendix A `Φ(F)` residue identity (`CP20-Q4.tex` lines 383 & 436–439) for the
actual rational functions `D = u / v²`, `C = 1 / v²` (`v ≠ 0`, noting `(v²)' = 0` in char 2):
`resInf (v² F²) (X u' F'² F + X F'³ F + X u F'³) = resInf (v² F) (u F'² + X F'³)`. -/
theorem appendixA_resInf_Phi_rat_eq [CharP K 2] (u v F : K[X])
    (hv : v ≠ 0) (hF : F ≠ 0) :
    resInf (v ^ 2 * F ^ 2)
        (X * u.derivative * F.derivative ^ 2 * F +
          X * F.derivative ^ 3 * F +
          X * u * F.derivative ^ 3) =
      resInf (v ^ 2 * F) (u * F.derivative ^ 2 + X * F.derivative ^ 3) := by
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  have hG : v ^ 2 * F ≠ 0 := mul_ne_zero hv2 hF
  have hG2 : (v ^ 2 * F) ^ 2 ≠ 0 := pow_ne_zero 2 hG
  have hv2F2 : v ^ 2 * F ^ 2 ≠ 0 := mul_ne_zero hv2 (pow_ne_zero 2 hF)
  have hzero := resInf_total_deriv_add_eq_zero hG (X * u * F.derivative ^ 2)
  have hG' : (v ^ 2 * F).derivative = v ^ 2 * F.derivative := by
    rw [derivative_mul, deriv_sq_eq_zero, zero_mul, zero_add]
  have hnum : (X * u * F.derivative ^ 2).derivative * (v ^ 2 * F) +
      (X * u * F.derivative ^ 2) * (v ^ 2 * F).derivative =
      v ^ 2 * ((u * F.derivative ^ 2) * F +
        (X * u.derivative * F.derivative ^ 2 * F + X * u * F.derivative ^ 3)) := by
    rw [appendixA_deriv_num_eq, hG']
    ring
  have hden : (v ^ 2 * F) ^ 2 = v ^ 2 * (v ^ 2 * F ^ 2) := by ring
  rw [hnum, hden, resInf_mul_left_cancel hv2F2 hv2, resInf_add hv2F2] at hzero
  have hcancelF : resInf (v ^ 2 * F ^ 2) (u * F.derivative ^ 2 * F) =
      resInf (v ^ 2 * F) (u * F.derivative ^ 2) := by
    rw [show v ^ 2 * F ^ 2 = (v ^ 2 * F) * F by ring]
    exact resInf_mul_right_cancel hG hF (u * F.derivative ^ 2)
  rw [hcancelF] at hzero
  have hker : resInf (v ^ 2 * F ^ 2)
      (X * u.derivative * F.derivative ^ 2 * F + X * u * F.derivative ^ 3) =
      resInf (v ^ 2 * F) (u * F.derivative ^ 2) := by
    have heq := eq_neg_of_add_eq_zero_right hzero
    rwa [CharTwo.neg_eq] at heq
  have hregroup :
      X * u.derivative * F.derivative ^ 2 * F +
          X * F.derivative ^ 3 * F +
          X * u * F.derivative ^ 3 =
        (X * u.derivative * F.derivative ^ 2 * F + X * u * F.derivative ^ 3) +
          (X * F.derivative ^ 3) * F := by ring
  rw [hregroup, resInf_add hv2F2, hker,
    show v ^ 2 * F ^ 2 = (v ^ 2 * F) * F by ring,
    resInf_mul_right_cancel hG hF (X * F.derivative ^ 3),
    resInf_add hG]

end AppendixAResidueKernel

/-! ### 6. Referee fix for the `CP20-Q4 §10` top-coefficient compression step -/

section TopCoefficientCompression

section CoeffFormulas

variable {K : Type*} [Field K] [CharP K 2]

/-- In characteristic 2, `(C ^ 2).coeff (2 * k) = (C.coeff k) ^ 2`. -/
theorem coeff_sq_even (C : K[X]) (k : ℕ) :
    (C ^ 2).coeff (2 * k) = (C.coeff k) ^ 2 := by
  induction C using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [CharTwo.add_sq, coeff_add, ihp, ihq, coeff_add, CharTwo.add_sq]
  | monomial n a =>
    rw [sq, monomial_mul_monomial, coeff_monomial, coeff_monomial, ← sq]
    have hiff : n + n = 2 * k ↔ n = k := by omega
    by_cases h : n = k
    · subst h; simp [two_mul]
    · have h' : n + n ≠ 2 * k := by omega
      simp [h, h']

/-- In characteristic 2, all odd-degree coefficients of `C ^ 2` vanish. -/
theorem coeff_sq_odd (C : K[X]) (k : ℕ) :
    (C ^ 2).coeff (2 * k + 1) = 0 := by
  induction C using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [CharTwo.add_sq, coeff_add, ihp, ihq, add_zero]
  | monomial n a =>
    rw [sq, monomial_mul_monomial, coeff_monomial]
    have hne : n + n ≠ 2 * k + 1 := by omega
    simp [hne]

/-- Even-degree coefficients of `C ^ 2 + X * D ^ 2` come solely from `C`. -/
theorem coeff_char2_decomp_even (C D : K[X]) (k : ℕ) :
    (C ^ 2 + X * D ^ 2).coeff (2 * k) = (C.coeff k) ^ 2 := by
  rw [coeff_add, coeff_sq_even]
  cases k with
  | zero =>
    rw [Nat.mul_zero, coeff_X_mul_zero, add_zero]
  | succ m =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, coeff_X_mul, coeff_sq_odd, add_zero]

/-- Odd-degree coefficients of `C ^ 2 + X * D ^ 2` come solely from `D`. -/
theorem coeff_char2_decomp_odd (C D : K[X]) (k : ℕ) :
    (C ^ 2 + X * D ^ 2).coeff (2 * k + 1) = (D.coeff k) ^ 2 := by
  rw [coeff_add, coeff_sq_odd, zero_add, coeff_X_mul, coeff_sq_even]

/-- Frobenius injectivity on `K` in characteristic 2: `a ^ 2 = b ^ 2 ↔ a = b`. -/
theorem char2_sq_eq_sq_iff (a b : K) : a ^ 2 = b ^ 2 ↔ a = b := by
  constructor
  · intro h
    have h0 : (a + b) ^ 2 = 0 := by
      rw [CharTwo.add_sq, h, CharTwo.add_self_eq_zero]
    have hab : a + b = 0 := sq_eq_zero_iff.mp h0
    have heq := eq_neg_of_add_eq_zero_left hab
    rwa [CharTwo.neg_eq] at heq
  · rintro rfl; rfl

/-- **Top-coefficient equivalence for fixed `D`:**
matching all coefficients of `B = C ^ 2 + X * D ^ 2` of degree `≥ M` against a base
`B₀ = C₀ ^ 2 + X * D ^ 2` is equivalent to matching all coefficients of `C` of degree
`≥ (M + 1) / 2` against `C₀`. -/
theorem char2_decomp_top_coeffs_iff (C C₀ D : K[X]) (M : ℕ) :
    (∀ i, M ≤ i → (C ^ 2 + X * D ^ 2).coeff i = (C₀ ^ 2 + X * D ^ 2).coeff i) ↔
      (∀ k, (M + 1) / 2 ≤ k → C.coeff k = C₀.coeff k) := by
  constructor
  · intro h k hk
    have h2k : M ≤ 2 * k := by omega
    have he := h (2 * k) h2k
    rw [coeff_char2_decomp_even, coeff_char2_decomp_even] at he
    exact (char2_sq_eq_sq_iff _ _).mp he
  · intro h i hi
    rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [← two_mul, coeff_char2_decomp_even, coeff_char2_decomp_even]
      have hk : (M + 1) / 2 ≤ k := by omega
      rw [h k hk]
    · rw [coeff_char2_decomp_odd, coeff_char2_decomp_odd]

/-- Degree-difference reformulation of `char2_decomp_top_coeffs_iff`:
`deg((C ^ 2 + X * D ^ 2) - (C₀ ^ 2 + X * D ^ 2)) < M ↔ deg(C - C₀) < (M + 1) / 2`. -/
theorem char2_decomp_sub_degree_lt_iff (C C₀ D : K[X]) (M : ℕ) :
    ((C ^ 2 + X * D ^ 2) - (C₀ ^ 2 + X * D ^ 2)).degree < (M : WithBot ℕ) ↔
      (C - C₀).degree < (((M + 1) / 2 : ℕ) : WithBot ℕ) := by
  simp only [degree_lt_iff_coeff_zero, coeff_sub, sub_eq_zero]
  exact char2_decomp_top_coeffs_iff C C₀ D M

end CoeffFormulas

section FiniteFieldAffineFiber

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- **Existence of the affine subspace for arbitrary compatible top-coefficient target `B_target`:**
over a finite field `K` of characteristic 2, given a fixed `D`, a threshold `M`, and any
target polynomial `B_target` whose odd-degree coefficients of degree `≥ M` agree with `X * D ^ 2`,
there exists a canonical base `C₀` (determined uniquely on degrees `≥ (M + 1) / 2`) such that
the polynomials `C` matching `B_target` on all degrees `≥ M` are precisely the affine subspace
`{C₀ + Δ : Δ ∈ lowDegPoly K ((M + 1) / 2)}`. -/
theorem char2_decomp_top_coeffs_affine_subspace (D B_target : K[X]) (M : ℕ)
    (hodd : ∀ k, M ≤ 2 * k + 1 → B_target.coeff (2 * k + 1) = (D.coeff k) ^ 2) :
    ∃ C₀ : K[X],
      (∀ C : K[X],
        (∀ i, M ≤ i → (C ^ 2 + X * D ^ 2).coeff i = B_target.coeff i) ↔
          ∃ Δ ∈ lowDegPoly K ((M + 1) / 2), C = C₀ + Δ) := by
  obtain ⟨⟨C₀, D₀⟩, hB_target, _⟩ := exists_unique_char2_decomp_fintype B_target
  refine ⟨C₀, fun C => ?_⟩
  have hstep :
      (∀ i, M ≤ i → (C ^ 2 + X * D ^ 2).coeff i = B_target.coeff i) ↔
        (∀ i, M ≤ i → (C ^ 2 + X * D ^ 2).coeff i = (C₀ ^ 2 + X * D ^ 2).coeff i) := by
    constructor
    · intro h i hi
      rw [h i hi]
      rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul, hB_target, coeff_char2_decomp_even, coeff_char2_decomp_even]
      · rw [coeff_char2_decomp_odd, hodd k hi]
    · intro h i hi
      rw [h i hi]
      rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul, hB_target, coeff_char2_decomp_even, coeff_char2_decomp_even]
      · rw [coeff_char2_decomp_odd, hodd k hi]
  rw [hstep, ← degree_lt_iff_coeff_zero_sub, char2_decomp_sub_degree_lt_iff]
  · constructor
    · intro hlt
      refine ⟨C - C₀, mem_lowDegPoly.mpr hlt, by ring⟩
    · rintro ⟨Δ, hΔ, rfl⟩
      simpa [add_sub_cancel_left] using mem_lowDegPoly.mp hΔ
where
  degree_lt_iff_coeff_zero_sub (P Q : K[X]) (m : ℕ) :
      (P - Q).degree < (m : WithBot ℕ) ↔ ∀ i, m ≤ i → P.coeff i = Q.coeff i := by
    simp only [degree_lt_iff_coeff_zero, coeff_sub, sub_eq_zero]

/-- The finite fiber of `C ∈ lowDegPoly K K_C` whose `B = C ^ 2 + X * D ^ 2` matches
the top coefficients of `B₀ = C₀ ^ 2 + X * D ^ 2` on all degrees `≥ M`. -/
def topCoeffFiber (K : Type) [Field K] [Fintype K]
    (C₀ D : K[X]) (M K_C : ℕ) : Finset K[X] :=
  (lowDegPoly K K_C).filter fun C =>
    ∀ i, M ≤ i → (C ^ 2 + X * D ^ 2).coeff i = (C₀ ^ 2 + X * D ^ 2).coeff i

/-- Explicit affine-subspace identification of `topCoeffFiber`:
when `C₀ ∈ lowDegPoly K K_C` and `(M + 1) / 2 ≤ K_C`, the fiber equals the translate
`C₀ + lowDegPoly K ((M + 1) / 2)`. -/
theorem topCoeffFiber_eq_affine_image {C₀ D : K[X]} {M K_C : ℕ}
    (hC₀ : C₀ ∈ lowDegPoly K K_C) (hM : (M + 1) / 2 ≤ K_C) :
    topCoeffFiber K C₀ D M K_C =
      (lowDegPoly K ((M + 1) / 2)).image (fun Δ => C₀ + Δ) := by
  ext C
  simp only [topCoeffFiber, Finset.mem_filter, Finset.mem_image]
  have hiff : (∀ i, M ≤ i → (C ^ 2 + X * D ^ 2).coeff i = (C₀ ^ 2 + X * D ^ 2).coeff i) ↔
      C - C₀ ∈ lowDegPoly K ((M + 1) / 2) := by
    rw [mem_lowDegPoly, ← char2_decomp_sub_degree_lt_iff C C₀ D M,
      degree_lt_iff_coeff_zero]
    simp only [coeff_sub, sub_eq_zero]
  constructor
  · rintro ⟨_, htop⟩
    exact ⟨C - C₀, hiff.mp htop, add_sub_cancel _ _⟩
  · rintro ⟨Δ, hΔ, rfl⟩
    have hΔ_KC : Δ ∈ lowDegPoly K K_C := by
      rw [mem_lowDegPoly] at hΔ ⊢
      exact hΔ.trans_le (by exact_mod_cast hM)
    refine ⟨lowDegPoly_add hC₀ hΔ_KC, hiff.mpr ?_⟩
    simpa [add_sub_cancel_left] using hΔ

/-- Exact cardinality of the top-coefficient fiber (`|K| ^ ((M + 1) / 2)`), showing that
prescribing the top `J` coefficients of `B = C ^ 2 + X * D ^ 2` (with `M = 2 * K_C - J`)
fixes exactly `K_C - (M + 1) / 2 = J / 2` top coefficients of `C` and leaves an affine
subspace of exact size `|K| ^ ((M + 1) / 2)`. -/
theorem card_topCoeffFiber {C₀ D : K[X]} {M K_C : ℕ}
    (hC₀ : C₀ ∈ lowDegPoly K K_C) (hM : (M + 1) / 2 ≤ K_C) :
    (topCoeffFiber K C₀ D M K_C).card = Fintype.card K ^ ((M + 1) / 2) := by
  rw [topCoeffFiber_eq_affine_image hC₀ hM,
    Finset.card_image_of_injective _ (add_right_injective C₀), card_lowDegPoly]

/-- Explicit translation bijection between `topCoeffFiber K C₀ D M K_C` and
`lowDegPoly K ((M + 1) / 2)`. -/
def topCoeffFiberEquiv {C₀ D : K[X]} {M K_C : ℕ}
    (hC₀ : C₀ ∈ lowDegPoly K K_C) (hM : (M + 1) / 2 ≤ K_C) :
    {C : K[X] // C ∈ topCoeffFiber K C₀ D M K_C} ≃
      {Δ : K[X] // Δ ∈ lowDegPoly K ((M + 1) / 2)} where
  toFun C :=
    ⟨C.1 - C₀, by
      have hmem : C.1 ∈ (lowDegPoly K ((M + 1) / 2)).image (fun Δ => C₀ + Δ) := by
        simpa only [topCoeffFiber_eq_affine_image hC₀ hM] using C.2
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨Δ, hΔ, hEq⟩
      simpa [← hEq, add_sub_cancel_left] using hΔ⟩
  invFun Δ :=
    ⟨C₀ + Δ.1, by
      rw [topCoeffFiber_eq_affine_image hC₀ hM, Finset.mem_image]
      exact ⟨Δ.1, Δ.2, rfl⟩⟩
  left_inv C := Subtype.ext (add_sub_cancel _ _)
  right_inv Δ := Subtype.ext (add_sub_cancel_left _ _)

/-- Exact count of fixed top coefficients of `C` when `J ≤ 2 * K_C` top coefficients of
`B = C ^ 2 + X * D ^ 2` are prescribed (`M = 2 * K_C - J`):
`K_C - (M + 1) / 2 = J / 2`. -/
theorem fixed_C_top_coeffs_count {K_C J : ℕ} (hJ : J ≤ 2 * K_C) :
    K_C - ((2 * K_C - J + 1) / 2) = J / 2 := by
  omega

end FiniteFieldAffineFiber

end TopCoefficientCompression

end BHQ4

#print axioms BHQ4.wronskian_quad_eq
#print axioms BHQ4.sq_dvd_wronskian_of_sq_dvd_quad
#print axioms BHQ4.dvd_bad_modulus_of_sq_dvd_quad
#print axioms BHQ4.squarefree_quad_of_isCoprime_badMod
#print axioms BHQ4.exists_unique_quad_decomp
#print axioms BHQ4.wronskian_eq_sq_of_decomp
#print axioms BHQ4.decomp_v_eq_zero_iff_exists_sq
#print axioms BHQ4.exists_sq_mul_iff_div_isSquare_fractionRing
#print axioms BHQ4.decomp_v_eq_zero_iff_div_isSquare_ratFunc
#print axioms BHQ4.dvd_quad_iff_dvd_linear_sqrtMod
#print axioms BHQ4.existsUnique_quadRootMod
#print axioms BHQ4.dvd_quad_iff_dvd_sub_quadRootMod
#print axioms BHQ4.dvd_general_reciprocal_num
#print axioms BHQ4.general_reciprocal_identity
#print axioms BHQ4.general_reciprocal_second_term_resInf
#print axioms BHQ4.bateman_horn_local_factor_cancel
#print axioms BHQ4.bateman_horn_singular_series_eq
#print axioms BHQ4.resInf_total_deriv_eq_zero
#print axioms BHQ4.appendixA_quotient_deriv_identity
#print axioms BHQ4.appendixA_resInf_kernel_eq
#print axioms BHQ4.appendixA_resInf_Phi_eq
#print axioms BHQ4.appendixA_resInf_Phi_rat_eq
#print axioms BHQ4.char2_decomp_top_coeffs_iff
#print axioms BHQ4.char2_decomp_sub_degree_lt_iff
#print axioms BHQ4.char2_decomp_top_coeffs_affine_subspace
#print axioms BHQ4.card_topCoeffFiber
#print axioms BHQ4.topCoeffFiberEquiv
#print axioms BHQ4.fixed_C_top_coeffs_count
