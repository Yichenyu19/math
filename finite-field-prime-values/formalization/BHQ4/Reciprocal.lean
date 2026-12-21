import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Characteristic-2 Polynomial Decomposition, Reciprocal Identity (6), Eq. (18), and FA Norm Descent

This module provides Lean formalizations of four algebraic pillars for
`CP20-Q4` (Gates 2A and 4A) and `FA` (characteristic-2 norm descent):

1. Characteristic-2 polynomial calculus over `K[X]` (`[Field K] [CharP K 2]`):
   - `deriv_sq_eq_zero`: `(P ^ 2)' = 0`.
   - `deriv_char2_decomp`: `(C ^ 2 + X * D ^ 2)' = D ^ 2`.
   - `exists_unique_char2_decomp`: over any `[PerfectField K]` (in particular any
     finite field of characteristic 2), every `B : K[X]` admits a unique decomposition
     `B = C ^ 2 + X * D ^ 2`.
   - `squarefree_char2_decomp_iff`: for `B = C ^ 2 + X * D ^ 2 ≠ 0`,
     `Squarefree B ↔ IsCoprime C D`.
2. `CP20-Q4` reciprocal identity (6) (`reciprocal_identity_eq6`), **without**
   requiring `IsCoprime A D`:
   - `(A * D) ∣ (B * W - (R_A * D - C))` (congruence mod `A * D`),
   - `D ∣ (C * (C * W - 1))`, and `IsCoprime C D → D ∣ (C * W - 1)`.
3. `CP20-Q4` eq. (18) prefix-independence equivalence (`prefix_independent_equiv_eq18`
   and natural-number degree version `prefix_independent_equiv_eq18_nat`).
4. `FA` characteristic-2 norm descent identity (`fa_norm_descent_identity`):
   for `E = a ^ 2 + T * b ^ 2` in any commutative ring of characteristic 2,
   `E * (E + 1) + b ^ 2 * (F0 ^ 2 + T) = (E + a + b * F0) ^ 2`.
-/

noncomputable section
open scoped Classical
open Polynomial

namespace BHQ4

/-! ### 1. Characteristic-2 derivative identities, unique decomposition, and squarefreeness -/

section CharTwoPolynomials

variable {K : Type*} [Field K] [CharP K 2]

/-- In characteristic 2, the formal derivative of any square polynomial vanishes. -/
theorem deriv_sq_eq_zero (P : K[X]) :
    Polynomial.derivative (P ^ 2) = 0 := by
  rw [derivative_pow, Nat.cast_ofNat, CharTwo.two_eq_zero, map_zero, zero_mul, zero_mul]

/-- In characteristic 2, the derivative of `C ^ 2 + X * D ^ 2` is `D ^ 2`. -/
theorem deriv_char2_decomp (C D : K[X]) :
    Polynomial.derivative (C ^ 2 + X * D ^ 2) = D ^ 2 := by
  rw [map_add, deriv_sq_eq_zero, zero_add, derivative_mul, derivative_X, one_mul,
    deriv_sq_eq_zero, mul_zero, add_zero]

/-- In `K[X]`, `C ^ 2 + X * D ^ 2 = 0` iff `C = 0` and `D = 0`, by parity of `natDegree`. -/
theorem char2_sq_add_X_mul_sq_eq_zero_iff (C D : K[X]) :
    C ^ 2 + X * D ^ 2 = 0 ↔ C = 0 ∧ D = 0 := by
  constructor
  · intro h
    have hEq : C ^ 2 = X * D ^ 2 := by
      have hsub := eq_neg_of_add_eq_zero_left h
      rwa [CharTwo.neg_eq] at hsub
    have hD : D = 0 := by
      by_contra hD0
      have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD0
      have hXD2 : X * D ^ 2 ≠ 0 := mul_ne_zero X_ne_zero hD2
      have hC0 : C ≠ 0 := by
        intro hc
        rw [hc, zero_pow (by decide)] at hEq
        exact hXD2 hEq.symm
      have hdeg := congrArg Polynomial.natDegree hEq
      rw [natDegree_pow, natDegree_X_mul hD2, natDegree_pow] at hdeg
      omega
    have hC : C = 0 := by
      rw [hD, zero_pow (by decide), mul_zero, sq] at hEq
      exact mul_self_eq_zero.mp hEq
    exact ⟨hC, hD⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Over any perfect field `K` of characteristic 2 (in particular any finite field of
characteristic 2), every polynomial `B : K[X]` has a unique representation
`B = C ^ 2 + X * D ^ 2`. -/
theorem exists_unique_char2_decomp [PerfectField K] (B : K[X]) :
    ∃! p : K[X] × K[X], B = p.1 ^ 2 + X * p.2 ^ 2 := by
  have hex : ∃ p : K[X] × K[X], B = p.1 ^ 2 + X * p.2 ^ 2 := by
    induction B using Polynomial.induction_on' with
    | add p q ihp ihq =>
      obtain ⟨⟨C₁, D₁⟩, hp⟩ := ihp
      obtain ⟨⟨C₂, D₂⟩, hq⟩ := ihq
      refine ⟨(C₁ + C₂, D₁ + D₂), ?_⟩
      simp only [CharTwo.add_sq, mul_add, hp, hq]
      ring
    | monomial n a =>
      have hsurj : Function.Surjective (frobenius K 2) :=
        PerfectRing.bijective_frobenius.2
      obtain ⟨b, hb⟩ := hsurj a
      rw [frobenius_def] at hb
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · refine ⟨(monomial k b, 0), ?_⟩
        rw [zero_pow (by decide), mul_zero, add_zero, sq, monomial_mul_monomial, ← sq, hb, hk]
      · refine ⟨(0, monomial k b), ?_⟩
        rw [zero_pow (by decide), zero_add, sq, monomial_mul_monomial, ← sq, hb,
          X_mul_monomial, hk]
        ring_nf
  obtain ⟨⟨C₀, D₀⟩, h₀⟩ := hex
  refine ⟨(C₀, D₀), h₀, ?_⟩
  rintro ⟨C₁, D₁⟩ h₁
  have hdiff : (C₀ + C₁) ^ 2 + X * (D₀ + D₁) ^ 2 = 0 := by
    rw [CharTwo.add_sq, CharTwo.add_sq, mul_add]
    have hsum : (C₀ ^ 2 + X * D₀ ^ 2) + (C₁ ^ 2 + X * D₁ ^ 2) = 0 := by
      rw [← h₀, ← h₁, CharTwo.add_self_eq_zero]
    calc
      C₀ ^ 2 + C₁ ^ 2 + (X * D₀ ^ 2 + X * D₁ ^ 2)
          = (C₀ ^ 2 + X * D₀ ^ 2) + (C₁ ^ 2 + X * D₁ ^ 2) := by ring
      _ = 0 := hsum
  obtain ⟨hC, hD⟩ := (char2_sq_add_X_mul_sq_eq_zero_iff (C₀ + C₁) (D₀ + D₁)).mp hdiff
  have hCeq : C₁ = C₀ := by
    have := eq_neg_of_add_eq_zero_right hC
    rwa [CharTwo.neg_eq] at this
  have hDeq : D₁ = D₀ := by
    have := eq_neg_of_add_eq_zero_right hD
    rwa [CharTwo.neg_eq] at this
  exact Prod.ext hCeq hDeq

/-- Specialization of `exists_unique_char2_decomp` for finite fields `[Fintype K]`. -/
theorem exists_unique_char2_decomp_fintype [Fintype K] (B : K[X]) :
    ∃! p : K[X] × K[X], B = p.1 ^ 2 + X * p.2 ^ 2 :=
  exists_unique_char2_decomp B

/-- In characteristic 2, a nonzero polynomial `B = C ^ 2 + X * D ^ 2` is squarefree
if and only if `C` and `D` are coprime. -/
theorem squarefree_char2_decomp_iff (C D : K[X]) (hB : C ^ 2 + X * D ^ 2 ≠ 0) :
    Squarefree (C ^ 2 + X * D ^ 2) ↔ IsCoprime C D := by
  constructor
  · intro hsq
    set g := EuclideanDomain.gcd C D
    have hgC : g ∣ C := EuclideanDomain.gcd_dvd_left C D
    have hgD : g ∣ D := EuclideanDomain.gcd_dvd_right C D
    have hg2C : g * g ∣ C ^ 2 := by
      rw [sq]
      exact mul_dvd_mul hgC hgC
    have hg2D : g * g ∣ X * D ^ 2 := by
      rw [sq]
      exact dvd_mul_of_dvd_right (mul_dvd_mul hgD hgD) X
    have hgu : IsUnit g := hsq g (dvd_add hg2C hg2D)
    obtain ⟨u, hu⟩ := hgu
    refine ⟨EuclideanDomain.gcdA C D * (↑u⁻¹ : K[X]),
            EuclideanDomain.gcdB C D * (↑u⁻¹ : K[X]), ?_⟩
    have hbez : g = C * EuclideanDomain.gcdA C D + D * EuclideanDomain.gcdB C D :=
      EuclideanDomain.gcd_eq_gcd_ab C D
    calc
      EuclideanDomain.gcdA C D * ↑u⁻¹ * C + EuclideanDomain.gcdB C D * ↑u⁻¹ * D
          = (C * EuclideanDomain.gcdA C D + D * EuclideanDomain.gcdB C D) * ↑u⁻¹ := by ring
      _ = g * ↑u⁻¹ := by rw [← hbez]
      _ = ↑u * ↑u⁻¹ := by rw [hu]
      _ = 1 := Units.mul_inv u
  · intro hcop r hr
    by_contra hru
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_dvd_iff] at hr
      exact hB hr
    obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hru hr0
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    have hp2_dvd_B : p ^ 2 ∣ C ^ 2 + X * D ^ 2 := by
      rw [sq]
      exact (mul_dvd_mul hp_dvd hp_dvd).trans hr
    obtain ⟨Q, hQ⟩ := hp2_dvd_B
    have hderiv : D ^ 2 = p ^ 2 * Polynomial.derivative Q := by
      have h1 := congrArg Polynomial.derivative hQ
      rw [deriv_char2_decomp, derivative_mul, deriv_sq_eq_zero, zero_mul, zero_add] at h1
      exact h1
    have hp_dvd_D2 : p ∣ D ^ 2 := by
      rw [hderiv, sq, mul_assoc]
      exact dvd_mul_right p _
    have hp_dvd_D : p ∣ D := hp_prime.dvd_of_dvd_pow hp_dvd_D2
    have hp2_dvd_XD2 : p ^ 2 ∣ X * D ^ 2 :=
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hp_dvd_D 2) X
    have hp2_dvd_C2 : p ^ 2 ∣ C ^ 2 := by
      have hsub := dvd_sub ⟨Q, hQ⟩ hp2_dvd_XD2
      rwa [add_sub_cancel_right] at hsub
    have hp_dvd_C2 : p ∣ C ^ 2 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2_dvd_C2
    have hp_dvd_C : p ∣ C := hp_prime.dvd_of_dvd_pow hp_dvd_C2
    obtain ⟨a, b, hab⟩ := hcop
    have hp_dvd_one : p ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hp_dvd_C a) (dvd_mul_of_dvd_right hp_dvd_D b)
    exact hp_irr.not_isUnit (isUnit_of_dvd_one hp_dvd_one)

end CharTwoPolynomials

/-! ### 2. `CP20-Q4` reciprocal identity (6) without `IsCoprime A D` -/

section ReciprocalIdentityEq6

/-- Part (a) of `CP20-Q4` reciprocal identity (6):
if `A ∣ (R_AB - R_A)` and `R_AB * D - C = B * W`, then
`(A * D) ∣ (B * W - (R_A * D - C))`, without assuming `IsCoprime A D`. -/
theorem reciprocal_identity_eq6_mod_AD {R : Type*} [CommRing R]
    {A B C D R_AB R_A W : R}
    (hcong : A ∣ (R_AB - R_A))
    (hW : R_AB * D - C = B * W) :
    (A * D) ∣ (B * W - (R_A * D - C)) := by
  obtain ⟨Q, hQ⟩ := hcong
  refine ⟨Q, ?_⟩
  calc
    B * W - (R_A * D - C) = (R_AB * D - C) - (R_A * D - C) := by rw [← hW]
    _ = (R_AB - R_A) * D := by ring
    _ = (A * Q) * D := by rw [hQ]
    _ = A * D * Q := by ring

/-- Part (b1) of `CP20-Q4` reciprocal identity (6):
in characteristic 2, if `B = C ^ 2 + X * D ^ 2` and `R_AB * D - C = B * W`, then
`D ∣ C * (C * W - 1)`. -/
theorem reciprocal_identity_eq6_mul_C {K : Type*} [Field K] [CharP K 2]
    {B C D R_AB W : K[X]}
    (hB : B = C ^ 2 + X * D ^ 2)
    (hW : R_AB * D - C = B * W) :
    D ∣ (C * (C * W - 1)) := by
  refine ⟨R_AB - X * D * W, ?_⟩
  have h2C : C + C = 0 := CharTwo.add_self_eq_zero C
  have hEq : C ^ 2 * W = R_AB * D - C - X * D ^ 2 * W := by
    have hBW : (C ^ 2 + X * D ^ 2) * W = R_AB * D - C := by
      rw [← hB, ← hW]
    linear_combination hBW
  calc
    C * (C * W - 1) = C ^ 2 * W - C := by ring
    _ = (R_AB * D - C - X * D ^ 2 * W) - C := by rw [hEq]
    _ = D * (R_AB - X * D * W) - (C + C) := by ring
    _ = D * (R_AB - X * D * W) := by rw [h2C, sub_zero]

/-- Part (b2) of `CP20-Q4` reciprocal identity (6):
under `IsCoprime C D`, `D ∣ (C * W - 1)` (i.e. `W ≡ C⁻¹ (mod D)`). -/
theorem reciprocal_identity_eq6_mod_D {K : Type*} [Field K] [CharP K 2]
    {B C D R_AB W : K[X]}
    (hB : B = C ^ 2 + X * D ^ 2)
    (hW : R_AB * D - C = B * W)
    (hcop : IsCoprime C D) :
    D ∣ (C * W - 1) :=
  hcop.symm.dvd_of_dvd_mul_left (reciprocal_identity_eq6_mul_C hB hW)

/-- Combined `CP20-Q4` reciprocal identity (6) (no `IsCoprime A D` hypothesis). -/
theorem reciprocal_identity_eq6 {K : Type*} [Field K] [CharP K 2]
    {A B C D R_AB R_A W : K[X]}
    (hB : B = C ^ 2 + X * D ^ 2)
    (hcong : A ∣ (R_AB - R_A))
    (hW : R_AB * D - C = B * W) :
    (A * D) ∣ (B * W - (R_A * D - C)) ∧
    D ∣ (C * (C * W - 1)) ∧
    (IsCoprime C D → D ∣ (C * W - 1)) :=
  ⟨reciprocal_identity_eq6_mod_AD hcong hW,
   reciprocal_identity_eq6_mul_C hB hW,
   reciprocal_identity_eq6_mod_D hB hW⟩

end ReciprocalIdentityEq6

/-! ### 3. `CP20-Q4` eq. (18) prefix-independence equivalence (Gate 4A) -/

section PrefixIndependentEq18

/-- Integer version of `CP20-Q4` eq. (18):
if `s + (eV + n) = n + d`, then `s < d + Kstar ↔ eV > -Kstar`. -/
theorem prefix_independent_equiv_eq18 (s eV d Kstar n : ℤ)
    (hsum : s + (eV + n) = n + d) :
    s < d + Kstar ↔ eV > -Kstar := by
  omega

/-- Natural-number degree version of `CP20-Q4` eq. (18):
if `u + v = n + d`, then `(u : ℤ) < d + Kstar ↔ (v : ℤ) - n > -Kstar`. -/
theorem prefix_independent_equiv_eq18_nat (u v n d : ℕ) (Kstar : ℤ)
    (hsum : u + v = n + d) :
    (u : ℤ) < (d : ℤ) + Kstar ↔ (v : ℤ) - (n : ℤ) > -Kstar := by
  omega

end PrefixIndependentEq18

/-! ### 4. `FA` characteristic-2 norm descent core identity -/

section FANormDescent

/-- `FA` characteristic-2 norm descent core identity:
in any commutative ring `R` of characteristic 2, with `E = a ^ 2 + T * b ^ 2`,
`E * (E + 1) + b ^ 2 * (F0 ^ 2 + T) = (E + a + b * F0) ^ 2`. -/
theorem fa_norm_descent_identity {R : Type*} [CommRing R] [CharP R 2]
    (a b F0 T : R) :
    let E : R := a ^ 2 + T * b ^ 2
    E * (E + 1) + b ^ 2 * (F0 ^ 2 + T) = (E + a + b * F0) ^ 2 := by
  intro E
  have hsq : (E + a + b * F0) ^ 2 = E ^ 2 + a ^ 2 + b ^ 2 * F0 ^ 2 := by
    rw [CharTwo.add_sq, CharTwo.add_sq, mul_pow]
  rw [hsq]
  have h2Tb2 : T * b ^ 2 + T * b ^ 2 = 0 := CharTwo.add_self_eq_zero (T * b ^ 2)
  calc
    E * (E + 1) + b ^ 2 * (F0 ^ 2 + T)
        = E ^ 2 + E + b ^ 2 * F0 ^ 2 + T * b ^ 2 := by ring
    _ = E ^ 2 + (a ^ 2 + T * b ^ 2) + b ^ 2 * F0 ^ 2 + T * b ^ 2 := by rfl
    _ = E ^ 2 + a ^ 2 + b ^ 2 * F0 ^ 2 + (T * b ^ 2 + T * b ^ 2) := by ring
    _ = E ^ 2 + a ^ 2 + b ^ 2 * F0 ^ 2 := by rw [h2Tb2, add_zero]

/-- Equality-hypothesis variant of `fa_norm_descent_identity`. -/
theorem fa_norm_descent_identity_of_eq {R : Type*} [CommRing R] [CharP R 2]
    {E a b F0 T : R} (hE : E = a ^ 2 + T * b ^ 2) :
    E * (E + 1) + b ^ 2 * (F0 ^ 2 + T) = (E + a + b * F0) ^ 2 := by
  subst hE
  exact fa_norm_descent_identity a b F0 T

end FANormDescent

end BHQ4

#print axioms BHQ4.deriv_sq_eq_zero
#print axioms BHQ4.deriv_char2_decomp
#print axioms BHQ4.exists_unique_char2_decomp
#print axioms BHQ4.exists_unique_char2_decomp_fintype
#print axioms BHQ4.squarefree_char2_decomp_iff
#print axioms BHQ4.reciprocal_identity_eq6
#print axioms BHQ4.prefix_independent_equiv_eq18
#print axioms BHQ4.prefix_independent_equiv_eq18_nat
#print axioms BHQ4.fa_norm_descent_identity
