import BHQ4.KloostermanInterface
import CP20.Residues
import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Characteristic-2 Möbius sign law for `F^2 + T` (CP20-Q4, eq. (9))

This module derives the closed-form Möbius sign law for `F^2 + T` over a finite
field `K` of characteristic two directly from the existing Lean CP20
infrastructure (`CP20.Roots.as_sign`, `CP20.Roots.offset_eq`,
`CP20.Roots.rootMoment_residue`) without any Witt-vector lifting:

For any `F ∈ K[X]` with `0 < F.natDegree`, define the residue at infinity
`resInf F A = ((A % F).coeff (F.natDegree - 1)) / F.leadingCoeff` (the
coefficient of `T⁻¹` in the Laurent expansion of `A / F` at `∞`).
Then `μ(F^2 + T) = σ_{deg F} * ψ([T * (F')^3 / F])`, where
`σ_n = (-1)^{f * ⌊n / 2⌋}` with `|K| = 2^f` and `ψ(x) = (-1)^{Tr_{K/𝔽₂}(x)}`.
-/

noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid

namespace BHQ4

section ResidueAtInfinity

variable {K : Type} [Field K]

/-- Coefficient of `T⁻¹` in the Laurent expansion of `A / F` at infinity,
defined purely algebraically via Euclidean remainder modulo `F`. -/
def resInf (F A : K[X]) : K :=
  (A % F).coeff (F.natDegree - 1) / F.leadingCoeff

/-- Uniqueness of the `AtInfinity` residue certificate. -/
theorem atInfinity_unique {F A : K[X]} {r₁ r₂ : K} (hF : F ≠ 0)
    (h₁ : CP20.Roots.AtInfinity F A r₁) (h₂ : CP20.Roots.AtInfinity F A r₂) :
    r₁ = r₂ := by
  obtain ⟨R₁, hd₁, hdeg₁, hc₁⟩ := h₁
  obtain ⟨R₂, hd₂, hdeg₂, hc₂⟩ := h₂
  have hsub_dvd : F ∣ R₁ - R₂ := by
    have h := dvd_sub hd₂ hd₁
    rwa [show (A - R₂) - (A - R₁) = R₁ - R₂ by ring] at h
  have hdeg_lt : (R₁ - R₂).degree < F.degree := by
    rw [degree_eq_natDegree hF]
    exact (degree_sub_le R₁ R₂).trans_lt (max_lt hdeg₁ hdeg₂)
  have hR : R₁ - R₂ = 0 := by
    by_contra hne
    have hle : F.degree ≤ (R₁ - R₂).degree := degree_le_of_dvd hsub_dvd hne
    exact (not_le_of_gt hdeg_lt) hle
  have heq : R₁ = R₂ := sub_eq_zero.mp hR
  subst heq
  exact mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hF) (hc₁.symm.trans hc₂)

/-- The canonical Euclidean remainder certifies `AtInfinity F A (resInf F A)`. -/
theorem atInfinity_resInf {F : K[X]} (hF : F ≠ 0) (A : K[X]) :
    CP20.Roots.AtInfinity F A (resInf F A) := by
  refine ⟨A % F, ?_, ?_, ?_⟩
  · refine ⟨A / F, ?_⟩
    have h := EuclideanDomain.div_add_mod A F
    exact (eq_sub_of_add_eq h).symm
  · rw [← degree_eq_natDegree hF]
    exact Polynomial.degree_mod_lt A hF
  · rw [resInf, mul_div_cancel₀ _ (leadingCoeff_ne_zero.mpr hF)]

/-- Characterization: `AtInfinity F A r ↔ r = resInf F A` whenever `F ≠ 0`. -/
theorem atInfinity_iff_eq_resInf {F A : K[X]} {r : K} (hF : F ≠ 0) :
    CP20.Roots.AtInfinity F A r ↔ r = resInf F A :=
  ⟨fun h => atInfinity_unique hF h (atInfinity_resInf hF A),
   fun h => h ▸ atInfinity_resInf hF A⟩

/-- Base change of `AtInfinity` along an injective field homomorphism. -/
theorem atInfinity_map {L : Type} [Field L] (φ : K →+* L) {F A : K[X]} {r : K}
    (h : CP20.Roots.AtInfinity F A r) :
    CP20.Roots.AtInfinity (F.map φ) (A.map φ) (φ r) := by
  obtain ⟨R, hd, hdeg, hc⟩ := h
  refine ⟨R.map φ, ?_, ?_, ?_⟩
  · rw [← Polynomial.map_sub]
    exact Polynomial.map_dvd φ hd
  · rw [Polynomial.degree_map_eq_of_injective φ.injective,
        Polynomial.natDegree_map_eq_of_injective φ.injective]
    exact hdeg
  · rw [Polynomial.natDegree_map_eq_of_injective φ.injective,
        Polynomial.coeff_map,
        Polynomial.leadingCoeff_map_of_injective φ.injective,
        ← map_mul, hc]

/-- Identification of the CP20 `rootMoment` over an algebraic closure `L` with
the base-field residue at infinity `resInf F (X * F.derivative ^ 3)`. -/
theorem rootMoment_map_eq_resInf {L : Type} [Field L] [Algebra K L] [IsAlgClosed L]
    {F : K[X]} (hF : F ≠ 0) :
    CP20.Roots.rootMoment (F.map (algebraMap K L)) =
      algebraMap K L (resInf F (X * F.derivative ^ 3)) := by
  have hF' : F.map (algebraMap K L) ≠ 0 := Polynomial.map_ne_zero hF
  have h₁ : CP20.Roots.AtInfinity (F.map (algebraMap K L))
      (X * (F.map (algebraMap K L)).derivative ^ 3)
      (CP20.Roots.rootMoment (F.map (algebraMap K L))) :=
    CP20.Roots.rootMoment_residue hF'
  have h₂ := atInfinity_map (algebraMap K L)
    (atInfinity_resInf hF (X * F.derivative ^ 3))
  have hnum : (X * F.derivative ^ 3).map (algebraMap K L) =
      X * (F.map (algebraMap K L)).derivative ^ 3 := by
    rw [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_pow, Polynomial.derivative_map]
  rw [hnum] at h₂
  exact atInfinity_unique hF' h₁ h₂

end ResidueAtInfinity

section SignLaw

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- The degree-dependent sign factor `σ_n = (-1)^{f * ⌊n/2⌋}`, where `|K| = 2^f`.
Coincides with `CP20.predicted (finrankTwo K) n`. -/
def sigmaSign (K : Type) [Field K] [Fintype K] [CharP K 2] (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ (finrankTwo K * (n / 2))

theorem sigmaSign_eq_predicted (n : ℕ) :
    sigmaSign K n = CP20.predicted (finrankTwo K) n :=
  (CP20.Quadratic.predicted_pow (finrankTwo K) n).symm

/-- `value F 1 = F^2 + X` directly matches the polynomial `F^2 + T` of CP20-Q4. -/
theorem value_one_eq (F : K[X]) : CP20.value F 1 = F ^ 2 + X := by
  simp [CP20.value]

/-- **Artin–Schreier congruence for `F^2 + T` (CP20-Q4, §2):**
The number of monic irreducible factors of `F^2 + T` modulo 2 equals
`f * ⌊deg F / 2⌋ + Tr_{K/𝔽₂}([T * (F')^3 / F])`. -/
theorem factors_card_mod_two_F_sq_add_X {F : K[X]} (hn : 0 < F.natDegree) :
    (normalizedFactors (F ^ 2 + X)).card ≡
      finrankTwo K * (F.natDegree / 2) +
        (absTrace (resInf F (X * F.derivative ^ 3))).val [MOD 2] := by
  have hF : F ≠ 0 := fun h => by rw [h, natDegree_zero] at hn; omega
  let L := AlgebraicClosure K
  obtain ⟨s, hs, hfr⟩ := CP20.Roots.as_sign L hn (one_ne_zero : (1 : K) ≠ 0)
  rw [inv_one, map_one, one_pow, one_mul,
      CP20.Roots.offset_eq (Polynomial.map_ne_zero hF),
      rootMoment_map_eq_resInf hF, ← map_pow] at hs
  rw [value_one_eq] at hfr
  set r : K := resInf F (X * F.derivative ^ 3) with hr_def
  set m : ℕ := F.natDegree / 2 with hm_def
  -- Compute `s^(2^f) + s` via Artin–Schreier telescoping.
  have hiter : CP20.Roots.fr K L s + s =
      algebraMap K L (((finrankTwo K * m : ℕ) : K) + ((absTrace (r ^ 2)).val : K)) := by
    rw [CP20.Roots.fr_apply, card_eq_two_pow_finrank K, artin_schreier_iter_sum]
    have hterm : ∀ i : ℕ, (s ^ 2 + s) ^ (2 ^ i) =
        ((m : L) ^ (2 ^ i)) + algebraMap K L ((r ^ 2) ^ (2 ^ i)) := by
      intro i
      rw [hs, add_pow_two_pow, ← map_pow]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hconst : ∑ i ∈ Finset.range (finrankTwo K), ((m : L)) ^ (2 ^ i) =
        ((finrankTwo K * m : ℕ) : L) := by
      have h1 : ∀ i : ℕ, ((m : L)) ^ (2 ^ i) = (m : L) := by
        intro i
        rcases CharTwo.natCast_cases L m with hm | hm
        · rw [hm, zero_pow (pow_ne_zero i (by decide))]
        · rw [hm, one_pow]
      calc
        ∑ i ∈ Finset.range (finrankTwo K), ((m : L)) ^ (2 ^ i)
            = ∑ _i ∈ Finset.range (finrankTwo K), (m : L) :=
              Finset.sum_congr rfl fun i _ => h1 i
        _ = (finrankTwo K : L) * (m : L) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ((finrankTwo K * m : ℕ) : L) := by rw [Nat.cast_mul]
    rw [hconst, ← map_sum, ← absTrace_cast_eq_sum_pow (r ^ 2), map_add, map_natCast, map_natCast]
  rw [absTrace_sq r] at hiter
  have hEq : ((normalizedFactors (F ^ 2 + X)).card : L) =
      (((finrankTwo K * m + (absTrace r).val : ℕ) : L)) := by
    rw [← hfr, hiter, ← Nat.cast_add, map_natCast]
  exact (CharP.natCast_eq_natCast L 2).mp hEq

/-- **CP20-Q4 Equation (9) — Characteristic-2 Möbius sign law for `F^2 + T`:**
For any polynomial `F ∈ K[X]` of positive degree over a finite field `K` of
characteristic two (`|K| = 2^f`),
`μ(F^2 + T) = σ_{deg F} * ψ([T * (F')^3 / F])`. -/
theorem mobius_F_sq_add_X {F : K[X]} (hn : 0 < F.natDegree) :
    CP20.mobius (F ^ 2 + X) =
      sigmaSign K F.natDegree * psi (resInf F (X * F.derivative ^ 3)) := by
  have hsq : Squarefree (F ^ 2 + X) := by
    rw [← value_one_eq]
    exact CP20.value_squarefree F one_ne_zero
  rw [CP20.mobius, ite_eq_left hsq, sigmaSign, psi, ← pow_add,
      neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (_ + _)]
  exact congrArg (fun a : ℕ => (-1 : ℤ) ^ a) (factors_card_mod_two_F_sq_add_X hn)

/-- Equivalent form expressing the sign factor via `CP20.predicted`. -/
theorem mobius_F_sq_add_X_predicted {F : K[X]} (hn : 0 < F.natDegree) :
    CP20.mobius (F ^ 2 + X) =
      CP20.predicted (finrankTwo K) F.natDegree *
        psi (resInf F (X * F.derivative ^ 3)) := by
  rw [← sigmaSign_eq_predicted, mobius_F_sq_add_X hn]

/-- General `c ≠ 0` version: `μ(F^2 + c^2 T) = σ_{deg F} * ψ(c⁻² [T (F')^3 / F])`,
matching `c⁻⁴ * offset = (c⁻² * rootMoment)^2` and `ψ(x^2) = ψ(x)`. -/
theorem mobius_value_eq {F : K[X]} (hn : 0 < F.natDegree) {c : K} (hc : c ≠ 0) :
    CP20.mobius (CP20.value F c) =
      sigmaSign K F.natDegree * psi ((c⁻¹) ^ 2 * resInf F (X * F.derivative ^ 3)) := by
  have hF : F ≠ 0 := fun h => by rw [h, natDegree_zero] at hn; omega
  let L := AlgebraicClosure K
  obtain ⟨s, hs, hfr⟩ := CP20.Roots.as_sign L hn hc
  rw [CP20.Roots.offset_eq (Polynomial.map_ne_zero hF),
      rootMoment_map_eq_resInf hF] at hs
  set r : K := resInf F (X * F.derivative ^ 3)
  set m : ℕ := F.natDegree / 2
  have hsq_term : (algebraMap K L c⁻¹) ^ 4 * (algebraMap K L r) ^ 2 =
      algebraMap K L (((c⁻¹) ^ 2 * r) ^ 2) := by
    rw [map_pow, map_mul, map_pow, mul_pow, ← pow_mul]
  rw [hsq_term] at hs
  have hiter : CP20.Roots.fr K L s + s =
      algebraMap K L (((finrankTwo K * m : ℕ) : K) +
        ((absTrace (((c⁻¹) ^ 2 * r) ^ 2)).val : K)) := by
    rw [CP20.Roots.fr_apply, card_eq_two_pow_finrank K, artin_schreier_iter_sum]
    have hterm : ∀ i : ℕ, (s ^ 2 + s) ^ (2 ^ i) =
        ((m : L) ^ (2 ^ i)) + algebraMap K L ((((c⁻¹) ^ 2 * r) ^ 2) ^ (2 ^ i)) := by
      intro i
      rw [hs, add_pow_two_pow, ← map_pow]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hconst : ∑ i ∈ Finset.range (finrankTwo K), ((m : L)) ^ (2 ^ i) =
        ((finrankTwo K * m : ℕ) : L) := by
      have h1 : ∀ i : ℕ, ((m : L)) ^ (2 ^ i) = (m : L) := by
        intro i
        rcases CharTwo.natCast_cases L m with hm | hm
        · rw [hm, zero_pow (pow_ne_zero i (by decide))]
        · rw [hm, one_pow]
      calc
        ∑ i ∈ Finset.range (finrankTwo K), ((m : L)) ^ (2 ^ i)
            = ∑ _i ∈ Finset.range (finrankTwo K), (m : L) :=
              Finset.sum_congr rfl fun i _ => h1 i
        _ = (finrankTwo K : L) * (m : L) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ((finrankTwo K * m : ℕ) : L) := by rw [Nat.cast_mul]
    rw [hconst, ← map_sum, ← absTrace_cast_eq_sum_pow, map_add, map_natCast, map_natCast]
  rw [absTrace_sq] at hiter
  have hmod : (normalizedFactors (CP20.value F c)).card ≡
      finrankTwo K * m + (absTrace ((c⁻¹) ^ 2 * r)).val [MOD 2] := by
    apply (CharP.natCast_eq_natCast L 2).mp
    rw [← hfr, hiter, ← Nat.cast_add, map_natCast]
  have hsq : Squarefree (CP20.value F c) := CP20.value_squarefree F hc
  rw [CP20.mobius, ite_eq_left hsq, sigmaSign, psi, ← pow_add,
      neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (_ + _)]
  exact congrArg (fun a : ℕ => (-1 : ℤ) ^ a) hmod

end SignLaw

end BHQ4

#print axioms BHQ4.mobius_F_sq_add_X
#print axioms BHQ4.mobius_value_eq
