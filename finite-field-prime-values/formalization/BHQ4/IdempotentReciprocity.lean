import BHQ4.Folding
import BHQ4.Reciprocal

/-!
# Q9 Exceptional Idempotent Complementary Co-Quotient Reciprocity Theorem Family

Over any fixed finite field `K` of characteristic two (`[Field K] [Fintype K] [CharP K 2]`),
for an idempotent-norm polynomial `E = a ^ 2 + X * b ^ 2 ∈ K[X]`, `C := E + a = a * (a + 1) + X * b ^ 2`,
and a factorization `E * (E + 1) = M * N` with `M.Monic` and `Squarefree M`, this module
provides a Lean formalization of the five-part reciprocity package:

1. **Core norm decomposition (`idempotent_norm_eq`):**
   `E * (E + 1) = C ^ 2 + X * b ^ 2` (in any commutative ring of characteristic 2).
2. **Derivative reciprocity (`deriv_idempotent_product`):**
   `M' * N + M * N' = b ^ 2`, hence `M ∣ (M' * N - b ^ 2)`.
3. **Exact elimination of `sqrtMod M` (`mod_M_elim_sqrtMod`):**
   `M ∣ (C + b * sqrtMod M)` and `M ∣ (C * sqrtMod M + X * b)`.
4. **Exact common-factor equivalence (`prime_dvd_b_and_M_iff`, `coprime_b_M_iff_coprime_M_N`):**
   for every irreducible `P : K[X]`, `(P ∣ b ∧ P ∣ M) ↔ (P ∣ M ∧ P ∣ N)`,
   and consequently `IsCoprime b M ↔ IsCoprime M N`.
5. **Exact main phase reciprocity (`phase_reciprocity_coprime`):**
   for arbitrary nonzero (not necessarily monic) `b : K[X]` and `C + b * sqrtMod M = M * Q`,
   - unconditional residue identity
     `resInf M (u * sqrtMod M) + resInf b (u * Q) = resInf (M * b) (u * C)`,
   - exact residue reciprocity `resInf M (u * sqrtMod M) = resInf b (u * Q)` whenever
     `(u * C).degree + 1 < (M * b).degree` (in particular whenever `M.natDegree = j`,
     `u.degree < j - n`, and `C.degree < n`),
   - co-quotient congruences `b ∣ (M * Q - C)`, `b ∣ (C ^ 2 * Q - C * N)`, and under
     `IsCoprime b C`, `b ∣ (C * Q - N)` and `b ∣ (Q - N * C⁻¹)`, yielding the completely
     `M`-free reciprocal phase
     `resInf M (u * sqrtMod M) = resInf b (u * N * modInv b C)` and
     `psi (resInf M (u * sqrtMod M)) = psi (resInf b (u * N * modInv b C))`.
-/

noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid

namespace BHQ4

/-! ### 1. Core norm decomposition (`idempotent_norm_eq`) -/

section CoreNormDecomposition

/-- In any commutative ring `R` of characteristic 2, setting `E = a ^ 2 + T * b ^ 2` and
`C = E + a` gives the exact norm decomposition `E * (E + 1) = C ^ 2 + T * b ^ 2`. -/
theorem idempotent_norm_eq_ring {R : Type*} [CommRing R] [CharP R 2]
    (a b T : R) :
    let E : R := a ^ 2 + T * b ^ 2
    let C : R := E + a
    E * (E + 1) = C ^ 2 + T * b ^ 2 := by
  intro E C
  change E * (E + 1) = (E + a) ^ 2 + T * b ^ 2
  rw [CharTwo.add_sq]
  change (a ^ 2 + T * b ^ 2) * (a ^ 2 + T * b ^ 2 + 1) =
    (a ^ 2 + T * b ^ 2) ^ 2 + a ^ 2 + T * b ^ 2
  ring

/-- Polynomial-ring specialization of the core norm decomposition:
for `E = a ^ 2 + X * b ^ 2` and `C = E + a` in `R[X]` (`[CommRing R] [CharP R 2]`),
`E * (E + 1) = C ^ 2 + X * b ^ 2`. -/
theorem idempotent_norm_eq {R : Type*} [CommRing R] [CharP R 2]
    (a b : R[X]) :
    let E : R[X] := a ^ 2 + X * b ^ 2
    let C : R[X] := E + a
    E * (E + 1) = C ^ 2 + X * b ^ 2 :=
  idempotent_norm_eq_ring a b X

/-- Equality-hypothesis variant of `idempotent_norm_eq`. -/
theorem idempotent_norm_eq_of_eq {R : Type*} [CommRing R] [CharP R 2]
    {E C a b : R[X]} (hE : E = a ^ 2 + X * b ^ 2) (hC : C = E + a) :
    E * (E + 1) = C ^ 2 + X * b ^ 2 := by
  subst hC
  subst hE
  exact idempotent_norm_eq a b

/-- Explicit expansion `C = a * (a + 1) + X * b ^ 2` for `C = E + a`, `E = a ^ 2 + X * b ^ 2`. -/
theorem idempotent_C_eq {R : Type*} [CommRing R]
    {E C a b : R[X]} (hE : E = a ^ 2 + X * b ^ 2) (hC : C = E + a) :
    C = a * (a + 1) + X * b ^ 2 := by
  rw [hC, hE]
  ring

end CoreNormDecomposition

/-! ### 2. Derivative reciprocity identity (`deriv_idempotent_product`) -/

section DerivativeReciprocity

variable {K : Type*} [Field K] [CharP K 2]

/-- **Derivative reciprocity identity:**
if `E = a ^ 2 + X * b ^ 2` and `E * (E + 1) = M * N` in `K[X]` (characteristic 2), then
`M' * N + M * N' = b ^ 2`. -/
theorem deriv_idempotent_product {E a b M N : K[X]}
    (hE : E = a ^ 2 + X * b ^ 2)
    (hMN : E * (E + 1) = M * N) :
    Polynomial.derivative M * N + M * Polynomial.derivative N = b ^ 2 := by
  have hnorm : M * N = (E + a) ^ 2 + X * b ^ 2 := by
    rw [← hMN]
    exact idempotent_norm_eq_of_eq hE rfl
  have hderiv := congrArg Polynomial.derivative hnorm
  rw [derivative_mul, deriv_char2_decomp] at hderiv
  exact hderiv

/-- Congruence corollary of `deriv_idempotent_product`: `M ∣ (M' * N - b ^ 2)`. -/
theorem dvd_deriv_mul_sub_sq {E a b M N : K[X]}
    (hE : E = a ^ 2 + X * b ^ 2)
    (hMN : E * (E + 1) = M * N) :
    M ∣ (Polynomial.derivative M * N - b ^ 2) := by
  have h := deriv_idempotent_product hE hMN
  refine ⟨-Polynomial.derivative N, ?_⟩
  linear_combination h

/-- Characteristic-2 additive form: `M ∣ (M' * N + b ^ 2)`. -/
theorem dvd_deriv_mul_add_sq {E a b M N : K[X]}
    (hE : E = a ^ 2 + X * b ^ 2)
    (hMN : E * (E + 1) = M * N) :
    M ∣ (Polynomial.derivative M * N + b ^ 2) := by
  rw [← CharTwo.sub_eq_add]
  exact dvd_deriv_mul_sub_sq hE hMN

end DerivativeReciprocity

/-! ### 3. Exact elimination of `sqrtMod M` (`mod_M_elim_sqrtMod`) -/

section EliminateSqrtMod

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- **Exact elimination of `sqrtMod M`:**
if `E = a ^ 2 + X * b ^ 2`, `C = E + a`, `M` is monic and squarefree, and `E * (E + 1) = M * N`,
then `M ∣ (C + b * sqrtMod M)`. -/
theorem mod_M_elim_sqrtMod {E C a b M N : K[X]}
    (hE : E = a ^ 2 + X * b ^ 2)
    (hC : C = E + a)
    (hM : M.Monic)
    (hsq : Squarefree M)
    (hMN : E * (E + 1) = M * N) :
    M ∣ (C + b * sqrtMod M) := by
  have hR : M ∣ ((sqrtMod M) ^ 2 + X) := sqrtMod_dvd hM hsq
  have hsq_eq : (C + b * sqrtMod M) ^ 2 = M * N + b ^ 2 * ((sqrtMod M) ^ 2 + X) := by
    rw [← hMN, hC]
    exact (fa_norm_descent_identity_of_eq hE).symm
  have hdvd_sq : M ∣ (C + b * sqrtMod M) ^ 2 := by
    rw [hsq_eq]
    exact dvd_add (dvd_mul_right M N) (dvd_mul_of_dvd_right hR (b ^ 2))
  exact dvd_of_squarefree_dvd_sq hsq hdvd_sq

/-- Dual elimination congruence: `M ∣ (C * sqrtMod M + X * b)`. -/
theorem mod_M_elim_sqrtMod_dual {E C a b M N : K[X]}
    (hE : E = a ^ 2 + X * b ^ 2)
    (hC : C = E + a)
    (hM : M.Monic)
    (hsq : Squarefree M)
    (hMN : E * (E + 1) = M * N) :
    M ∣ (C * sqrtMod M + X * b) := by
  have h1 : M ∣ (C + b * sqrtMod M) := mod_M_elim_sqrtMod hE hC hM hsq hMN
  have h2 : M ∣ ((sqrtMod M) ^ 2 + X) := sqrtMod_dvd hM hsq
  have hid : C * sqrtMod M + X * b =
      (C + b * sqrtMod M) * sqrtMod M + b * ((sqrtMod M) ^ 2 + X) := by
    have h2bR : b * (sqrtMod M) ^ 2 + b * (sqrtMod M) ^ 2 = 0 :=
      CharTwo.add_self_eq_zero (b * (sqrtMod M) ^ 2)
    calc
      C * sqrtMod M + X * b
          = C * sqrtMod M + X * b + (b * (sqrtMod M) ^ 2 + b * (sqrtMod M) ^ 2) := by
            rw [h2bR, add_zero]
      _ = (C + b * sqrtMod M) * sqrtMod M + b * ((sqrtMod M) ^ 2 + X) := by ring
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_left h1 (sqrtMod M)) (dvd_mul_of_dvd_right h2 b)

/-- Existence of the co-quotient `Q` satisfying `C + b * sqrtMod M = M * Q`. -/
theorem exists_quotient_elim_sqrtMod {E C a b M N : K[X]}
    (hE : E = a ^ 2 + X * b ^ 2)
    (hC : C = E + a)
    (hM : M.Monic)
    (hsq : Squarefree M)
    (hMN : E * (E + 1) = M * N) :
    ∃ Q : K[X], C + b * sqrtMod M = M * Q :=
  mod_M_elim_sqrtMod hE hC hM hsq hMN

end EliminateSqrtMod

/-! ### 4. Exact common-factor theorem (`prime_dvd_b_and_M_iff`, `coprime_b_M_iff_coprime_M_N`) -/

section ExactCommonFactor

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
/-- Over a field `K`, two polynomials not both zero are coprime if and only if no
irreducible polynomial divides both. -/
theorem isCoprime_iff_no_irreducible_common_factor {u v : K[X]}
    (huv : u ≠ 0 ∨ v ≠ 0) :
    IsCoprime u v ↔ ∀ P : K[X], Irreducible P → ¬ (P ∣ u ∧ P ∣ v) := by
  constructor
  · intro hcop P hP ⟨hPu, hPv⟩
    obtain ⟨s, t, hst⟩ := hcop
    have hP1 : P ∣ 1 := by
      rw [← hst]
      exact dvd_add (dvd_mul_of_dvd_right hPu s) (dvd_mul_of_dvd_right hPv t)
    exact hP.not_isUnit (isUnit_of_dvd_one hP1)
  · intro hno
    set g := EuclideanDomain.gcd u v
    have hgu : g ∣ u := EuclideanDomain.gcd_dvd_left u v
    have hgv : g ∣ v := EuclideanDomain.gcd_dvd_right u v
    have hg0 : g ≠ 0 := by
      intro hg
      rw [hg, zero_dvd_iff] at hgu hgv
      rcases huv with hu | hv
      · exact hu hgu
      · exact hv hgv
    have hgun : IsUnit g := by
      by_contra hnu
      obtain ⟨P, hP, hPg⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg0
      exact hno P hP ⟨hPg.trans hgu, hPg.trans hgv⟩
    obtain ⟨w, hw⟩ := hgun
    refine ⟨EuclideanDomain.gcdA u v * (↑w⁻¹ : K[X]),
            EuclideanDomain.gcdB u v * (↑w⁻¹ : K[X]), ?_⟩
    have hbez : g = u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v :=
      EuclideanDomain.gcd_eq_gcd_ab u v
    calc
      EuclideanDomain.gcdA u v * ↑w⁻¹ * u + EuclideanDomain.gcdB u v * ↑w⁻¹ * v
          = (u * EuclideanDomain.gcdA u v + v * EuclideanDomain.gcdB u v) * ↑w⁻¹ := by ring
      _ = g * ↑w⁻¹ := by rw [← hbez]
      _ = ↑w * ↑w⁻¹ := by rw [hw]
      _ = 1 := Units.mul_inv w

/-- **Exact common-factor theorem:**
for any irreducible `P : K[X]`, if `E = a ^ 2 + X * b ^ 2`, `Squarefree M`, and
`E * (E + 1) = M * N`, then `(P ∣ b ∧ P ∣ M) ↔ (P ∣ M ∧ P ∣ N)`. -/
theorem prime_dvd_b_and_M_iff {E a b M N P : K[X]}
    (hE : E = a ^ 2 + X * b ^ 2)
    (hsq : Squarefree M)
    (hMN : E * (E + 1) = M * N)
    (hP : Irreducible P) :
    (P ∣ b ∧ P ∣ M) ↔ (P ∣ M ∧ P ∣ N) := by
  have hPprime : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hP
  constructor
  · rintro ⟨hPb, hPM⟩
    refine ⟨hPM, ?_⟩
    set C : K[X] := E + a
    have hnorm : M * N = C ^ 2 + X * b ^ 2 := by
      rw [← hMN]
      exact idempotent_norm_eq_of_eq hE rfl
    have hPMN : P ∣ C ^ 2 + X * b ^ 2 := by
      rw [← hnorm]
      exact dvd_mul_of_dvd_left hPM N
    have hP_Xb2 : P ∣ X * b ^ 2 :=
      dvd_mul_of_dvd_right (dvd_pow hPb (by decide : 2 ≠ 0)) X
    have hP_C2 : P ∣ C ^ 2 := by
      have hsub := dvd_sub hPMN hP_Xb2
      rwa [add_sub_cancel_right] at hsub
    have hPC : P ∣ C := hPprime.dvd_of_dvd_pow hP_C2
    have hP2_MN : P ^ 2 ∣ M * N := by
      rw [hnorm]
      exact dvd_add (pow_dvd_pow_of_dvd hPC 2)
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hPb 2) X)
    obtain ⟨M₁, hM₁⟩ := hPM
    have hP_not_M₁ : ¬ P ∣ M₁ := by
      intro hPM₁
      have hPP : P * P ∣ M := by
        rw [hM₁]
        exact mul_dvd_mul_left P hPM₁
      exact hP.not_isUnit (hsq P hPP)
    have hP_M₁N : P ∣ M₁ * N := by
      have h1 : P * P ∣ P * (M₁ * N) := by
        rw [← sq, ← mul_assoc, ← hM₁]
        exact hP2_MN
      exact (mul_dvd_mul_iff_left hP.ne_zero).mp h1
    rcases hPprime.dvd_or_dvd hP_M₁N with h1 | h2
    · exact False.elim (hP_not_M₁ h1)
    · exact h2
  · rintro ⟨hPM, hPN⟩
    refine ⟨?_, hPM⟩
    have hderiv := deriv_idempotent_product hE hMN
    have hP_b2 : P ∣ b ^ 2 := by
      rw [← hderiv]
      exact dvd_add (dvd_mul_of_dvd_right hPN _) (dvd_mul_of_dvd_left hPM _)
    exact hPprime.dvd_of_dvd_pow hP_b2

/-- **Coprimality equivalence corollary:**
`IsCoprime b M ↔ IsCoprime M N`. -/
theorem coprime_b_M_iff_coprime_M_N {E a b M N : K[X]}
    (hE : E = a ^ 2 + X * b ^ 2)
    (hsq : Squarefree M)
    (hMN : E * (E + 1) = M * N) :
    IsCoprime b M ↔ IsCoprime M N := by
  have hM0 : M ≠ 0 := hsq.ne_zero
  rw [isCoprime_iff_no_irreducible_common_factor (Or.inr hM0),
      isCoprime_iff_no_irreducible_common_factor (Or.inl hM0)]
  refine forall₂_congr fun P hP => ?_
  rw [prime_dvd_b_and_M_iff hE hsq hMN hP]

end ExactCommonFactor

/-! ### 5. Residue-at-infinity calculus and exact main phase reciprocity (`phase_reciprocity_coprime`) -/

section ResidueCalculus

variable {K : Type} [Field K]

/-- `resInf F A` depends only on `A mod F`. -/
theorem resInf_congr_of_dvd_sub {F A B : K[X]} (h : F ∣ (A - B)) :
    resInf F A = resInf F B := by
  unfold resInf
  rw [dvd_sub_iff_mod_eq.mp h]

/-- If `F.natDegree = 0` (either `F = 0` or `F` is a nonzero constant), then `resInf F A = 0`. -/
theorem resInf_eq_zero_of_natDegree_eq_zero {F : K[X]} (hdeg : F.natDegree = 0) (A : K[X]) :
    resInf F A = 0 := by
  by_cases hF : F = 0
  · subst hF
    simp [resInf]
  · have hlt : (A % F).degree < F.degree := Polynomial.degree_mod_lt A hF
    rw [degree_eq_natDegree hF, hdeg] at hlt
    have hmod0 : A % F = 0 := by
      by_contra hne
      rw [degree_eq_natDegree hne] at hlt
      exact not_lt_of_ge (Nat.zero_le _) (WithBot.coe_lt_coe.mp hlt)
    simp [resInf, hmod0]

/-- Vanishing of `resInf F A` whenever `deg A + 1 < deg F` (for `F ≠ 0`). -/
theorem resInf_eq_zero_of_degree_add_one_lt {F A : K[X]} (hF : F ≠ 0)
    (hdeg : A.degree + 1 < F.degree) :
    resInf F A = 0 := by
  by_cases hA : A = 0
  · simp [hA]
  · have hAnat : A.natDegree + 1 < F.natDegree := by
      rw [degree_eq_natDegree hA, degree_eq_natDegree hF] at hdeg
      exact_mod_cast hdeg
    have hAlt : A.degree < F.degree := by
      rw [degree_eq_natDegree hA, degree_eq_natDegree hF]
      exact_mod_cast (show A.natDegree < F.natDegree by omega)
    have hmod : A % F = A := (Polynomial.mod_eq_self_iff hF).mpr hAlt
    unfold resInf
    rw [hmod, coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < F.natDegree - 1), zero_div]

/-- Helper for `resInf_mul_add_eq` when `G` is a nonzero constant (`G.natDegree = 0`). -/
private theorem resInf_mul_add_eq_of_natDegree_right_zero {F G : K[X]}
    (hF : F ≠ 0) (hG : G ≠ 0) (hGdeg : G.natDegree = 0) (A B : K[X]) :
    resInf (F * G) (A * G + B * F) = resInf F A + resInf G B := by
  rw [resInf_eq_zero_of_natDegree_eq_zero hGdeg B, add_zero]
  by_cases hFdeg : F.natDegree = 0
  · have hFGdeg : (F * G).natDegree = 0 := by
      rw [natDegree_mul hF hG, hFdeg, hGdeg]
    rw [resInf_eq_zero_of_natDegree_eq_zero hFGdeg,
        resInf_eq_zero_of_natDegree_eq_zero hFdeg]
  · set c : K := G.leadingCoeff
    have hGeq : G = C c := by
      simpa [c, leadingCoeff, hGdeg] using eq_C_of_natDegree_eq_zero hGdeg
    have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hG
    obtain ⟨R, hd, hRdeg, hRc⟩ := atInfinity_resInf hF A
    symm
    rw [← atInfinity_iff_eq_resInf (mul_ne_zero hF hG)]
    refine ⟨R * G, ?_, ?_, ?_⟩
    · have hsub : A * G + B * F - R * G = (A - R) * G + F * B := by ring
      rw [hsub]
      have hGB : G ∣ B := by
        refine ⟨C c⁻¹ * B, ?_⟩
        rw [hGeq, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc0, C_1, one_mul]
      exact dvd_add (mul_dvd_mul hd dvd_rfl) (mul_dvd_mul dvd_rfl hGB)
    · rw [natDegree_mul hF hG, hGdeg, add_zero]
      have hGdeg' : G.degree = 0 := by
        rw [degree_eq_natDegree hG, hGdeg]
        rfl
      calc
        (R * G).degree ≤ R.degree + G.degree := degree_mul_le R G
        _ = R.degree := by rw [hGdeg', add_zero]
        _ < (F.natDegree : WithBot ℕ) := hRdeg
    · rw [natDegree_mul hF hG, hGdeg, add_zero, leadingCoeff_mul, hGeq, coeff_mul_C,
          leadingCoeff_C, hRc]
      ring

/-- **Exact partial-fraction additivity of `resInf` for arbitrary nonzero denominators**
(neither `F` nor `G` need be monic, coprime, or of positive degree):
`resInf (F * G) (A * G + B * F) = resInf F A + resInf G B`. -/
theorem resInf_mul_add_eq {F G : K[X]} (hF : F ≠ 0) (hG : G ≠ 0) (A B : K[X]) :
    resInf (F * G) (A * G + B * F) = resInf F A + resInf G B := by
  by_cases hGdeg : G.natDegree = 0
  · exact resInf_mul_add_eq_of_natDegree_right_zero hF hG hGdeg A B
  · by_cases hFdeg : F.natDegree = 0
    · rw [mul_comm F G, add_comm (A * G) (B * F), add_comm (resInf F A) (resInf G B)]
      exact resInf_mul_add_eq_of_natDegree_right_zero hG hF hFdeg B A
    · have hFpos : 0 < F.natDegree := Nat.pos_of_ne_zero hFdeg
      have hGpos : 0 < G.natDegree := Nat.pos_of_ne_zero hGdeg
      symm
      rw [← atInfinity_iff_eq_resInf (mul_ne_zero hF hG)]
      exact CP20.Roots.AtInfinity.add hFpos hGpos
        (atInfinity_resInf hF A) (atInfinity_resInf hG B)

end ResidueCalculus

section PhaseReciprocity

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- Canonical modular inverse of `C` modulo `b` when `IsCoprime b C`.
Note that `modInv b C` depends solely on `b` and `C` (never on `M`, `N`, `Q`, or `u`). -/
def modInv (b C : K[X]) : K[X] :=
  if h : IsCoprime b C then h.choose_spec.choose else 0

omit [Fintype K] [CharP K 2] in
/-- Defining congruence for `modInv b C`: if `IsCoprime b C`, then `b ∣ (C * modInv b C - 1)`. -/
theorem dvd_mul_modInv_sub_one {b C : K[X]} (hcop : IsCoprime b C) :
    b ∣ (C * modInv b C - 1) := by
  unfold modInv
  rw [dite_eq_left hcop]
  set s : K[X] := hcop.choose
  set t : K[X] := hcop.choose_spec.choose
  have hst : s * b + t * C = 1 := hcop.choose_spec.choose_spec
  refine ⟨-s, ?_⟩
  linear_combination hst

omit [Fintype K] [CharP K 2] in
/-- Immediate congruence `b ∣ (M * Q - C)` from `C + b * sqrtMod M = M * Q`. -/
theorem dvd_M_mul_Q_sub_C {C b M Q R : K[X]} (hQ : C + b * R = M * Q) :
    b ∣ (M * Q - C) :=
  ⟨R, by linear_combination -hQ⟩

omit [Fintype K] in
/-- Co-quotient congruence `b ∣ (C ^ 2 * Q - C * N)` without coprimality. -/
theorem dvd_C_sq_mul_Q_sub_C_mul_N {E C a b M N Q R : K[X]}
    (hE : E = a ^ 2 + X * b ^ 2)
    (hC : C = E + a)
    (hMN : E * (E + 1) = M * N)
    (hQ : C + b * R = M * Q) :
    b ∣ (C ^ 2 * Q - C * N) := by
  have hnorm : M * N = C ^ 2 + X * b ^ 2 := by
    rw [← hMN]
    exact idempotent_norm_eq_of_eq hE hC
  refine ⟨R * N - X * b * Q, ?_⟩
  linear_combination -N * hQ - Q * hnorm

omit [Fintype K] in
/-- Under `IsCoprime C b`, cancel `C` from `b ∣ (C ^ 2 * Q - C * N)` to obtain
`b ∣ (C * Q - N)` (i.e. `Q ≡ N * C⁻¹ (mod b)`). -/
theorem dvd_C_mul_Q_sub_N {E C a b M N Q R : K[X]}
    (hE : E = a ^ 2 + X * b ^ 2)
    (hC : C = E + a)
    (hMN : E * (E + 1) = M * N)
    (hQ : C + b * R = M * Q)
    (hcop : IsCoprime C b) :
    b ∣ (C * Q - N) := by
  have h := dvd_C_sq_mul_Q_sub_C_mul_N hE hC hMN hQ
  have hfac : C ^ 2 * Q - C * N = C * (C * Q - N) := by ring
  rw [hfac] at h
  exact hcop.symm.dvd_of_dvd_mul_left h

omit [Fintype K] [CharP K 2] in
/-- Given any modular inverse `Cinv` of `C` mod `b` (`b ∣ (C * Cinv - 1)`) and
`b ∣ (C * Q - N)`, we obtain `b ∣ (Q - N * Cinv)`. -/
theorem dvd_Q_sub_N_mul_inv {b C N Q Cinv : K[X]}
    (hdvd : b ∣ (C * Q - N))
    (hinv : b ∣ (C * Cinv - 1)) :
    b ∣ (Q - N * Cinv) := by
  have hid : Q - N * Cinv = Cinv * (C * Q - N) - Q * (C * Cinv - 1) := by ring
  rw [hid]
  exact dvd_sub (dvd_mul_of_dvd_right hdvd Cinv) (dvd_mul_of_dvd_right hinv Q)

/-- **Unconditional exact residue reciprocity identity** (valid for arbitrary nonzero,
not necessarily monic `b : K[X]` and arbitrary `u : K[X]`):
`resInf M (u * sqrtMod M) + resInf b (u * Q) = resInf (M * b) (u * C)`. -/
theorem resInf_reciprocity_exact {C b M Q u : K[X]}
    (hM : M ≠ 0) (hb : b ≠ 0)
    (hQ : C + b * sqrtMod M = M * Q) :
    resInf M (u * sqrtMod M) + resInf b (u * Q) = resInf (M * b) (u * C) := by
  rw [← resInf_mul_add_eq hM hb (u * sqrtMod M) (u * Q)]
  have hnum : (u * sqrtMod M) * b + (u * Q) * M = u * C := by
    have hsum : b * sqrtMod M + M * Q = C := by
      have h0 : (C + b * sqrtMod M) + M * Q = 0 := by
        rw [hQ, CharTwo.add_self_eq_zero]
      have h1 := eq_neg_of_add_eq_zero_right (show C + (b * sqrtMod M + M * Q) = 0 by
        linear_combination h0)
      rw [CharTwo.neg_eq] at h1
      exact h1
    calc
      (u * sqrtMod M) * b + (u * Q) * M = u * (b * sqrtMod M + M * Q) := by ring
      _ = u * C := by rw [hsum]
  rw [hnum]

/-- **Exact residue reciprocity under the degree gap `(u * C).degree + 1 < (M * b).degree`:**
for arbitrary nonzero (possibly non-monic) `b`,
`resInf M (u * sqrtMod M) = resInf b (u * Q)`. -/
theorem resInf_reciprocity_eq {C b M Q u : K[X]}
    (hM : M ≠ 0) (hb : b ≠ 0)
    (hQ : C + b * sqrtMod M = M * Q)
    (hdeg : (u * C).degree + 1 < (M * b).degree) :
    resInf M (u * sqrtMod M) = resInf b (u * Q) := by
  have hsum := resInf_reciprocity_exact (u := u) hM hb hQ
  rw [resInf_eq_zero_of_degree_add_one_lt (mul_ne_zero hM hb) hdeg] at hsum
  have h1 := eq_neg_of_add_eq_zero_left hsum
  rwa [CharTwo.neg_eq] at h1

omit [Fintype K] [CharP K 2] in
/-- Box-degree helper: whenever `M.natDegree = j`, `u.degree < j - n`, `C.degree < n`,
`M ≠ 0`, and `b ≠ 0`, we automatically have `(u * C).degree + 1 < (M * b).degree`
(in particular `deg (u * C) ≤ j - 2 < j + deg b`). -/
theorem degree_mul_add_one_lt_of_box {M b u C : K[X]} {j n : ℕ}
    (hM : M ≠ 0) (hb : b ≠ 0)
    (hMdeg : M.natDegree = j)
    (hu : u.degree < ((j - n : ℕ) : WithBot ℕ))
    (hC : C.degree < (n : WithBot ℕ)) :
    (u * C).degree + 1 < (M * b).degree := by
  by_cases hu0 : u = 0
  · rw [hu0, zero_mul, degree_zero]
    rw [degree_eq_natDegree (mul_ne_zero hM hb)]
    exact WithBot.bot_lt_coe _
  · by_cases hC0 : C = 0
    · rw [hC0, mul_zero, degree_zero]
      rw [degree_eq_natDegree (mul_ne_zero hM hb)]
      exact WithBot.bot_lt_coe _
    · have hu_lt : u.natDegree < j - n := (natDegree_lt_iff_degree_lt hu0).mpr hu
      have hC_lt : C.natDegree < n := (natDegree_lt_iff_degree_lt hC0).mpr hC
      have huC0 : u * C ≠ 0 := mul_ne_zero hu0 hC0
      rw [degree_eq_natDegree huC0, degree_eq_natDegree (mul_ne_zero hM hb),
          natDegree_mul hu0 hC0, natDegree_mul hM hb, hMdeg]
      have hbound : u.natDegree + C.natDegree + 1 < j + b.natDegree := by omega
      exact_mod_cast hbound

/-- **Exact main phase reciprocity theorem (`phase_reciprocity_coprime`):**
Given `E = a ^ 2 + X * b ^ 2`, `C = E + a`, monic squarefree `M`, `E * (E + 1) = M * N`,
nonzero (possibly non-monic) `b`, co-quotient `C + b * sqrtMod M = M * Q`, degree condition
`(u * C).degree + 1 < (M * b).degree`, and `IsCoprime b C`, we obtain:
1. Exact residue reciprocity `resInf M (u * sqrtMod M) = resInf b (u * Q)`;
2. `b ∣ (M * Q - C)` (`Q ≡ C * M⁻¹ (mod b)`);
3. `b ∣ (C ^ 2 * Q - C * N)`;
4. `b ∣ (C * Q - N)` (`Q ≡ N * C⁻¹ (mod b)`);
5. Completely `M`-free co-quotient residue reciprocity
   `resInf M (u * sqrtMod M) = resInf b (u * N * modInv b C)`;
6. Completely `M`-free additive-character phase reciprocity
   `psi (resInf M (u * sqrtMod M)) = psi (resInf b (u * N * modInv b C))`. -/
theorem phase_reciprocity_coprime {E C a b M N Q u : K[X]}
    (hE : E = a ^ 2 + X * b ^ 2)
    (hC : C = E + a)
    (hM : M.Monic)
    (_hsq : Squarefree M)
    (hMN : E * (E + 1) = M * N)
    (hb : b ≠ 0)
    (hQ : C + b * sqrtMod M = M * Q)
    (hdeg : (u * C).degree + 1 < (M * b).degree)
    (hcop : IsCoprime b C) :
    resInf M (u * sqrtMod M) = resInf b (u * Q) ∧
    b ∣ (M * Q - C) ∧
    b ∣ (C ^ 2 * Q - C * N) ∧
    b ∣ (C * Q - N) ∧
    resInf M (u * sqrtMod M) = resInf b (u * N * modInv b C) ∧
    psi (resInf M (u * sqrtMod M)) = psi (resInf b (u * N * modInv b C)) := by
  have hres : resInf M (u * sqrtMod M) = resInf b (u * Q) :=
    resInf_reciprocity_eq hM.ne_zero hb hQ hdeg
  have h1 : b ∣ (M * Q - C) := dvd_M_mul_Q_sub_C hQ
  have h2 : b ∣ (C ^ 2 * Q - C * N) := dvd_C_sq_mul_Q_sub_C_mul_N hE hC hMN hQ
  have h3 : b ∣ (C * Q - N) := dvd_C_mul_Q_sub_N hE hC hMN hQ hcop.symm
  have hinv : b ∣ (C * modInv b C - 1) := dvd_mul_modInv_sub_one hcop
  have hQinv : b ∣ (Q - N * modInv b C) := dvd_Q_sub_N_mul_inv h3 hinv
  have huQinv : b ∣ (u * Q - u * N * modInv b C) := by
    have hfac : u * Q - u * N * modInv b C = u * (Q - N * modInv b C) := by ring
    rw [hfac]
    exact dvd_mul_of_dvd_right hQinv u
  have hMfree : resInf M (u * sqrtMod M) = resInf b (u * N * modInv b C) := by
    rw [hres, resInf_congr_of_dvd_sub huQinv]
  have hpsi : psi (resInf M (u * sqrtMod M)) = psi (resInf b (u * N * modInv b C)) :=
    congrArg psi hMfree
  exact ⟨hres, h1, h2, h3, hMfree, hpsi⟩

/-- Variant of `phase_reciprocity_coprime` accepting any explicit inverse `Cinv` of `C` mod `b`. -/
theorem phase_reciprocity_coprime_any_inv {E C a b M N Q u Cinv : K[X]}
    (hE : E = a ^ 2 + X * b ^ 2)
    (hC : C = E + a)
    (hM : M.Monic)
    (hMN : E * (E + 1) = M * N)
    (hb : b ≠ 0)
    (hQ : C + b * sqrtMod M = M * Q)
    (hdeg : (u * C).degree + 1 < (M * b).degree)
    (hcop : IsCoprime b C)
    (hinv : b ∣ (C * Cinv - 1)) :
    b ∣ (Q - N * Cinv) ∧
    resInf M (u * sqrtMod M) = resInf b (u * N * Cinv) ∧
    psi (resInf M (u * sqrtMod M)) = psi (resInf b (u * N * Cinv)) := by
  have hres := resInf_reciprocity_eq hM.ne_zero hb hQ hdeg
  have h3 := dvd_C_mul_Q_sub_N hE hC hMN hQ hcop.symm
  have hQinv := dvd_Q_sub_N_mul_inv h3 hinv
  have huQinv : b ∣ (u * Q - u * N * Cinv) := by
    have hfac : u * Q - u * N * Cinv = u * (Q - N * Cinv) := by ring
    rw [hfac]
    exact dvd_mul_of_dvd_right hQinv u
  have hMfree : resInf M (u * sqrtMod M) = resInf b (u * N * Cinv) := by
    rw [hres, resInf_congr_of_dvd_sub huQinv]
  exact ⟨hQinv, hMfree, congrArg psi hMfree⟩

/-- Box-degree `Q`-free formulation: automatically constructs `Q` via `mod_M_elim_sqrtMod`
and applies `degree_mul_add_one_lt_of_box` when `M.natDegree = j`, `u.degree < j - n`,
`C.degree < n`, yielding the pure `M`-free co-quotient reciprocal phase directly. -/
theorem phase_reciprocity_coprime_of_box {E C a b M N u : K[X]} {j n : ℕ}
    (hE : E = a ^ 2 + X * b ^ 2)
    (hC : C = E + a)
    (hM : M.Monic)
    (hsq : Squarefree M)
    (hMN : E * (E + 1) = M * N)
    (hb : b ≠ 0)
    (hMdeg : M.natDegree = j)
    (hu : u.degree < ((j - n : ℕ) : WithBot ℕ))
    (hCdeg : C.degree < (n : WithBot ℕ))
    (hcop : IsCoprime b C) :
    resInf M (u * sqrtMod M) = resInf b (u * N * modInv b C) ∧
    psi (resInf M (u * sqrtMod M)) = psi (resInf b (u * N * modInv b C)) := by
  obtain ⟨Q, hQ⟩ := exists_quotient_elim_sqrtMod hE hC hM hsq hMN
  have hdeg := degree_mul_add_one_lt_of_box hM.ne_zero hb hMdeg hu hCdeg
  have hmain := phase_reciprocity_coprime hE hC hM hsq hMN hb hQ hdeg hcop
  exact ⟨hmain.2.2.2.2.1, hmain.2.2.2.2.2⟩

end PhaseReciprocity

end BHQ4

#print axioms BHQ4.idempotent_norm_eq
#print axioms BHQ4.idempotent_norm_eq_of_eq
#print axioms BHQ4.deriv_idempotent_product
#print axioms BHQ4.dvd_deriv_mul_sub_sq
#print axioms BHQ4.mod_M_elim_sqrtMod
#print axioms BHQ4.mod_M_elim_sqrtMod_dual
#print axioms BHQ4.prime_dvd_b_and_M_iff
#print axioms BHQ4.coprime_b_M_iff_coprime_M_N
#print axioms BHQ4.resInf_mul_add_eq
#print axioms BHQ4.resInf_reciprocity_exact
#print axioms BHQ4.resInf_reciprocity_eq
#print axioms BHQ4.phase_reciprocity_coprime
#print axioms BHQ4.phase_reciprocity_coprime_any_inv
#print axioms BHQ4.phase_reciprocity_coprime_of_box
