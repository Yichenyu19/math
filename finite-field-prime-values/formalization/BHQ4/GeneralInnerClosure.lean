import BHQ4.InnerClosure
import BHQ4.GeneralQuadratic

/-!
# General Inseparable Quadratic Inner-Range Closure & Bateman–Horn Asymptotic
# (`CP20-Q4 §§1, 6–10`)

This module generalizes `BHQ4/InnerClosure.lean` (`Y = F^2 + T`) to arbitrary general
inseparable quadratics `Y = A₀ * F ^ 2 + B₀` over any fixed finite field `K` of
characteristic two (`A₀ ≠ 0`, `IsCoprime A₀ B₀`, `wronskian A₀ B₀ ≠ 0`, i.e., `B₀ / A₀`
non-square), directly in Lean (only `propext`, `Classical.choice`,
`Quot.sound`):

1. **Arbitrary-parity half-integer folding center (`c_shift = N / 2 - m`)**:
   Handles both even and odd `A₀.natDegree` seamlessly via the exact real-centered
   pointwise identity `N * 1_{Irreducible Y} = ∑_{j=0}^N (N/2 - j) * B_j(Y)` and the
   exact 3-term split `[A] (unsigned exact main term) + [B] (inner positive d) + [C] (signed outer)`.
2. **Clean analytic interfaces (`GeneralOuterHyp`, `GeneralCorrelationHyp`)**:
   - `GeneralOuterHyp`: super-polynomial decay of outer signed coefficients on admissible
     boundary classes `polyClass K S f₀ m` for `d ≥ outerL0 n + S.natDegree`.
   - `GeneralCorrelationHyp`: pairwise correlation bound (eq. (5)) and single-factor uniform
     root distribution bound (eq. (8)) on divisors coprime to `S`.
3. **End-to-end 6-Step closure**:
   - Elementary inductive analysis of the coprime Möbius series `uCoeff K S j` (exponential
     decay, partial sums, and exact convergence of `-∑ j * uCoeff K S j` to `H_S`).
   - Exact inclusion-exclusion formulas for admissible residue density and
     `sqfMultiplesCoprime` asymptotic density.
   - Single-class asymptotic theorem `q4_general_class_asymptotic` with local sieve factor `H_S`.
   - Exact partition of `polyBox K γ n` into boundary classes, Bateman–Horn singular-series
     cancellation via `GeneralQuadratic.bateman_horn_singular_series_eq`, full asymptotic
     theorem `q4_general_asymptotic_of_hyps`, and eventual existence of irreducible values
     `q4_general_exists_irreducible_eventually_of_hyps`.
-/

noncomputable section
open scoped Classical
open Polynomial Finset UniqueFactorizationMonoid

namespace BHQ4

/-! ### Section 0: Core Definitions, Interfaces (`GeneralOuterHyp`, `GeneralCorrelationHyp`), and Root Helpers -/

section GeneralDefinitions

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- General inseparable quadratic polynomial `Y(F) = A₀ * F ^ 2 + B₀`. -/
def generalQuad (A₀ B₀ F : K[X]) : K[X] :=
  A₀ * F ^ 2 + B₀

/-- Monic associate of `A₀ * F ^ 2 + B₀` for `F ∈ polyBox K γ n`. -/
def monicGenY (A₀ B₀ : K[X]) (γ : K) (F : K[X]) : K[X] :=
  C ((A₀.leadingCoeff * γ ^ 2)⁻¹) * (A₀ * F ^ 2 + B₀)

/-- Count of `F ∈ polyBox K γ n` such that `A₀ * F ^ 2 + B₀` is irreducible. -/
def countIrredGeneralQuad (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ : K[X]) (γ : K) (n : ℕ) : ℕ :=
  ((polyBox K γ n).filter fun F => Irreducible (A₀ * F ^ 2 + B₀)).card

/-- Bateman–Horn singular factor `∏_{P ∈ primes A₀} (1 - |P|^{-1})^{-1}` for `Y = A₀ F^2 + B₀`. -/
def bhSingularFactor (K : Type) [Field K] [Fintype K] (A₀ : K[X]) : ℝ :=
  ∏ P ∈ CP20.Divisor.primes A₀, (1 - (Fintype.card K : ℝ) ^ (-(P.natDegree : ℤ)))⁻¹

/-- Local sieve factor `H_S = ∏_{P ∈ primes S} (1 - |P|^{-1})^{-1}`. -/
def localSieveFactor (K : Type) [Field K] [Fintype K] (S : K[X]) : ℝ :=
  ∏ P ∈ CP20.Divisor.primes S, (eulerLocalFactor K P)⁻¹

/-- Density of admissible residue classes modulo `S`:
`∏_{P ∈ primes S, P ∤ A₀} (1 - |P|^{-1})`. -/
def admissibleDensity (K : Type) [Field K] [Fintype K] (A₀ S : K[X]) : ℝ :=
  ∏ P ∈ (CP20.Divisor.primes S).filter (fun P => ¬ P ∣ A₀), eulerLocalFactor K P

/-- Boundary congruence class `{f₀ + S * T : T ∈ lowDegPoly K m}` of size `|K| ^ m`. -/
def polyClass (K : Type) [Field K] [Fintype K] (S f₀ : K[X]) (m : ℕ) : Finset K[X] :=
  (lowDegPoly K m).image fun T => f₀ + S * T

/-- Count of `F ∈ polyClass K S f₀ m` such that `A₀ * F ^ 2 + B₀` is irreducible. -/
def countIrredGeneralClass (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ S f₀ : K[X]) (m : ℕ) : ℕ :=
  ((polyClass K S f₀ m).filter fun F => Irreducible (A₀ * F ^ 2 + B₀)).card

/-- Monic squarefree polynomials of degree `r` coprime to `S`. -/
def sqfMonicsCoprime (K : Type) [Field K] [Fintype K] (S : K[X]) (r : ℕ) : Finset K[X] :=
  (sqfMonics K r).filter fun L => IsCoprime L S

/-- Monic squarefree multiples of `U` of degree `r` coprime to `S`. -/
def sqfMultiplesCoprime (K : Type) [Field K] [Fintype K] (S U : K[X]) (r : ℕ) : Finset K[X] :=
  (sqfMultiples K U r).filter fun L => IsCoprime L S

/-- Outer signed coefficient on a boundary class `polyClass K S f₀ m`:
`𝔼_{F ∈ polyClass K S f₀ m} [μ(A₀ F^2 + B₀) * B_j(A₀ F^2 + B₀)]`. -/
def genOuterCoeff (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ S f₀ : K[X]) (m j : ℕ) : ℝ :=
  finAvg (polyClass K S f₀ m) fun F =>
    (CP20.mobius (A₀ * F ^ 2 + B₀) * CP20.Divisor.B (A₀ * F ^ 2 + B₀) j : ℝ)

/-- Existence and uniqueness of the shifted class root `R_X` (`deg R_X < deg L`) such that
`L ∣ (S * R_X + f₀ - quadRootMod A₀ B₀ L)` when `L` is monic, squarefree, coprime to `A₀`,
and coprime to `S`. -/
theorem existsUnique_classRootMod {A₀ B₀ S f₀ L : K[X]}
    (hL : L.Monic) (hsq : Squarefree L) (hcopA : IsCoprime L A₀) (hcopS : IsCoprime L S) :
    ∃! R : K[X], R.degree < L.degree ∧ L ∣ (A₀ * (f₀ + S * R) ^ 2 + B₀) := by
  have ⟨a, b, hab⟩ := hcopS
  let R₀ : K[X] := (b * (quadRootMod A₀ B₀ L - f₀)) % L
  have hR₀deg : R₀.degree < L.degree := Polynomial.degree_mod_lt _ hL.ne_zero
  have hR₀lin : L ∣ (f₀ + S * R₀ - quadRootMod A₀ B₀ L) := by
    set T := quadRootMod A₀ B₀ L - f₀
    have hmod_dvd : L ∣ (b * T - R₀) := by
      refine ⟨(b * T) / L, ?_⟩
      exact (eq_sub_of_add_eq (EuclideanDomain.div_add_mod (b * T) L)).symm
    have heq : f₀ + S * R₀ - quadRootMod A₀ B₀ L =
        -S * (b * T - R₀) - L * (a * T) := by
      have h1 : S * b = 1 - a * L := by linear_combination hab
      calc
        f₀ + S * R₀ - quadRootMod A₀ B₀ L = S * R₀ - T := by dsimp [T]; ring
        _ = -S * (b * T - R₀) + (S * b - 1) * T := by ring
        _ = -S * (b * T - R₀) + ((1 - a * L) - 1) * T := by rw [h1]
        _ = -S * (b * T - R₀) - L * (a * T) := by ring
    rw [heq]
    exact dvd_sub (dvd_mul_of_dvd_right hmod_dvd (-S)) (dvd_mul_right L (a * T))
  have hR₀dvd : L ∣ (A₀ * (f₀ + S * R₀) ^ 2 + B₀) :=
    (dvd_quad_iff_dvd_sub_quadRootMod hL hsq hcopA (f₀ + S * R₀)).mpr hR₀lin
  refine ⟨R₀, ⟨hR₀deg, hR₀dvd⟩, ?_⟩
  rintro R ⟨hRdeg, hRdvd⟩
  have hRlin : L ∣ (f₀ + S * R - quadRootMod A₀ B₀ L) :=
    (dvd_quad_iff_dvd_sub_quadRootMod hL hsq hcopA (f₀ + S * R)).mp hRdvd
  have hdiff_mul : L ∣ S * (R - R₀) := by
    have hsub := dvd_sub hRlin hR₀lin
    rwa [show (f₀ + S * R - quadRootMod A₀ B₀ L) - (f₀ + S * R₀ - quadRootMod A₀ B₀ L) =
        S * (R - R₀) by ring] at hsub
  have hdiff : L ∣ (R - R₀) := IsCoprime.dvd_of_dvd_mul_left hcopS hdiff_mul
  have hlt : (R - R₀).degree < L.degree :=
    (degree_sub_le R R₀).trans_lt (max_lt hRdeg hR₀deg)
  by_contra hne
  exact (not_le_of_gt hlt) (degree_le_of_dvd hdiff (sub_ne_zero.mpr hne))

/-- Canonical root representative `classRootMod A₀ B₀ S f₀ L` (`deg < deg L`) of
`L ∣ (A₀ * (f₀ + S * T) ^ 2 + B₀)` when `L` is monic, squarefree, coprime to `A₀` and `S`. -/
def classRootMod (A₀ B₀ S f₀ L : K[X]) : K[X] :=
  if h : L.Monic ∧ Squarefree L ∧ IsCoprime L A₀ ∧ IsCoprime L S then
    (existsUnique_classRootMod (A₀ := A₀) (B₀ := B₀) (S := S) (f₀ := f₀)
      h.1 h.2.1 h.2.2.1 h.2.2.2).exists.choose
  else 0

theorem classRootMod_spec {A₀ B₀ S f₀ L : K[X]}
    (hL : L.Monic) (hsq : Squarefree L) (hcopA : IsCoprime L A₀) (hcopS : IsCoprime L S) :
    (classRootMod A₀ B₀ S f₀ L).degree < L.degree ∧
      L ∣ (A₀ * (f₀ + S * classRootMod A₀ B₀ S f₀ L) ^ 2 + B₀) := by
  unfold classRootMod
  rw [dite_eq_left ⟨hL, hsq, hcopA, hcopS⟩]
  exact (existsUnique_classRootMod (A₀ := A₀) (B₀ := B₀) (S := S) (f₀ := f₀)
    hL hsq hcopA hcopS).exists.choose_spec

theorem classRootMod_degree_lt {A₀ B₀ S f₀ L : K[X]}
    (hL : L.Monic) (hsq : Squarefree L) (hcopA : IsCoprime L A₀) (hcopS : IsCoprime L S) :
    (classRootMod A₀ B₀ S f₀ L).degree < L.degree :=
  (classRootMod_spec hL hsq hcopA hcopS).1

theorem dvd_class_quad_iff_dvd_sub {A₀ B₀ S f₀ L : K[X]}
    (hL : L.Monic) (hsq : Squarefree L) (hcopA : IsCoprime L A₀) (hcopS : IsCoprime L S)
    (T : K[X]) :
    L ∣ (A₀ * (f₀ + S * T) ^ 2 + B₀) ↔ L ∣ (T - classRootMod A₀ B₀ S f₀ L) := by
  rw [dvd_quad_iff_dvd_sub_quadRootMod hL hsq hcopA]
  have hR : L ∣ (f₀ + S * classRootMod A₀ B₀ S f₀ L - quadRootMod A₀ B₀ L) :=
    (dvd_quad_iff_dvd_sub_quadRootMod (A₀ := A₀) (B₀ := B₀) hL hsq hcopA
      (f₀ + S * classRootMod A₀ B₀ S f₀ L)).mp
      (classRootMod_spec (A₀ := A₀) (B₀ := B₀) (S := S) (f₀ := f₀) hL hsq hcopA hcopS).2
  constructor
  · intro hT
    have hmul : L ∣ S * (T - classRootMod A₀ B₀ S f₀ L) := by
      have hsub := dvd_sub hT hR
      rwa [show (f₀ + S * T - quadRootMod A₀ B₀ L) -
          (f₀ + S * classRootMod A₀ B₀ S f₀ L - quadRootMod A₀ B₀ L) =
          S * (T - classRootMod A₀ B₀ S f₀ L) by ring] at hsub
    exact IsCoprime.dvd_of_dvd_mul_left hcopS hmul
  · intro hsub
    have hmul : L ∣ S * (T - classRootMod A₀ B₀ S f₀ L) := dvd_mul_of_dvd_right hsub S
    have heq : f₀ + S * T - quadRootMod A₀ B₀ L =
        S * (T - classRootMod A₀ B₀ S f₀ L) +
          (f₀ + S * classRootMod A₀ B₀ S f₀ L - quadRootMod A₀ B₀ L) := by ring
    rw [heq]
    exact dvd_add hmul hR

/-- Indicator `I_cls(L) ∈ {0, 1}` recording whether `classRootMod A₀ B₀ S f₀ L ∈ lowDegPoly K m`. -/
def classIndicatorI (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ S f₀ : K[X]) (m : ℕ) (L : K[X]) : ℤ :=
  if classRootMod A₀ B₀ S f₀ L ∈ lowDegPoly K m then 1 else 0

/-- Character-weighted squarefree indicator `fGen A₀ B₀ S f₀ A h B` from `CP20-Q4 §10`:
`1_{AB squarefree ∧ IsCoprime (A * B) S} * ψ(resInf (A * B) (h * classRootMod A₀ B₀ S f₀ (A * B)))`. -/
def fGen (A₀ B₀ S f₀ A h B : K[X]) : ℝ :=
  if Squarefree (A * B) ∧ IsCoprime (A * B) S then
    (psi (resInf (A * B) (h * classRootMod A₀ B₀ S f₀ (A * B))) : ℝ)
  else 0

theorem abs_fGen_le_one (A₀ B₀ S f₀ A h B : K[X]) :
    |fGen A₀ B₀ S f₀ A h B| ≤ 1 := by
  unfold fGen
  split_ifs
  · rcases psi_eq_one_or_neg_one (resInf (A * B) (h * classRootMod A₀ B₀ S f₀ (A * B))) with h1 | h1 <;>
      simp [h1]
  · simp

/-- Explicit outer-range analytic interface for general inseparable quadratics `Y = A₀ F^2 + B₀`
on admissible boundary classes modulo `S` (`CP20-Q4 §10`). -/
structure GeneralOuterHyp (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ S : K[X]) : Prop where
  wronskian_ne_zero : wronskian A₀ B₀ ≠ 0
  outer_decay :
    ∃ J : ℕ, ∃ C_out : ℝ, 0 < C_out ∧ ∃ c_out : ℝ, 0 < c_out ∧ ∃ N_out : ℕ,
      ∀ n : ℕ, N_out ≤ n → ∀ γ : K, γ ≠ 0 →
      ∀ f₀ ∈ polyBox K γ n, IsCoprime (A₀ * f₀ ^ 2 + B₀) S →
      let m := n - S.natDegree - J
      ∀ d : ℕ, outerL0 n + S.natDegree ≤ d → d ≤ n →
        |genOuterCoeff K A₀ B₀ S f₀ m (n - d)| ≤
          C_out * Real.exp (-c_out * (Real.log (n : ℝ)) ^ 2)

/-- Explicit inner-range correlation and uniform root distribution interface on divisors
coprime to `S` (`CP20-Q4 §10`, eqs. (5) & (8)). -/
structure GeneralCorrelationHyp (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ S : K[X]) : Prop where
  corr_eq5 :
    ∀ J : ℕ, ∃ C₅ : ℝ, 0 < C₅ ∧ ∃ N₅ : ℕ, ∀ n d r : ℕ,
      N₅ ≤ n → 1 ≤ d → d ≤ (n - S.natDegree - J) / 10 ^ 6 →
      r ≤ (n - S.natDegree - J) / 1000 →
      ∀ γ : K, γ ≠ 0 → ∀ f₀ ∈ polyBox K γ n, IsCoprime (A₀ * f₀ ^ 2 + B₀) S →
      let m := n - S.natDegree - J
      ∀ A A' : K[X], A ∈ sqfMonicsCoprime K S r → A' ∈ sqfMonicsCoprime K S r →
      ∀ h h' : K[X], h ∈ lowDegPoly K d → h' ∈ lowDegPoly K d →
      h ≠ 0 → h' ≠ 0 → h * A' ≠ h' * A →
      |(1 / (Fintype.card K : ℝ) ^ (m + d - r)) *
        ∑ B ∈ CP20.Divisor.monics K (m + d - r),
          fGen A₀ B₀ S f₀ A h B * fGen A₀ B₀ S f₀ A' h' B| ≤
        C₅ * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 100)
  unif_eq8 :
    ∀ J : ℕ, ∃ C₈ : ℝ, 0 < C₈ ∧ ∃ N₈ : ℕ, ∀ n d : ℕ,
      N₈ ≤ n → 1 ≤ d → d ≤ (n - S.natDegree - J) / 10 ^ 6 →
      ∀ γ : K, γ ≠ 0 → ∀ f₀ ∈ polyBox K γ n, IsCoprime (A₀ * f₀ ^ 2 + B₀) S →
      let m := n - S.natDegree - J
      ∀ U : K[X], U.Monic → Squarefree U → IsCoprime U S → U.natDegree ≤ m / 1000 →
      |(((sqfMultiplesCoprime K S U (m + d)).filter
          (fun L => classRootMod A₀ B₀ S f₀ L ∈ lowDegPoly K m)).card : ℝ) /
          (Fintype.card K : ℝ) ^ m -
        ((sqfMultiplesCoprime K S U (m + d)).card : ℝ) /
          (Fintype.card K : ℝ) ^ (m + d)| ≤
        C₈ * (Fintype.card K : ℝ) ^ (-(U.natDegree : ℝ) + (d : ℝ) - (m : ℝ) / 100)

end GeneralDefinitions

/-! ### Basic Algebraic & Combinatorial Helpers for General Quadratics and Classes -/

section GeneralBasicHelpers

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- Coprimality with `S` implies coprimality with any nonzero polynomial whose primes divide `S`. -/
lemma isCoprime_of_primes_dvd {X Y S : K[X]} (hY : Y ≠ 0)
    (hsub : ∀ P ∈ CP20.Divisor.primes Y, P ∣ S) (hcop : IsCoprime X S) :
    IsCoprime X Y := by
  refine EuclideanDomain.gcd_isUnit_iff.mp ?_
  by_contra hnu
  set g := EuclideanDomain.gcd X Y
  have hg0 : g ≠ 0 := by
    intro h0
    have hY0 : Y = 0 := zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right X Y)
    exact hY hY0
  obtain ⟨P₀, hP₀i, hP₀g⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg0
  set P := normalize P₀
  have hPi : Irreducible P := (normalize_associated P₀).irreducible_iff.mpr hP₀i
  have hPm : P.Monic := Polynomial.monic_normalize hP₀i.ne_zero
  have hPg : P ∣ g := ((normalize_associated P₀).dvd_iff_dvd_left).mpr hP₀g
  have hPX : P ∣ X := hPg.trans (EuclideanDomain.gcd_dvd_left X Y)
  have hPY : P ∣ Y := hPg.trans (EuclideanDomain.gcd_dvd_right X Y)
  have hPpr : P ∈ CP20.Divisor.primes Y := (CP20.Divisor.mem_primes hY).mpr ⟨hPi, hPm, hPY⟩
  have hPS : P ∣ S := hsub P hPpr
  obtain ⟨a, b, hab⟩ := hcop
  have hP1 : P ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right hPX a) (dvd_mul_of_dvd_right hPS b)
  exact hPi.not_isUnit (isUnit_of_dvd_one hP1)

omit [Fintype K] in
/-- If `A₀ ≠ 0`, `wronskian A₀ B₀ ≠ 0`, every prime of `A₀ * W₀` divides `S`, and
`IsCoprime (A₀ * F ^ 2 + B₀) S`, then `A₀ * F ^ 2 + B₀` is squarefree. -/
theorem squarefree_quad_of_isCoprime_S {A₀ B₀ S F : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    (hcop : IsCoprime (A₀ * F ^ 2 + B₀) S) :
    Squarefree (A₀ * F ^ 2 + B₀) :=
  squarefree_quad_of_isCoprime_badMod
    (isCoprime_of_primes_dvd (mul_ne_zero hA₀ hW₀) hS_bad hcop)

omit [Fintype K] [CharP K 2] in
/-- Under `A₀ ≠ 0`, `wronskian A₀ B₀ ≠ 0`, and `hS_bad`, coprimality with `S` implies
coprimality with `A₀`. -/
lemma isCoprime_A₀_of_isCoprime_S {A₀ B₀ S L : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    (hcop : IsCoprime L S) :
    IsCoprime L A₀ := by
  refine isCoprime_of_primes_dvd hA₀ (fun P hP => hS_bad P ?_) hcop
  obtain ⟨hPi, hPm, hPA⟩ := (CP20.Divisor.mem_primes hA₀).mp hP
  exact (CP20.Divisor.mem_primes (mul_ne_zero hA₀ hW₀)).mpr
    ⟨hPi, hPm, dvd_mul_of_dvd_left hPA _⟩

omit [Fintype K] [CharP K 2] in
/-- Under `A₀ ≠ 0`, `wronskian A₀ B₀ ≠ 0`, `S.Monic`, and `hS_bad`,
`primes A₀ ⊆ primes S`. -/
lemma primes_A₀_subset_primes_S {A₀ B₀ S : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0) (hSmon : S.Monic)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S) :
    CP20.Divisor.primes A₀ ⊆ CP20.Divisor.primes S := by
  intro P hP
  obtain ⟨hPi, hPm, hPA⟩ := (CP20.Divisor.mem_primes hA₀).mp hP
  have hPbad : P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀) :=
    (CP20.Divisor.mem_primes (mul_ne_zero hA₀ hW₀)).mpr ⟨hPi, hPm, dvd_mul_of_dvd_left hPA _⟩
  exact (CP20.Divisor.mem_primes hSmon.ne_zero).mpr ⟨hPi, hPm, hS_bad P hPbad⟩

omit [CharP K 2] in
/-- Degree, leading coefficient, and nonvanishing of `A₀ * F ^ 2 + B₀` for `F ∈ polyBox K γ n`
when `B₀.natDegree < 2 * n + A₀.natDegree`. -/
theorem generalQuad_props {A₀ B₀ : K[X]} (hA₀ : A₀ ≠ 0) {γ : K} (hγ : γ ≠ 0) {n : ℕ}
    (hdegB : B₀.natDegree < 2 * n + A₀.natDegree) {F : K[X]} (hF : F ∈ polyBox K γ n) :
    (A₀ * F ^ 2 + B₀).natDegree = 2 * n + A₀.natDegree ∧
    (A₀ * F ^ 2 + B₀).leadingCoeff = A₀.leadingCoeff * γ ^ 2 ∧
    A₀ * F ^ 2 + B₀ ≠ 0 := by
  obtain ⟨hFdeg, hFlc⟩ := (mem_polyBox hγ).mp hF
  have hF0 : F ≠ 0 := ne_zero_of_mem_polyBox hγ hF
  have hAF2_0 : A₀ * F ^ 2 ≠ 0 := mul_ne_zero hA₀ (pow_ne_zero 2 hF0)
  have hAF2_deg : (A₀ * F ^ 2).natDegree = 2 * n + A₀.natDegree := by
    rw [natDegree_mul hA₀ (pow_ne_zero 2 hF0), natDegree_pow, hFdeg]; omega
  have hAF2_lc : (A₀ * F ^ 2).leadingCoeff = A₀.leadingCoeff * γ ^ 2 := by
    rw [leadingCoeff_mul, leadingCoeff_pow, hFlc]
  have hBlt : B₀.degree < (A₀ * F ^ 2).degree := by
    by_cases hB0 : B₀ = 0
    · rw [hB0, degree_zero, degree_eq_natDegree hAF2_0]
      exact WithBot.bot_lt_coe _
    · rw [degree_eq_natDegree hB0, degree_eq_natDegree hAF2_0, hAF2_deg]
      exact_mod_cast hdegB
  have hdeg_eq : (A₀ * F ^ 2 + B₀).degree = ((2 * n + A₀.natDegree : ℕ) : WithBot ℕ) := by
    rw [degree_add_eq_left_of_degree_lt hBlt, degree_eq_natDegree hAF2_0, hAF2_deg]
  have hnat : (A₀ * F ^ 2 + B₀).natDegree = 2 * n + A₀.natDegree :=
    natDegree_eq_of_degree_eq_some hdeg_eq
  have hlc : (A₀ * F ^ 2 + B₀).leadingCoeff = A₀.leadingCoeff * γ ^ 2 := by
    rw [leadingCoeff_add_of_degree_lt' hBlt, hAF2_lc]
  have hne : A₀ * F ^ 2 + B₀ ≠ 0 := by
    intro h0
    rw [h0, leadingCoeff_zero] at hlc
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hA₀) (pow_ne_zero 2 hγ) hlc.symm
  exact ⟨hnat, hlc, hne⟩

/-- Properties of `monicGenY A₀ B₀ γ F` on an admissible polynomial `F ∈ polyBox K γ n`. -/
theorem monicGenY_props {A₀ B₀ S : K[X]} (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    {γ : K} (hγ : γ ≠ 0) {n : ℕ} (hdegB : B₀.natDegree < 2 * n + A₀.natDegree)
    {F : K[X]} (hF : F ∈ polyBox K γ n) (hcopY : IsCoprime (A₀ * F ^ 2 + B₀) S) :
    (monicGenY A₀ B₀ γ F).Monic ∧
    Squarefree (monicGenY A₀ B₀ γ F) ∧
    (monicGenY A₀ B₀ γ F).natDegree = 2 * n + A₀.natDegree ∧
    Associated (monicGenY A₀ B₀ γ F) (A₀ * F ^ 2 + B₀) ∧
    IsCoprime (monicGenY A₀ B₀ γ F) S := by
  obtain ⟨hdeg, hlc, _⟩ := generalQuad_props hA₀ hγ hdegB hF
  have hlead_ne : A₀.leadingCoeff * γ ^ 2 ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hA₀) (pow_ne_zero 2 hγ)
  have hinv : (A₀.leadingCoeff * γ ^ 2)⁻¹ ≠ 0 := inv_ne_zero hlead_ne
  have hunit : IsUnit (C ((A₀.leadingCoeff * γ ^ 2)⁻¹)) := isUnit_C.mpr hinv.isUnit
  have hassoc : Associated (monicGenY A₀ B₀ γ F) (A₀ * F ^ 2 + B₀) :=
    associated_unit_mul_left (A₀ * F ^ 2 + B₀) (C ((A₀.leadingCoeff * γ ^ 2)⁻¹)) hunit
  have hmon : (monicGenY A₀ B₀ γ F).Monic := by
    rw [Polynomial.Monic, monicGenY, leadingCoeff_mul, leadingCoeff_C, hlc,
      inv_mul_cancel₀ hlead_ne]
  have hsq : Squarefree (monicGenY A₀ B₀ γ F) :=
    hassoc.squarefree_iff.mpr (squarefree_quad_of_isCoprime_S hA₀ hW₀ hS_bad hcopY)
  have hnat : (monicGenY A₀ B₀ γ F).natDegree = 2 * n + A₀.natDegree := by
    rw [monicGenY, natDegree_C_mul hinv, hdeg]
  have hcopM : IsCoprime (monicGenY A₀ B₀ γ F) S := by
    unfold monicGenY
    have hcopC : IsCoprime (C ((A₀.leadingCoeff * γ ^ 2)⁻¹)) S :=
      ⟨C (A₀.leadingCoeff * γ ^ 2), 0, by
        rw [zero_mul, add_zero, ← C_mul, mul_inv_cancel₀ hlead_ne, map_one]⟩
    exact hcopC.mul_left hcopY
  exact ⟨hmon, hsq, hnat, hassoc, hcopM⟩

omit [CharP K 2] in
lemma card_polyClass {S f₀ : K[X]} (hS : S ≠ 0) (m : ℕ) :
    (polyClass K S f₀ m).card = Fintype.card K ^ m := by
  have hinj : Function.Injective (fun T : K[X] => f₀ + S * T) :=
    fun T₁ T₂ h => mul_left_cancel₀ hS (add_left_cancel h)
  rw [polyClass, Finset.card_image_of_injective _ hinj, card_lowDegPoly]

omit [CharP K 2] in
lemma polyClass_subset_polyBox {S f₀ : K[X]} (hS : S.Monic) {γ : K} {n m : ℕ}
    (hf₀ : f₀ ∈ polyBox K γ n) (hSm : S.natDegree + m ≤ n) :
    polyClass K S f₀ m ⊆ polyBox K γ n := by
  intro F hF
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hF
  rw [mem_polyBox_iff_sub] at hf₀ ⊢
  have hST : S * T ∈ lowDegPoly K n := by
    rw [mem_lowDegPoly] at hT ⊢
    by_cases hT0 : T = 0
    · simp [hT0]
    · rw [degree_mul, degree_eq_natDegree hS.ne_zero]
      have hTlt : T.natDegree < m := (natDegree_lt_iff_degree_lt hT0).mpr hT
      rw [degree_eq_natDegree hT0]
      exact_mod_cast (show S.natDegree + T.natDegree < n by omega)
  have heq : f₀ + S * T - C γ * X ^ n = (f₀ - C γ * X ^ n) + S * T := by ring
  rw [heq]
  exact lowDegPoly_add hf₀ hST

omit [Fintype K] [CharP K 2] in
lemma isCoprime_quad_of_mem_polyClass {A₀ B₀ S f₀ T : K[X]}
    (hcop : IsCoprime (A₀ * f₀ ^ 2 + B₀) S) :
    IsCoprime (A₀ * (f₀ + S * T) ^ 2 + B₀) S := by
  obtain ⟨a, b, hab⟩ := hcop
  refine ⟨a, b - a * (A₀ * (2 * f₀ * T + S * T ^ 2)), ?_⟩
  linear_combination hab

/-- Short-modulus exact equidistribution on `polyClass K S f₀ m`:
for monic squarefree `M` with `IsCoprime M A₀`, `IsCoprime M S`, and `M.natDegree ≤ m`,
`#{F ∈ polyClass K S f₀ m : M ∣ (A₀ * F ^ 2 + B₀)} = |K| ^ (m - M.natDegree)`. -/
theorem card_polyClass_dvd_generalQuad {A₀ B₀ S f₀ M : K[X]}
    (hS : S ≠ 0) (hM : M.Monic) (hsq : Squarefree M)
    (hcopA : IsCoprime M A₀) (hcopS : IsCoprime M S) {m : ℕ} (hdeg : M.natDegree ≤ m) :
    ((polyClass K S f₀ m).filter fun F => M ∣ (A₀ * F ^ 2 + B₀)).card =
      Fintype.card K ^ (m - M.natDegree) := by
  rw [← card_lowDegPoly K (m - M.natDegree)]
  symm
  set R := classRootMod A₀ B₀ S f₀ M
  have hRlt : R.degree < (m : WithBot ℕ) :=
    (classRootMod_degree_lt (f₀ := f₀) hM hsq hcopA hcopS).trans_le
      (by rw [degree_eq_natDegree hM.ne_zero]; exact_mod_cast hdeg)
  refine Finset.card_bij (fun Q _ => f₀ + S * (R + M * Q)) ?_ ?_ ?_
  · intro Q hQ
    have hMQ : M * Q ∈ lowDegPoly K m := by
      rw [mem_lowDegPoly] at hQ ⊢
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · rw [degree_mul, degree_eq_natDegree hM.ne_zero, degree_eq_natDegree hQ0]
        have hQlt : Q.natDegree < m - M.natDegree := (natDegree_lt_iff_degree_lt hQ0).mpr hQ
        exact_mod_cast (show M.natDegree + Q.natDegree < m by omega)
    have hTmem : R + M * Q ∈ lowDegPoly K m := lowDegPoly_add (mem_lowDegPoly.mpr hRlt) hMQ
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨R + M * Q, hTmem, rfl⟩, ?_⟩
    rw [dvd_class_quad_iff_dvd_sub hM hsq hcopA hcopS]
    change M ∣ R + M * Q - R
    rw [add_sub_cancel_left]
    exact dvd_mul_right M Q
  · intro Q₁ _ Q₂ _ hEq
    exact mul_left_cancel₀ hM.ne_zero (add_left_cancel (mul_left_cancel₀ hS (add_left_cancel hEq)))
  · intro F hF
    obtain ⟨hFcls, hFdvd⟩ := Finset.mem_filter.mp hF
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hFcls
    obtain ⟨Q, hQ⟩ := (dvd_class_quad_iff_dvd_sub hM hsq hcopA hcopS T).mp hFdvd
    have hQmem : Q ∈ lowDegPoly K (m - M.natDegree) := by
      rw [mem_lowDegPoly]
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have hTR : (T - R).degree < (m : WithBot ℕ) :=
          (degree_sub_le T R).trans_lt (max_lt (mem_lowDegPoly.mp hT) hRlt)
        rw [hQ, degree_mul, degree_eq_natDegree hM.ne_zero, degree_eq_natDegree hQ0] at hTR
        have hlt : M.natDegree + Q.natDegree < m := by exact_mod_cast hTR
        rw [degree_eq_natDegree hQ0]
        exact_mod_cast (show Q.natDegree < m - M.natDegree by omega)
    refine ⟨Q, hQmem, ?_⟩
    rw [← hQ, add_sub_cancel]

/-- Large-divisor transposition on `polyClass K S f₀ m`:
for monic squarefree `L` of degree `m + d` (`d ≥ 1`) with `IsCoprime L A₀` and `IsCoprime L S`,
`#{F ∈ polyClass K S f₀ m : L ∣ (A₀ * F ^ 2 + B₀)} = if classRootMod ... ∈ lowDegPoly K m then 1 else 0`. -/
theorem card_polyClass_large_divisor {A₀ B₀ S f₀ L : K[X]}
    (_hS : S ≠ 0) {m d : ℕ} (hd : 1 ≤ d)
    (hL : L.Monic) (hsq : Squarefree L) (hcopA : IsCoprime L A₀) (hcopS : IsCoprime L S)
    (hLdeg : L.natDegree = m + d) :
    ((polyClass K S f₀ m).filter fun F => L ∣ (A₀ * F ^ 2 + B₀)).card =
      if classRootMod A₀ B₀ S f₀ L ∈ lowDegPoly K m then 1 else 0 := by
  have hiff : ∀ T ∈ lowDegPoly K m,
      L ∣ (A₀ * (f₀ + S * T) ^ 2 + B₀) ↔ T = classRootMod A₀ B₀ S f₀ L := by
    intro T hT
    rw [dvd_class_quad_iff_dvd_sub hL hsq hcopA hcopS T]
    constructor
    · intro hdvd
      have hTlt : T.degree < L.degree := by
        rw [degree_eq_natDegree hL.ne_zero, hLdeg]
        exact (mem_lowDegPoly.mp hT).trans (by exact_mod_cast (show m < m + d by omega))
      have hsub_lt : (T - classRootMod A₀ B₀ S f₀ L).degree < L.degree :=
        (degree_sub_le _ _).trans_lt (max_lt hTlt (classRootMod_degree_lt hL hsq hcopA hcopS))
      by_contra hne
      exact (not_le_of_gt hsub_lt) (degree_le_of_dvd hdvd (sub_ne_zero.mpr hne))
    · rintro rfl; simp
  split_ifs with hRmem
  · refine Finset.card_eq_one.mpr ⟨f₀ + S * classRootMod A₀ B₀ S f₀ L, ?_⟩
    ext F
    simp only [Finset.mem_filter, polyClass, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨T, hT, rfl⟩, hLd⟩
      rw [(hiff T hT).mp hLd]
    · rintro rfl
      exact ⟨⟨classRootMod A₀ B₀ S f₀ L, hRmem, rfl⟩, (hiff _ hRmem).mpr rfl⟩
  · refine Finset.card_eq_zero.mpr ?_
    ext F
    simp only [Finset.mem_filter, polyClass, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨T, hT, rfl⟩ hLd
    rw [(hiff T hT).mp hLd] at hT
    exact hRmem hT

theorem card_polyClass_large_divisor_int {A₀ B₀ S f₀ L : K[X]}
    (hS : S ≠ 0) {m d : ℕ} (hd : 1 ≤ d)
    (hL : L.Monic) (hsq : Squarefree L) (hcopA : IsCoprime L A₀) (hcopS : IsCoprime L S)
    (hLdeg : L.natDegree = m + d) :
    (((polyClass K S f₀ m).filter fun F => L ∣ (A₀ * F ^ 2 + B₀)).card : ℤ) =
      classIndicatorI K A₀ B₀ S f₀ m L := by
  rw [card_polyClass_large_divisor hS hd hL hsq hcopA hcopS hLdeg]
  unfold classIndicatorI
  split_ifs <;> rfl

/-- Anti-triangular Fourier detector for `classIndicatorI` (`CP20-Q4 §10`, eq. (4) with `c_h = 1`):
for monic squarefree `L` of degree `m + d` (`d ≥ 1`) coprime to `A₀` and `S`,
`q ^ d * classIndicatorI L - 1 = ∑_{h ∈ nonzeroDegLT K d} ψ(resInf L (h * classRootMod L))`. -/
theorem fourier_detector_classIndicatorI {A₀ B₀ S f₀ L : K[X]} {m d : ℕ} (hd1 : 1 ≤ d)
    (hL : L.Monic) (hsq : Squarefree L) (hcopA : IsCoprime L A₀) (hcopS : IsCoprime L S)
    (hLdeg : L.natDegree = m + d) :
    (Fintype.card K : ℤ) ^ d * classIndicatorI K A₀ B₀ S f₀ m L - 1 =
      ∑ h ∈ nonzeroDegLT K d, psi (resInf L (h * classRootMod A₀ B₀ S f₀ L)) := by
  have hRlt : (classRootMod A₀ B₀ S f₀ L).degree < ((m + d : ℕ) : WithBot ℕ) := by
    have h1 := classRootMod_degree_lt (A₀ := A₀) (B₀ := B₀) (S := S) (f₀ := f₀) hL hsq hcopA hcopS
    rwa [degree_eq_natDegree hL.ne_zero, hLdeg] at h1
  have hdet := sum_psi_resInf_mul_eq hL hLdeg hRlt
  rw [lowDegPoly_eq_insert_zero_nonzeroDegLT hd1,
    Finset.sum_insert (zero_notMem_nonzeroDegLT d), zero_mul, resInf_zero, psi_zero] at hdet
  have hrhs : (if (classRootMod A₀ B₀ S f₀ L).degree < (m : WithBot ℕ)
      then (Fintype.card K : ℤ) ^ d else 0) =
      (Fintype.card K : ℤ) ^ d * classIndicatorI K A₀ B₀ S f₀ m L := by
    unfold classIndicatorI
    by_cases hmem : classRootMod A₀ B₀ S f₀ L ∈ lowDegPoly K m
    · have hlt : (classRootMod A₀ B₀ S f₀ L).degree < (m : WithBot ℕ) := mem_lowDegPoly.mp hmem
      simp [hmem, hlt]
    · have hnlt : ¬ (classRootMod A₀ B₀ S f₀ L).degree < (m : WithBot ℕ) :=
        fun h => hmem (mem_lowDegPoly.mpr h)
      simp [hmem, hnlt]
  rw [hrhs] at hdet
  omega

end GeneralBasicHelpers

/-! ### Section 1: Unsigned Coprime Möbius Series `uSeq` / `uCoeff`, Admissible Density, and `sqfMultiplesCoprime` -/

section UnsignedCoprimeSeries

variable {K : Type} [Field K] [Fintype K]

/-- Normalized coprime Möbius coefficient for a finite set of monic irreducibles `Pset`:
`uSeq K Pset j = q^(-j) * ∑_{M ∈ sqfMonics K j, ∀ P ∈ Pset, ¬ P ∣ M} μ(M)`. -/
def uSeq (K : Type) [Field K] [Fintype K] (Pset : Finset K[X]) (j : ℕ) : ℝ :=
  (1 / (Fintype.card K : ℝ) ^ j) *
    ∑ M ∈ (sqfMonics K j).filter (fun M => ∀ P ∈ Pset, ¬ P ∣ M), (CP20.mobius M : ℝ)

/-- Normalized coprime Möbius coefficient modulo `S`:
`uCoeff K S j = q^(-j) * ∑_{M ∈ sqfMonicsCoprime K S j} μ(M)`. -/
def uCoeff (K : Type) [Field K] [Fintype K] (S : K[X]) (j : ℕ) : ℝ :=
  (1 / (Fintype.card K : ℝ) ^ j) *
    ∑ M ∈ sqfMonicsCoprime K S j, (CP20.mobius M : ℝ)

omit [Fintype K] in
/-- `IsCoprime M S ↔ ∀ P ∈ primes S, ¬ P ∣ M` for nonzero `S`. -/
lemma isCoprime_iff_forall_primes_not_dvd {M S : K[X]} (hS : S ≠ 0) :
    IsCoprime M S ↔ ∀ P ∈ CP20.Divisor.primes S, ¬ P ∣ M := by
  constructor
  · intro hcop P hP hPM
    obtain ⟨hPi, _, hPS⟩ := (CP20.Divisor.mem_primes hS).mp hP
    obtain ⟨a, b, hab⟩ := hcop
    have hP1 : P ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hPM a) (dvd_mul_of_dvd_right hPS b)
    exact hPi.not_isUnit (isUnit_of_dvd_one hP1)
  · intro hall
    refine EuclideanDomain.gcd_isUnit_iff.mp ?_
    by_contra hnu
    set g := EuclideanDomain.gcd M S
    have hg0 : g ≠ 0 := by
      intro h0
      exact hS (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right M S))
    obtain ⟨P₀, hP₀i, hP₀g⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg0
    set P := normalize P₀
    have hPi : Irreducible P := (normalize_associated P₀).irreducible_iff.mpr hP₀i
    have hPm : P.Monic := Polynomial.monic_normalize hP₀i.ne_zero
    have hPg : P ∣ g := ((normalize_associated P₀).dvd_iff_dvd_left).mpr hP₀g
    exact hall P ((CP20.Divisor.mem_primes hS).mpr
      ⟨hPi, hPm, hPg.trans (EuclideanDomain.gcd_dvd_right M S)⟩)
      (hPg.trans (EuclideanDomain.gcd_dvd_left M S))

lemma uCoeff_eq_uSeq {S : K[X]} (hS : S ≠ 0) (j : ℕ) :
    uCoeff K S j = uSeq K (CP20.Divisor.primes S) j := by
  unfold uCoeff uSeq sqfMonicsCoprime
  congr 2
  ext M
  simp only [Finset.mem_filter, isCoprime_iff_forall_primes_not_dvd hS]

lemma uSeq_empty (j : ℕ) :
    uSeq K ∅ j = if j = 0 then 1 else if j = 1 then -1 else 0 := by
  unfold uSeq
  have hfilt : (sqfMonics K j).filter (fun M => ∀ P ∈ (∅ : Finset K[X]), ¬ P ∣ M) =
      sqfMonics K j := by simp
  rw [hfilt]
  have hsum : ∑ M ∈ sqfMonics K j, (CP20.mobius M : ℝ) = (CP20.Divisor.muSum K j : ℝ) := by
    exact_mod_cast sum_sqfMonics_mobius_eq_muSum (K := K) j
  rw [hsum]
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  rcases j with _ | _ | k
  · simp [CP20.Divisor.muSum_zero]
  · simp [CP20.Divisor.muSum_one, hq_pos.ne']
  · simp [CP20.Divisor.complete_cancellation K (by omega : 2 ≤ k + 2)]

omit [Fintype K] in
/-- Reusable helper: product of coprime squarefree polynomials is squarefree. -/
lemma gen_squarefree_mul_of_coprime {A B : K[X]}
    (hA : Squarefree A) (hB : Squarefree B) (hcop : IsCoprime A B) :
    Squarefree (A * B) := by
  intro d hd
  have h1 : d ∣ A * B := dvd_trans (dvd_mul_right d d) hd
  set g₁ := EuclideanDomain.gcd d A
  set g₂ := EuclideanDomain.gcd d B
  have hg₁d : g₁ ∣ d := EuclideanDomain.gcd_dvd_left d A
  have hg₁A : g₁ ∣ A := EuclideanDomain.gcd_dvd_right d A
  have hg₂d : g₂ ∣ d := EuclideanDomain.gcd_dvd_left d B
  have hg₂B : g₂ ∣ B := EuclideanDomain.gcd_dvd_right d B
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨qA, hqA⟩ := hg₁A
  obtain ⟨qB, hqB⟩ := hg₂B
  have hcop_g1B : IsCoprime g₁ B := ⟨u * qA, v, by rw [← huv, hqA]; ring⟩
  have hcop_g2A : IsCoprime g₂ A := ⟨v * qB, u, by rw [← huv, hqB]; ring⟩
  have hg₁sq : g₁ * g₁ ∣ A :=
    (hcop_g1B.mul_left hcop_g1B).dvd_of_dvd_mul_right (dvd_trans (mul_dvd_mul hg₁d hg₁d) hd)
  have hg₂sq : g₂ * g₂ ∣ B :=
    (hcop_g2A.mul_left hcop_g2A).dvd_of_dvd_mul_left (dvd_trans (mul_dvd_mul hg₂d hg₂d) hd)
  have hd_copAB : IsCoprime d (A * B) :=
    (EuclideanDomain.gcd_isUnit_iff.mp (hA g₁ hg₁sq)).mul_right
      (EuclideanDomain.gcd_isUnit_iff.mp (hB g₂ hg₂sq))
  obtain ⟨u', v', huv'⟩ := hd_copAB
  exact isUnit_of_dvd_one (by
    rw [← huv']
    exact dvd_add (dvd_mul_left d u') (dvd_trans h1 (dvd_mul_left (A * B) v')))

omit [Fintype K] in
/-- Reusable helper: two monic irreducibles dividing each other are equal. -/
lemma gen_eq_of_monic_irred_dvd {P Q : K[X]}
    (hPm : P.Monic) (hPi : Irreducible P) (hQm : Q.Monic) (hQi : Irreducible Q)
    (hdvd : P ∣ Q) : P = Q := by
  obtain ⟨R, hR⟩ := hdvd
  rcases hQi.isUnit_or_isUnit hR with hPunit | hRunit
  · exact (hPi.not_isUnit hPunit).elim
  · exact eq_of_monic_of_associated hPm hQm ⟨hRunit.unit, by rw [hRunit.unit_spec, ← hR]⟩

/-- Single-prime recurrence for `uSeq`:
inserting a monic irreducible `P ∉ Pset` into a finite set `Pset` of monic irreducibles gives
`uSeq (insert P Pset) j = uSeq Pset j + (if deg P ≤ j then q^(-deg P) * uSeq (insert P Pset) (j - deg P) else 0)`. -/
theorem uSeq_insert {Pset : Finset K[X]} (hPset : ∀ Q ∈ Pset, Q.Monic ∧ Irreducible Q)
    {P : K[X]} (hPnot : P ∉ Pset) (hPm : P.Monic) (hPi : Irreducible P) (j : ℕ) :
    uSeq K (insert P Pset) j =
      uSeq K Pset j +
        if P.natDegree ≤ j then
          ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹ * uSeq K (insert P Pset) (j - P.natDegree)
        else 0 := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  set A := (sqfMonics K j).filter (fun M => ∀ Q ∈ Pset, ¬ Q ∣ M)
  set A0 := A.filter (fun M => ¬ P ∣ M)
  set A1 := A.filter (fun M => P ∣ M)
  have hA0_eq : A0 = (sqfMonics K j).filter (fun M => ∀ Q ∈ insert P Pset, ¬ Q ∣ M) := by
    ext M
    simp only [A0, A, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hM, hPset'⟩, hP⟩
      refine ⟨hM, fun Q hQ => ?_⟩
      rcases hQ with rfl | hQPset
      · exact hP
      · exact hPset' Q hQPset
    · rintro ⟨hM, hall⟩
      exact ⟨⟨hM, fun Q hQ => hall Q (Or.inr hQ)⟩, hall P (Or.inl rfl)⟩
  have hsplit : ∑ M ∈ A, (CP20.mobius M : ℝ) =
      (∑ M ∈ A0, (CP20.mobius M : ℝ)) + (∑ M ∈ A1, (CP20.mobius M : ℝ)) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not A (fun M => P ∣ M) (fun M => (CP20.mobius M : ℝ))).symm
  have hA1_eq : ∑ M ∈ A1, (CP20.mobius M : ℝ) =
      if P.natDegree ≤ j then
        -∑ M' ∈ (sqfMonics K (j - P.natDegree)).filter (fun M' => ∀ Q ∈ insert P Pset, ¬ Q ∣ M'),
          (CP20.mobius M' : ℝ)
      else 0 := by
    split_ifs with hle
    · rw [← Finset.sum_neg_distrib]
      symm
      refine Finset.sum_bij (fun M' _ => P * M') ?_ ?_ ?_ ?_
      · intro M' hM'
        obtain ⟨hM'sqf, hall⟩ := Finset.mem_filter.mp hM'
        obtain ⟨hM'm, hM'd, hM'sq⟩ := mem_sqfMonics.mp hM'sqf
        have hP_not_M' : ¬ P ∣ M' := hall P (Finset.mem_insert_self P Pset)
        have hcop : IsCoprime P M' := hPi.coprime_iff_not_dvd.mpr hP_not_M'
        have hsqPM' : Squarefree (P * M') :=
          gen_squarefree_mul_of_coprime hPi.squarefree hM'sq hcop
        have hdegPM' : (P * M').natDegree = j := by
          rw [natDegree_mul hPm.ne_zero hM'm.ne_zero, hM'd]; omega
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨mem_sqfMonics.mpr ⟨hPm.mul hM'm, hdegPM', hsqPM'⟩, ?_⟩, dvd_mul_right P M'⟩
        intro Q hQ hQPM'
        obtain ⟨hQm, hQi⟩ := hPset Q hQ
        have hQneP : Q ≠ P := fun h => hPnot (h ▸ hQ)
        have hQnotM' : ¬ Q ∣ M' := hall Q (Finset.mem_insert_of_mem hQ)
        rcases (irreducible_iff_prime.mp hQi).dvd_or_dvd hQPM' with hQP | hQM'
        · exact hQneP (gen_eq_of_monic_irred_dvd hQm hQi hPm hPi hQP)
        · exact hQnotM' hQM'
      · intro M₁ _ M₂ _ hEq; exact mul_left_cancel₀ hPm.ne_zero hEq
      · intro M hM
        obtain ⟨hMA, hPM⟩ := Finset.mem_filter.mp hM
        obtain ⟨hMsqf, hMPset⟩ := Finset.mem_filter.mp hMA
        obtain ⟨hMm, hMd, hMsq⟩ := mem_sqfMonics.mp hMsqf
        obtain ⟨M', hM'eq⟩ := hPM
        have hM'm : M'.Monic := by
          have hlc : P.leadingCoeff * M'.leadingCoeff = 1 := by
            rw [← leadingCoeff_mul, ← hM'eq]; exact hMm.leadingCoeff
          rw [hPm.leadingCoeff, one_mul] at hlc
          exact hlc
        have hM'sq : Squarefree M' := hMsq.squarefree_of_dvd ⟨P, by rw [mul_comm, hM'eq]⟩
        have hM'd : M'.natDegree = j - P.natDegree := by
          have := natDegree_mul hPm.ne_zero hM'm.ne_zero
          rw [← hM'eq, hMd] at this; omega
        have hP_not_M' : ¬ P ∣ M' := by
          intro hPM'
          have hP2 : P * P ∣ M := by
            rw [hM'eq]
            exact mul_dvd_mul_left P hPM'
          exact hPi.not_isUnit (hMsq P hP2)
        refine ⟨M', Finset.mem_filter.mpr ⟨mem_sqfMonics.mpr ⟨hM'm, hM'd, hM'sq⟩, ?_⟩, hM'eq.symm⟩
        intro Q hQ hQM'
        rcases Finset.mem_insert.mp hQ with rfl | hQPset
        · exact hP_not_M' hQM'
        · exact hMPset Q hQPset (hQM'.trans ⟨P, by rw [mul_comm, hM'eq]⟩)
      · intro M' hM'
        obtain ⟨hM'sqf, hall⟩ := Finset.mem_filter.mp hM'
        obtain ⟨_, _, hM'sq⟩ := mem_sqfMonics.mp hM'sqf
        have hcop : IsCoprime P M' := hPi.coprime_iff_not_dvd.mpr (hall P (Finset.mem_insert_self P Pset))
        have hsqPM' : Squarefree (P * M') :=
          gen_squarefree_mul_of_coprime hPi.squarefree hM'sq hcop
        rw [CP20.mobius_mul hsqPM', CP20.mobius_irreducible hPi]
        push_cast; ring
    · refine Finset.sum_eq_zero fun M hM => ?_
      exfalso
      obtain ⟨hMsqf, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hM).1
      obtain ⟨hMm, hMd, _⟩ := mem_sqfMonics.mp hMsqf
      have hPM := (Finset.mem_filter.mp hM).2
      have := natDegree_le_of_dvd hPM hMm.ne_zero
      omega
  unfold uSeq
  change (1 / (Fintype.card K : ℝ) ^ j) * ∑ M ∈ (sqfMonics K j).filter (fun M => ∀ Q ∈ insert P Pset, ¬ Q ∣ M), _ =
    (1 / (Fintype.card K : ℝ) ^ j) * ∑ M ∈ A, (CP20.mobius M : ℝ) + _
  rw [← hA0_eq, hsplit, hA1_eq]
  split_ifs with hle
  · have hpow : (Fintype.card K : ℝ) ^ j =
        (Fintype.card K : ℝ) ^ P.natDegree * (Fintype.card K : ℝ) ^ (j - P.natDegree) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    have hqP : (Fintype.card K : ℝ) ^ P.natDegree ≠ 0 := (pow_pos hq_pos _).ne'
    have hqJ : (Fintype.card K : ℝ) ^ (j - P.natDegree) ≠ 0 := (pow_pos hq_pos _).ne'
    rw [hpow]
    field_simp [hqP, hqJ]
    ring
  · rw [add_zero, add_zero]

/-- Elementary geometric sum bound `∑_{k ∈ range M} (2 / 3) ^ k ≤ 3`. -/
lemma sum_two_thirds_pow_le (M : ℕ) :
    ∑ k ∈ Finset.range M, ((2 : ℝ) / 3) ^ k ≤ 3 := by
  have hgeom : ∑ i ∈ Finset.range M, ((2 : ℝ) / 3) ^ i =
      3 * (1 - ((2 : ℝ) / 3) ^ M) := by
    have h := geom_sum_eq (by norm_num : ((2 : ℝ) / 3) ≠ 1) M
    rw [h]
    ring
  rw [hgeom]
  have hnn : (0 : ℝ) ≤ ((2 : ℝ) / 3) ^ M := by positivity
  linarith

/-- Elementary geometric sum bound `∑_{k ∈ range M} (3 / 4) ^ k ≤ 4`. -/
lemma sum_three_fourths_pow_le (M : ℕ) :
    ∑ k ∈ Finset.range M, ((3 : ℝ) / 4) ^ k ≤ 4 := by
  have hgeom : ∑ i ∈ Finset.range M, ((3 : ℝ) / 4) ^ i =
      4 * (1 - ((3 : ℝ) / 4) ^ M) := by
    have h := geom_sum_eq (by norm_num : ((3 : ℝ) / 4) ≠ 1) M
    rw [h]
    ring
  rw [hgeom]
  have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 4) ^ M := by positivity
  linarith

/-- Elementary weighted geometric sum bound `∑_{k ∈ range M} (k : ℝ) * (3 / 4) ^ k ≤ 16`. -/
lemma sum_mul_three_fourths_pow_le (M : ℕ) :
    ∑ k ∈ Finset.range M, (k : ℝ) * ((3 : ℝ) / 4) ^ k ≤ 16 := by
  suffices h : ((1 : ℝ) / 4) * ∑ k ∈ Finset.range M, (k : ℝ) * ((3 : ℝ) / 4) ^ k ≤
      ∑ k ∈ Finset.range M, ((3 : ℝ) / 4) ^ k by
    linarith [sum_three_fourths_pow_le M]
  have hid : ∀ n : ℕ,
      ((1 : ℝ) / 4) * (∑ k ∈ Finset.range n, (k : ℝ) * ((3 : ℝ) / 4) ^ k) +
        (n : ℝ) * ((3 : ℝ) / 4) ^ n =
      ∑ k ∈ Finset.range n, ((3 : ℝ) / 4) ^ (k + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ t iht =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]
      push_cast
      have hstep : ((3 : ℝ) / 4) ^ (t + 1) = ((3 : ℝ) / 4) * ((3 : ℝ) / 4) ^ t := by ring
      rw [hstep]
      linarith
  have hnn : (0 : ℝ) ≤ (M : ℝ) * ((3 : ℝ) / 4) ^ M := by positivity
  have hle : ∑ k ∈ Finset.range M, ((3 : ℝ) / 4) ^ (k + 1) ≤
      ∑ k ∈ Finset.range M, ((3 : ℝ) / 4) ^ k := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [pow_succ]
    have h0 : (0 : ℝ) ≤ ((3 : ℝ) / 4) ^ k := by positivity
    linarith
  linarith [hid M]

/-- Elementary exponential decay of `uSeq`: for any finite set `Pset` of monic irreducibles,
`|uSeq K Pset j| ≤ 2 * 3 ^ Pset.card * (3 / 4) ^ j` for every `j : ℕ`. -/
theorem abs_uSeq_le {Pset : Finset K[X]} (hPset : ∀ Q ∈ Pset, Q.Monic ∧ Irreducible Q) (j : ℕ) :
    |uSeq K Pset j| ≤ 2 * (3 : ℝ) ^ Pset.card * ((3 : ℝ) / 4) ^ j := by
  induction Pset using Finset.induction_on generalizing j with
  | empty =>
    rw [uSeq_empty, Finset.card_empty, pow_zero, mul_one]
    rcases j with _ | _ | k
    · norm_num
    · norm_num
    · simp only [Nat.add_eq_zero_iff, and_false, ↓reduceIte,
        Nat.reduceEqDiff, abs_zero]
      positivity
  | @insert P Pset hPnot ih =>
    have hPset' : ∀ Q ∈ Pset, Q.Monic ∧ Irreducible Q := fun Q hQ =>
      hPset Q (Finset.mem_insert_of_mem hQ)
    obtain ⟨hPm, hPi⟩ := hPset P (Finset.mem_insert_self P Pset)
    have hdegP : 1 ≤ P.natDegree := natDegree_pos_of_monic_irreducible hPm hPi
    have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
    have hqinv : ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹ ≤ ((1 : ℝ) / 2) ^ P.natDegree := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (by rw [one_div]; exact inv_anti₀ (by norm_num) hq2) _
    have hratio : ((1 : ℝ) / 2) ^ P.natDegree ≤ (2 / 3 : ℝ) * ((3 : ℝ) / 4) ^ P.natDegree := by
      have h1 : ((1 : ℝ) / 2) ^ P.natDegree = ((2 : ℝ) / 3) ^ P.natDegree * ((3 : ℝ) / 4) ^ P.natDegree := by
        rw [← mul_pow]; norm_num
      rw [h1]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc
        ((2 : ℝ) / 3) ^ P.natDegree ≤ ((2 : ℝ) / 3) ^ (1 : ℕ) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hdegP
        _ = 2 / 3 := pow_one _
    -- Strong induction on `j` using `uSeq_insert`!
    rw [Finset.card_insert_of_notMem hPnot, pow_succ]
    induction j using Nat.strong_induction_on with
    | h j ihj =>
      rw [uSeq_insert hPset' hPnot hPm hPi j]
      refine (abs_add_le _ _).trans ?_
      have h1 : |uSeq K Pset j| ≤ 2 * (3 : ℝ) ^ Pset.card * ((3 : ℝ) / 4) ^ j := ih hPset' j
      split_ifs with hle
      · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹)]
        have h2 := ihj (j - P.natDegree) (by omega)
        have hpow_j : ((3 : ℝ) / 4) ^ P.natDegree * ((3 : ℝ) / 4) ^ (j - P.natDegree) =
            ((3 : ℝ) / 4) ^ j := by
          rw [← pow_add, Nat.add_sub_of_le hle]
        have h3 : ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹ *
            |uSeq K (insert P Pset) (j - P.natDegree)| ≤
            ((2 : ℝ) / 3) * (2 * ((3 : ℝ) ^ Pset.card * 3) * ((3 : ℝ) / 4) ^ j) := by
          calc
            ((Fintype.card K : ℝ) ^ P.natDegree)⁻¹ * |uSeq K (insert P Pset) (j - P.natDegree)|
                ≤ ((2 : ℝ) / 3 * ((3 : ℝ) / 4) ^ P.natDegree) *
                    (2 * ((3 : ℝ) ^ Pset.card * 3) * ((3 : ℝ) / 4) ^ (j - P.natDegree)) :=
                  mul_le_mul (hqinv.trans hratio) h2 (abs_nonneg _) (by positivity)
            _ = ((2 : ℝ) / 3) * (2 * ((3 : ℝ) ^ Pset.card * 3) *
                  (((3 : ℝ) / 4) ^ P.natDegree * ((3 : ℝ) / 4) ^ (j - P.natDegree))) := by ring
            _ = ((2 : ℝ) / 3) * (2 * ((3 : ℝ) ^ Pset.card * 3) * ((3 : ℝ) / 4) ^ j) := by rw [hpow_j]
        linarith
      · rw [abs_zero, add_zero]
        have hnn : (0 : ℝ) ≤ 2 * (3 : ℝ) ^ Pset.card * ((3 : ℝ) / 4) ^ j := by positivity
        linarith

/-- Exponential decay of partial sums of `uSeq`:
for any finite set `Pset` of monic irreducibles, there exists `D > 0` such that
`|∑_{j=0}^M uSeq K Pset j| ≤ D * (3 / 4) ^ M` for all `M : ℕ`. -/
theorem exists_abs_sum_uSeq_le {Pset : Finset K[X]} (hPset : ∀ Q ∈ Pset, Q.Monic ∧ Irreducible Q) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, |∑ j ∈ Finset.range (M + 1), uSeq K Pset j| ≤ D * ((3 : ℝ) / 4) ^ M := by
  induction Pset using Finset.induction_on with
  | empty =>
    refine ⟨1, one_pos, fun M => ?_⟩
    rcases M with _ | k
    · simp [uSeq_empty]
    · have h0 : ∑ j ∈ Finset.range (k + 2), uSeq K ∅ j = 0 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', uSeq_empty, uSeq_empty]
        have hrest : ∑ x ∈ Finset.range k, uSeq K ∅ (x + 1 + 1) = 0 :=
          Finset.sum_eq_zero fun x _ => by rw [uSeq_empty]; simp
        rw [hrest]; norm_num
      rw [h0, abs_zero]; positivity
  | @insert P Pset hPnot ih =>
    have hPset' : ∀ Q ∈ Pset, Q.Monic ∧ Irreducible Q := fun Q hQ =>
      hPset Q (Finset.mem_insert_of_mem hQ)
    obtain ⟨hPm, hPi⟩ := hPset P (Finset.mem_insert_self P Pset)
    have hdegP : 1 ≤ P.natDegree := natDegree_pos_of_monic_irreducible hPm hPi
    obtain ⟨D₀, hD₀pos, hD₀⟩ := ih hPset'
    set h := P.natDegree
    set C₁ : ℝ := 2 * (3 : ℝ) ^ (insert P Pset).card
    have hC₁pos : 0 < C₁ := by positivity
    -- Choose `D` large enough to handle both `M < h` and `M ≥ h`
    set D : ℝ := 2 * D₀ + 8 * C₁ * ((4 : ℝ) / 3) ^ h
    refine ⟨D, by positivity, fun M => ?_⟩
    have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
    have hqh_inv : ((Fintype.card K : ℝ) ^ h)⁻¹ ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ≤ (Fintype.card K : ℝ) ^ h :=
        le_trans hq2 (le_self_pow₀ (by linarith) (by omega : h ≠ 0))
      rw [one_div]; exact inv_anti₀ (by norm_num) h1
    have hfac_ge : (1 : ℝ) / 2 ≤ 1 - ((Fintype.card K : ℝ) ^ h)⁻¹ := by linarith
    by_cases hMlt : M < h
    · have heq : ∑ j ∈ Finset.range (M + 1), uSeq K (insert P Pset) j =
          ∑ j ∈ Finset.range (M + 1), uSeq K Pset j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjl : j < h := by have := Finset.mem_range.mp hj; omega
        rw [uSeq_insert hPset' hPnot hPm hPi j, ite_eq_right (by omega), add_zero]
      rw [heq]
      refine (hD₀ M).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have : 0 ≤ 8 * C₁ * ((4 : ℝ) / 3) ^ h := by positivity
      linarith
    · -- For `M ≥ h`, use `(1 - q^(-h)) * S'(M) = S(M) - q^(-h) * ∑_{j ∈ Ioc (M-h) M} uSeq' j`!
      have hMh : h ≤ M := by omega
      have hsum_rec :
          ∑ j ∈ Finset.range (M + 1), uSeq K (insert P Pset) j =
            (∑ j ∈ Finset.range (M + 1), uSeq K Pset j) +
            ((Fintype.card K : ℝ) ^ h)⁻¹ * ∑ k ∈ Finset.range (M - h + 1), uSeq K (insert P Pset) k := by
        have hrew : ∑ j ∈ Finset.range (M + 1), uSeq K (insert P Pset) j =
            (∑ j ∈ Finset.range (M + 1), uSeq K Pset j) +
            ∑ j ∈ Finset.range (M + 1),
              if h ≤ j then ((Fintype.card K : ℝ) ^ h)⁻¹ * uSeq K (insert P Pset) (j - h) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => uSeq_insert hPset' hPnot hPm hPi j
        rw [hrew]
        congr 1
        rw [← Finset.sum_filter, Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun k _ => k + h) ?_ ?_ ?_ ?_
        · intro k hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by omega⟩
          have := Finset.mem_range.mp hk; omega
        · intro _ _ _ _ hEq; omega
        · intro j hj
          obtain ⟨hjr, hjl⟩ := Finset.mem_filter.mp hj
          exact ⟨j - h, Finset.mem_range.mpr (by have := Finset.mem_range.mp hjr; omega), by omega⟩
        · intro k _; simp
      have hsplit_tail :
          ∑ j ∈ Finset.range (M + 1), uSeq K (insert P Pset) j =
            (∑ k ∈ Finset.range (M - h + 1), uSeq K (insert P Pset) k) +
            ∑ t ∈ Finset.range h, uSeq K (insert P Pset) (M - h + 1 + t) := by
        have h1 := Finset.sum_range_add (fun j => uSeq K (insert P Pset) j) (M - h + 1) h
        rwa [show M - h + 1 + h = M + 1 by omega] at h1
      have hkey :
          (1 - ((Fintype.card K : ℝ) ^ h)⁻¹) * ∑ j ∈ Finset.range (M + 1), uSeq K (insert P Pset) j =
            (∑ j ∈ Finset.range (M + 1), uSeq K Pset j) -
            ((Fintype.card K : ℝ) ^ h)⁻¹ * ∑ t ∈ Finset.range h, uSeq K (insert P Pset) (M - h + 1 + t) := by
        linear_combination hsum_rec - ((Fintype.card K : ℝ) ^ h)⁻¹ * hsplit_tail
      have htail_bd :
          |∑ t ∈ Finset.range h, uSeq K (insert P Pset) (M - h + 1 + t)| ≤
            4 * C₁ * ((4 : ℝ) / 3) ^ h * ((3 : ℝ) / 4) ^ M := by
        calc
          |∑ t ∈ Finset.range h, uSeq K (insert P Pset) (M - h + 1 + t)|
              ≤ ∑ t ∈ Finset.range h, |uSeq K (insert P Pset) (M - h + 1 + t)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ Finset.range h, C₁ * ((3 : ℝ) / 4) ^ (M - h + 1 + t) :=
                Finset.sum_le_sum fun t _ => abs_uSeq_le hPset _
          _ = C₁ * ((3 : ℝ) / 4) ^ (M - h + 1) * ∑ t ∈ Finset.range h, ((3 : ℝ) / 4) ^ t := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => by rw [pow_add]; ring
          _ ≤ C₁ * ((3 : ℝ) / 4) ^ (M - h + 1) * 4 :=
                mul_le_mul_of_nonneg_left (sum_three_fourths_pow_le h) (by positivity)
          _ ≤ C₁ * ((3 : ℝ) / 4) ^ (M - h) * 4 := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC₁pos.le) (by norm_num)
                rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (M - h)]
          _ = 4 * C₁ * ((4 : ℝ) / 3) ^ h * ((3 : ℝ) / 4) ^ M := by
                have hpow : ((3 : ℝ) / 4) ^ (M - h) = ((4 : ℝ) / 3) ^ h * ((3 : ℝ) / 4) ^ M := by
                  have h1 : ((3 : ℝ) / 4) ^ h * ((3 : ℝ) / 4) ^ (M - h) = ((3 : ℝ) / 4) ^ M := by
                    rw [← pow_add, Nat.add_sub_of_le hMh]
                  have h2 : ((4 : ℝ) / 3) ^ h * ((3 : ℝ) / 4) ^ h = 1 := by
                    rw [← mul_pow]; norm_num
                  calc
                    ((3 : ℝ) / 4) ^ (M - h) = 1 * ((3 : ℝ) / 4) ^ (M - h) := (one_mul _).symm
                    _ = ((4 : ℝ) / 3) ^ h * ((3 : ℝ) / 4) ^ h * ((3 : ℝ) / 4) ^ (M - h) := by rw [h2]
                    _ = ((4 : ℝ) / 3) ^ h * (((3 : ℝ) / 4) ^ h * ((3 : ℝ) / 4) ^ (M - h)) := by ring
                    _ = ((4 : ℝ) / 3) ^ h * ((3 : ℝ) / 4) ^ M := by rw [h1]
                rw [hpow]; ring
      have hrhs_bd :
          |(1 - ((Fintype.card K : ℝ) ^ h)⁻¹) * ∑ j ∈ Finset.range (M + 1), uSeq K (insert P Pset) j| ≤
            (D₀ + 4 * C₁ * ((4 : ℝ) / 3) ^ h) * ((3 : ℝ) / 4) ^ M := by
        rw [hkey]
        refine (abs_sub _ _).trans ?_
        have h1 := hD₀ M
        have h2 : |((Fintype.card K : ℝ) ^ h)⁻¹ * ∑ t ∈ Finset.range h, uSeq K (insert P Pset) (M - h + 1 + t)| ≤
            4 * C₁ * ((4 : ℝ) / 3) ^ h * ((3 : ℝ) / 4) ^ M := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((Fintype.card K : ℝ) ^ h)⁻¹)]
          refine (mul_le_mul_of_nonneg_right (hqh_inv.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)) (abs_nonneg _)).trans ?_
          rw [one_mul]; exact htail_bd
        linarith
      rw [abs_mul, abs_of_pos (by linarith : 0 < 1 - ((Fintype.card K : ℝ) ^ h)⁻¹)] at hrhs_bd
      have hhalf : (1 / 2 : ℝ) * |∑ j ∈ Finset.range (M + 1), uSeq K (insert P Pset) j| ≤
          (D₀ + 4 * C₁ * ((4 : ℝ) / 3) ^ h) * ((3 : ℝ) / 4) ^ M :=
        le_trans (mul_le_mul_of_nonneg_right hfac_ge (abs_nonneg _)) hrhs_bd
      dsimp only [D]
      linarith

/-- First-moment convergence of `uSeq` to `- ∏_{P ∈ Pset} (1 - |P|⁻¹)⁻¹`:
for any finite set `Pset` of monic irreducibles, there exists `E > 0` such that
`|∑_{j=0}^M (j : ℝ) * uSeq K Pset j + ∏_{P ∈ Pset} (eulerLocalFactor K P)⁻¹| ≤ E * ((M : ℝ) + 1) * (3 / 4) ^ M`. -/
theorem exists_abs_sum_mul_uSeq_add_prod_le {Pset : Finset K[X]}
    (hPset : ∀ Q ∈ Pset, Q.Monic ∧ Irreducible Q) :
    ∃ E : ℝ, 0 < E ∧ ∀ M : ℕ,
      |(∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K Pset j) +
          ∏ P ∈ Pset, (eulerLocalFactor K P)⁻¹| ≤
        E * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M := by
  induction Pset using Finset.induction_on with
  | empty =>
    refine ⟨2, by norm_num, fun M => ?_⟩
    rcases M with _ | k
    · simp [uSeq_empty]
    · have hval : ∑ j ∈ Finset.range (k + 2), (j : ℝ) * uSeq K ∅ j = -1 := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', uSeq_empty, uSeq_empty]
        have hrest : ∑ x ∈ Finset.range k, ((x + 1 + 1 : ℕ) : ℝ) * uSeq K ∅ (x + 1 + 1) = 0 :=
          Finset.sum_eq_zero fun x _ => by rw [uSeq_empty]; simp
        rw [hrest]; norm_num
      rw [hval, Finset.prod_empty]
      simp only [neg_add_cancel, abs_zero]
      positivity
  | @insert P Pset hPnot ih =>
    have hPset' : ∀ Q ∈ Pset, Q.Monic ∧ Irreducible Q := fun Q hQ =>
      hPset Q (Finset.mem_insert_of_mem hQ)
    obtain ⟨hPm, hPi⟩ := hPset P (Finset.mem_insert_self P Pset)
    have hdegP : 1 ≤ P.natDegree := natDegree_pos_of_monic_irreducible hPm hPi
    obtain ⟨E₀, hE₀pos, hE₀⟩ := ih hPset'
    obtain ⟨D₁, hD₁pos, hD₁⟩ := exists_abs_sum_uSeq_le hPset
    set h := P.natDegree
    set C₁ : ℝ := 2 * (3 : ℝ) ^ (insert P Pset).card
    have hC₁pos : 0 < C₁ := by positivity
    set H_Pset : ℝ := ∏ Q ∈ Pset, (eulerLocalFactor K Q)⁻¹
    set H_ins : ℝ := ∏ Q ∈ insert P Pset, (eulerLocalFactor K Q)⁻¹
    have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
    have hqh_inv : ((Fintype.card K : ℝ) ^ h)⁻¹ ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ≤ (Fintype.card K : ℝ) ^ h :=
        le_trans hq2 (le_self_pow₀ (by linarith) (by omega : h ≠ 0))
      rw [one_div]; exact inv_anti₀ (by norm_num) h1
    have heuler_P : eulerLocalFactor K P = 1 - ((Fintype.card K : ℝ) ^ h)⁻¹ := rfl
    have heuler_ge : (1 : ℝ) / 2 ≤ eulerLocalFactor K P := by rw [heuler_P]; linarith
    have heuler_pos : 0 < eulerLocalFactor K P := by linarith
    have hH_rel : eulerLocalFactor K P * H_ins = H_Pset := by
      dsimp only [H_ins, H_Pset]
      rw [Finset.prod_insert hPnot, ← mul_assoc, mul_inv_cancel₀ heuler_pos.ne', one_mul]
    have hH_ins_nn : 0 ≤ H_ins :=
      Finset.prod_nonneg fun Q hQ => inv_nonneg.mpr
        (eulerLocalFactor_pos (natDegree_pos_of_monic_irreducible (hPset Q hQ).1 (hPset Q hQ).2)).le
    set E : ℝ := 2 * (E₀ + H_ins + 4 * C₁ * ((4 : ℝ) / 3) ^ h + (h : ℝ) * D₁ * ((4 : ℝ) / 3) ^ h)
    have hE_pos : 0 < E := by
      have h1 : 0 ≤ 4 * C₁ * ((4 : ℝ) / 3) ^ h := by positivity
      have h2 : 0 ≤ (h : ℝ) * D₁ * ((4 : ℝ) / 3) ^ h := by positivity
      dsimp only [E]; linarith
    refine ⟨E, hE_pos, fun M => ?_⟩
    by_cases hMlt : M < h
    · have heq : ∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K (insert P Pset) j =
          ∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K Pset j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjl : j < h := by have := Finset.mem_range.mp hj; omega
        rw [uSeq_insert hPset' hPnot hPm hPi j, ite_eq_right (by omega), add_zero]
      rw [heq]
      have hpow_ge : 1 ≤ ((4 : ℝ) / 3) ^ h * ((3 : ℝ) / 4) ^ M := by
        have hleM : M ≤ h := by omega
        have h1 : ((3 : ℝ) / 4) ^ h ≤ ((3 : ℝ) / 4) ^ M :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hleM
        have h2 : ((4 : ℝ) / 3) ^ h * ((3 : ℝ) / 4) ^ h = 1 := by rw [← mul_pow]; norm_num
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) h]
      -- Better: include `((4/3)^h)` on `H_ins`? Wait: we already have `|T(M) + H_ins| ≤ |T(M) + H_Pset| + |H_ins - H_Pset|`,
      -- and for `M < h`, `1 ≤ ((4/3)^h) * (3/4)^M`! So use `H_ins * ((4/3)^h)`!
      -- Wait: `H_ins ≤ H_ins * ((4/3)^h) * ((3/4)^M) ≤ H_ins * ((4/3)^h) * (M + 1) * ((3/4)^M)`.
      -- Let's check: does our `E` have `H_ins * ((4/3)^h)`? Not yet — let's use the recurrence for `M < h` OR put `((4/3)^h)` on `H_ins`!
      -- Actually look: `|eulerLocalFactor K P * (T'(M) + H_ins)| = |(1 - q^-h) T(M) + H_Pset| = |(T(M) + H_Pset) - q^-h T(M)|`!!
      -- THAT WORKS WITHOUT ANY EXTRA `H_ins` TERM AT ALL!!
      have hT_bd : |∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K (insert P Pset) j| ≤
          4 * C₁ * ((4 : ℝ) / 3) ^ h * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M := by
        calc
          |∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K (insert P Pset) j|
              ≤ ∑ j ∈ Finset.range (M + 1), |(j : ℝ) * uSeq K (insert P Pset) j| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range (M + 1), ((M : ℝ) + 1) * (C₁ * ((3 : ℝ) / 4) ^ j) := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]
                have hjle : (j : ℝ) ≤ (M : ℝ) + 1 := by
                  have := Finset.mem_range.mp hj; exact_mod_cast (show j ≤ M + 1 by omega)
                exact mul_le_mul hjle (abs_uSeq_le hPset j) (abs_nonneg _) (by positivity)
          _ = C₁ * ((M : ℝ) + 1) * ∑ j ∈ Finset.range (M + 1), ((3 : ℝ) / 4) ^ j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ ≤ C₁ * ((M : ℝ) + 1) * 4 :=
                mul_le_mul_of_nonneg_left (sum_three_fourths_pow_le _) (by positivity)
          _ ≤ 4 * C₁ * ((4 : ℝ) / 3) ^ h * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M := by
                have hnn : 0 ≤ 4 * C₁ * ((M : ℝ) + 1) := by positivity
                nlinarith
      have hkey_lt :
          eulerLocalFactor K P * ((∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K Pset j) + H_ins) =
            ((∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K Pset j) + H_Pset) -
            ((Fintype.card K : ℝ) ^ h)⁻¹ * (∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K Pset j) := by
        rw [mul_add, hH_rel, heuler_P]; ring
      have h1 := hE₀ M
      rw [heq] at hT_bd
      have hmul_bd :
          |eulerLocalFactor K P * ((∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K Pset j) + H_ins)| ≤
            (E₀ + 4 * C₁ * ((4 : ℝ) / 3) ^ h) * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M := by
        rw [hkey_lt]
        refine (abs_sub _ _).trans ?_
        have h2 : |((Fintype.card K : ℝ) ^ h)⁻¹ * ∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K Pset j| ≤
            4 * C₁ * ((4 : ℝ) / 3) ^ h * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((Fintype.card K : ℝ) ^ h)⁻¹)]
          exact (mul_le_mul_of_nonneg_right (hqh_inv.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)) (abs_nonneg _)).trans
            (by rw [one_mul]; exact hT_bd)
        linarith
      rw [abs_mul, abs_of_pos heuler_pos] at hmul_bd
      have hhalf : (1 / 2 : ℝ) * |(∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K Pset j) + H_ins| ≤
          (E₀ + 4 * C₁ * ((4 : ℝ) / 3) ^ h) * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M :=
        le_trans (mul_le_mul_of_nonneg_right heuler_ge (abs_nonneg _)) hmul_bd
      have hnn_extra : 0 ≤ (H_ins + (h : ℝ) * D₁ * ((4 : ℝ) / 3) ^ h) * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M :=
        mul_nonneg (mul_nonneg (add_nonneg hH_ins_nn (by positivity)) (by positivity)) (by positivity)
      have hE_eq : E * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M =
          2 * ((E₀ + 4 * C₁ * ((4 : ℝ) / 3) ^ h) * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M) +
          2 * ((H_ins + (h : ℝ) * D₁ * ((4 : ℝ) / 3) ^ h) * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M) := by
        dsimp only [E]; ring
      linarith [hhalf, hnn_extra, hE_eq]
    · -- For `M ≥ h`, use `(1 - q^-h) (T'(M) + H_ins) = (T(M) + H_Pset) - q^-h (T'(M) - T'(M - h)) + h q^-h S'(M - h)`!
      have hMh : h ≤ M := by omega
      have hsum_rec :
          ∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K (insert P Pset) j =
            (∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K Pset j) +
            ((Fintype.card K : ℝ) ^ h)⁻¹ *
              (∑ k ∈ Finset.range (M - h + 1), (k : ℝ) * uSeq K (insert P Pset) k) +
            (h : ℝ) * ((Fintype.card K : ℝ) ^ h)⁻¹ *
              (∑ k ∈ Finset.range (M - h + 1), uSeq K (insert P Pset) k) := by
        have hrew : ∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K (insert P Pset) j =
            (∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K Pset j) +
            ∑ j ∈ Finset.range (M + 1),
              if h ≤ j then (j : ℝ) * (((Fintype.card K : ℝ) ^ h)⁻¹ * uSeq K (insert P Pset) (j - h)) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [uSeq_insert hPset' hPnot hPm hPi j, mul_add]
          split_ifs <;> simp [h]
        rw [hrew, add_assoc]
        congr 1
        rw [← Finset.sum_filter]
        have hbij :
            ∑ j ∈ (Finset.range (M + 1)).filter (fun j => h ≤ j),
              (j : ℝ) * (((Fintype.card K : ℝ) ^ h)⁻¹ * uSeq K (insert P Pset) (j - h)) =
            ∑ k ∈ Finset.range (M - h + 1),
              (((Fintype.card K : ℝ) ^ h)⁻¹ * ((k : ℝ) * uSeq K (insert P Pset) k) +
                (h : ℝ) * ((Fintype.card K : ℝ) ^ h)⁻¹ * uSeq K (insert P Pset) k) := by
          symm
          refine Finset.sum_bij (fun k _ => k + h) ?_ ?_ ?_ ?_
          · intro k hk
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, by omega⟩
            have := Finset.mem_range.mp hk; omega
          · intro _ _ _ _ hEq; omega
          · intro j hj
            obtain ⟨hjr, hjl⟩ := Finset.mem_filter.mp hj
            exact ⟨j - h, Finset.mem_range.mpr (by have := Finset.mem_range.mp hjr; omega), by omega⟩
          · intro k _
            simp only [Nat.add_sub_cancel, Nat.cast_add]
            ring
        rw [hbij, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hsplit_tail :
          ∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K (insert P Pset) j =
            (∑ k ∈ Finset.range (M - h + 1), (k : ℝ) * uSeq K (insert P Pset) k) +
            ∑ t ∈ Finset.range h, ((M - h + 1 + t : ℕ) : ℝ) * uSeq K (insert P Pset) (M - h + 1 + t) := by
        have h1 := Finset.sum_range_add (fun j => (j : ℝ) * uSeq K (insert P Pset) j) (M - h + 1) h
        rwa [show M - h + 1 + h = M + 1 by omega] at h1
      have hkey :
          eulerLocalFactor K P * ((∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K (insert P Pset) j) + H_ins) =
            ((∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K Pset j) + H_Pset) -
            ((Fintype.card K : ℝ) ^ h)⁻¹ *
              (∑ t ∈ Finset.range h, ((M - h + 1 + t : ℕ) : ℝ) * uSeq K (insert P Pset) (M - h + 1 + t)) +
            (h : ℝ) * ((Fintype.card K : ℝ) ^ h)⁻¹ *
              (∑ k ∈ Finset.range (M - h + 1), uSeq K (insert P Pset) k) := by
        rw [mul_add, hH_rel, heuler_P]
        linear_combination hsum_rec - ((Fintype.card K : ℝ) ^ h)⁻¹ * hsplit_tail
      have hpow_Mh : ((3 : ℝ) / 4) ^ (M - h) = ((4 : ℝ) / 3) ^ h * ((3 : ℝ) / 4) ^ M := by
        have h1 : ((3 : ℝ) / 4) ^ h * ((3 : ℝ) / 4) ^ (M - h) = ((3 : ℝ) / 4) ^ M := by
          rw [← pow_add, Nat.add_sub_of_le hMh]
        have h2 : ((4 : ℝ) / 3) ^ h * ((3 : ℝ) / 4) ^ h = 1 := by rw [← mul_pow]; norm_num
        calc
          ((3 : ℝ) / 4) ^ (M - h) = 1 * ((3 : ℝ) / 4) ^ (M - h) := (one_mul _).symm
          _ = ((4 : ℝ) / 3) ^ h * ((3 : ℝ) / 4) ^ h * ((3 : ℝ) / 4) ^ (M - h) := by rw [h2]
          _ = ((4 : ℝ) / 3) ^ h * (((3 : ℝ) / 4) ^ h * ((3 : ℝ) / 4) ^ (M - h)) := by ring
          _ = ((4 : ℝ) / 3) ^ h * ((3 : ℝ) / 4) ^ M := by rw [h1]
      have htail_bd :
          |∑ t ∈ Finset.range h, ((M - h + 1 + t : ℕ) : ℝ) * uSeq K (insert P Pset) (M - h + 1 + t)| ≤
            4 * C₁ * ((4 : ℝ) / 3) ^ h * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M := by
        calc
          |∑ t ∈ Finset.range h, ((M - h + 1 + t : ℕ) : ℝ) * uSeq K (insert P Pset) (M - h + 1 + t)|
              ≤ ∑ t ∈ Finset.range h,
                  |((M - h + 1 + t : ℕ) : ℝ) * uSeq K (insert P Pset) (M - h + 1 + t)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ Finset.range h, ((M : ℝ) + 1) * (C₁ * ((3 : ℝ) / 4) ^ (M - h + 1 + t)) := by
                refine Finset.sum_le_sum fun t ht => ?_
                rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
                have htle : ((M - h + 1 + t : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by
                  have := Finset.mem_range.mp ht
                  exact_mod_cast (show M - h + 1 + t ≤ M + 1 by omega)
                exact mul_le_mul htle (abs_uSeq_le hPset _) (abs_nonneg _) (by positivity)
          _ = C₁ * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ (M - h + 1) *
                ∑ t ∈ Finset.range h, ((3 : ℝ) / 4) ^ t := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => by rw [pow_add]; ring
          _ ≤ C₁ * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ (M - h + 1) * 4 :=
                mul_le_mul_of_nonneg_left (sum_three_fourths_pow_le h) (by positivity)
          _ ≤ C₁ * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ (M - h) * 4 := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
                rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (M - h)]
          _ = 4 * C₁ * ((4 : ℝ) / 3) ^ h * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M := by
                rw [hpow_Mh]; ring
      have hS_bd :
          |(h : ℝ) * ((Fintype.card K : ℝ) ^ h)⁻¹ *
              (∑ k ∈ Finset.range (M - h + 1), uSeq K (insert P Pset) k)| ≤
            (h : ℝ) * D₁ * ((4 : ℝ) / 3) ^ h * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg h),
          abs_of_pos (by positivity : (0 : ℝ) < ((Fintype.card K : ℝ) ^ h)⁻¹)]
        have h1 := hD₁ (M - h)
        rw [hpow_Mh] at h1
        have hM1 : (1 : ℝ) ≤ (M : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) M]
        have h2 : (h : ℝ) * ((Fintype.card K : ℝ) ^ h)⁻¹ *
            |∑ k ∈ Finset.range (M - h + 1), uSeq K (insert P Pset) k| ≤
            (h : ℝ) * 1 * (D₁ * (((4 : ℝ) / 3) ^ h * ((3 : ℝ) / 4) ^ M)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (hqh_inv.trans (by norm_num)) (Nat.cast_nonneg h))
            h1 (abs_nonneg _) (by positivity)
        have hnn : 0 ≤ (h : ℝ) * D₁ * ((4 : ℝ) / 3) ^ h * ((3 : ℝ) / 4) ^ M := by positivity
        nlinarith
      have hmul_bd :
          |eulerLocalFactor K P * ((∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K (insert P Pset) j) + H_ins)| ≤
            (E₀ + 4 * C₁ * ((4 : ℝ) / 3) ^ h + (h : ℝ) * D₁ * ((4 : ℝ) / 3) ^ h) *
              ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M := by
        rw [hkey]
        have htri1 := abs_add_le
          (((∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K Pset j) + H_Pset) -
            ((Fintype.card K : ℝ) ^ h)⁻¹ *
              (∑ t ∈ Finset.range h, ((M - h + 1 + t : ℕ) : ℝ) * uSeq K (insert P Pset) (M - h + 1 + t)))
          ((h : ℝ) * ((Fintype.card K : ℝ) ^ h)⁻¹ *
            (∑ k ∈ Finset.range (M - h + 1), uSeq K (insert P Pset) k))
        have htri2 := abs_sub
          ((∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K Pset j) + H_Pset)
          (((Fintype.card K : ℝ) ^ h)⁻¹ *
            (∑ t ∈ Finset.range h, ((M - h + 1 + t : ℕ) : ℝ) * uSeq K (insert P Pset) (M - h + 1 + t)))
        have h1 := hE₀ M
        have h2 : |((Fintype.card K : ℝ) ^ h)⁻¹ *
            (∑ t ∈ Finset.range h, ((M - h + 1 + t : ℕ) : ℝ) * uSeq K (insert P Pset) (M - h + 1 + t))| ≤
            4 * C₁ * ((4 : ℝ) / 3) ^ h * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((Fintype.card K : ℝ) ^ h)⁻¹)]
          exact (mul_le_mul_of_nonneg_right (hqh_inv.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)) (abs_nonneg _)).trans
            (by rw [one_mul]; exact htail_bd)
        linarith
      rw [abs_mul, abs_of_pos heuler_pos] at hmul_bd
      have hhalf : (1 / 2 : ℝ) * |(∑ j ∈ Finset.range (M + 1), (j : ℝ) * uSeq K (insert P Pset) j) + H_ins| ≤
          (E₀ + 4 * C₁ * ((4 : ℝ) / 3) ^ h + (h : ℝ) * D₁ * ((4 : ℝ) / 3) ^ h) *
            ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M :=
        le_trans (mul_le_mul_of_nonneg_right heuler_ge (abs_nonneg _)) hmul_bd
      have hnn_H : 0 ≤ H_ins * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M :=
        mul_nonneg (mul_nonneg hH_ins_nn (by positivity)) (by positivity)
      have hE_eq : E * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M =
          2 * ((E₀ + 4 * C₁ * ((4 : ℝ) / 3) ^ h + (h : ℝ) * D₁ * ((4 : ℝ) / 3) ^ h) *
            ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M) +
          2 * (H_ins * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M) := by
        dsimp only [E]; ring
      linarith [hhalf, hnn_H, hE_eq]

/-- Specialization of `uSeq` bounds to `uCoeff K S` for any nonzero `S`. -/
theorem uCoeff_bounds {S : K[X]} (hS : S ≠ 0) :
    (∀ j : ℕ, |uCoeff K S j| ≤ 2 * (3 : ℝ) ^ (CP20.Divisor.primes S).card * ((3 : ℝ) / 4) ^ j) ∧
    (∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, |∑ j ∈ Finset.range (M + 1), uCoeff K S j| ≤ D * ((3 : ℝ) / 4) ^ M) ∧
    (∃ E : ℝ, 0 < E ∧ ∀ M : ℕ,
      |(∑ j ∈ Finset.range (M + 1), (j : ℝ) * uCoeff K S j) + localSieveFactor K S| ≤
        E * ((M : ℝ) + 1) * ((3 : ℝ) / 4) ^ M) := by
  have hPset : ∀ P ∈ CP20.Divisor.primes S, P.Monic ∧ Irreducible P := fun P hP =>
    let h := (CP20.Divisor.mem_primes hS).mp hP; ⟨h.2.1, h.1⟩
  simp_rw [uCoeff_eq_uSeq hS]
  exact ⟨fun j => abs_uSeq_le hPset j,
    exists_abs_sum_uSeq_le hPset,
    exists_abs_sum_mul_uSeq_add_prod_le hPset⟩

/-- Elementary inclusion-exclusion identity on `Finset`:
`∏ x ∈ s, (1 - f x) = ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * ∏ x ∈ t, f x`. -/
lemma prod_one_sub_eq_sum_powerset {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    ∏ x ∈ s, (1 - f x) = ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card * ∏ x ∈ t, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp ht2
      exact ha (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self a r))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro r₁ hr₁ r₂ hr₂ hEq
      have h1 : a ∉ r₁ := fun h => ha (Finset.mem_powerset.mp hr₁ h)
      have h2 : a ∉ r₂ := fun h => ha (Finset.mem_powerset.mp hr₂ h)
      have he1 : (insert a r₁).erase a = r₁ := Finset.erase_insert h1
      have he2 : (insert a r₂).erase a = r₂ := Finset.erase_insert h2
      rw [← he1, ← he2, hEq]
    rw [Finset.sum_union hdisj, Finset.sum_image hinj, sub_mul, one_mul, Finset.mul_sum,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have har : a ∉ r := fun h => ha (Finset.mem_powerset.mp hr h)
    rw [Finset.card_insert_of_notMem har, Finset.prod_insert har, pow_succ]
    ring

/-- Exact Bateman–Horn local-factor cancellation:
`admissibleDensity K A₀ S * localSieveFactor K S = bhSingularFactor K A₀`. -/
theorem admissibleDensity_mul_localSieveFactor_eq_bh {A₀ B₀ S : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0) (hSmon : S.Monic)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S) :
    admissibleDensity K A₀ S * localSieveFactor K S = bhSingularFactor K A₀ := by
  have hprime : ∀ P ∈ CP20.Divisor.primes S, Irreducible P ∧ P.Monic := fun P hP =>
    let h := (CP20.Divisor.mem_primes hSmon.ne_zero).mp hP; ⟨h.1, h.2.1⟩
  have hsub : (normalizedFactors A₀).toFinset ⊆ CP20.Divisor.primes S :=
    primes_A₀_subset_primes_S hA₀ hW₀ hSmon hS_bad
  have h := bateman_horn_singular_series_eq (K := K) hA₀ (CP20.Divisor.primes S) hprime hsub
  change admissibleDensity K A₀ S * localSieveFactor K S =
    ∏ P ∈ CP20.Divisor.primes A₀, (eulerLocalFactor K P)⁻¹ at h
  rw [h]
  unfold bhSingularFactor
  refine Finset.prod_congr rfl fun P _ => ?_
  unfold eulerLocalFactor polyNorm
  rw [zpow_neg, zpow_natCast]

/-- Positivity of `localSieveFactor K S` for nonzero `S`. -/
lemma localSieveFactor_pos {S : K[X]} (hS : S ≠ 0) :
    0 < localSieveFactor K S := by
  unfold localSieveFactor
  refine Finset.prod_pos fun P hP => inv_pos.mpr ?_
  have h := (CP20.Divisor.mem_primes hS).mp hP
  exact eulerLocalFactor_pos (natDegree_pos_of_monic_irreducible h.2.1 h.1)

/-- Positivity of `bhSingularFactor K A₀` for nonzero `A₀`. -/
lemma bhSingularFactor_pos {A₀ : K[X]} (hA₀ : A₀ ≠ 0) :
    0 < bhSingularFactor K A₀ := by
  unfold bhSingularFactor
  refine Finset.prod_pos fun P hP => inv_pos.mpr ?_
  have h := (CP20.Divisor.mem_primes hA₀).mp hP
  have hpos := eulerLocalFactor_pos (K := K) (natDegree_pos_of_monic_irreducible h.2.1 h.1)
  unfold eulerLocalFactor polyNorm at hpos
  rwa [zpow_neg, zpow_natCast]

omit [Fintype K] in
/-- Reusable helper: if `D` consists of monic irreducibles and every `P ∈ D` divides `Y`,
then `CP20.Divisor.block D ∣ Y`. -/
lemma block_dvd_of_forall_mem_dvd {D : Finset K[X]} {Y : K[X]}
    (hD : ∀ P ∈ D, P.Monic ∧ Irreducible P) (hall : ∀ P ∈ D, P ∣ Y) :
    CP20.Divisor.block D ∣ Y := by
  induction D using Finset.induction_on with
  | empty => simp [CP20.Divisor.block]
  | @insert P D' hPnot ih =>
    unfold CP20.Divisor.block
    rw [Finset.prod_insert hPnot]
    obtain ⟨hPm, hPi⟩ := hD P (Finset.mem_insert_self P D')
    have hcopPD' : IsCoprime P (CP20.Divisor.block D') := by
      unfold CP20.Divisor.block
      refine IsCoprime.prod_right fun Q hQD' => ?_
      obtain ⟨hQm, hQi⟩ := hD Q (Finset.mem_insert_of_mem hQD')
      refine hPi.coprime_iff_not_dvd.mpr fun hPQ => ?_
      exact hPnot (gen_eq_of_monic_irred_dvd hPm hPi hQm hQi hPQ ▸ hQD')
    exact hcopPD'.mul_dvd (hall P (Finset.mem_insert_self P D'))
      (ih (fun Q hQ => hD Q (Finset.mem_insert_of_mem hQ))
        (fun Q hQ => hall Q (Finset.mem_insert_of_mem hQ)))

/-- Exact admissible residue count modulo `S`:
`#{r ∈ lowDegPoly K S.natDegree : IsCoprime (A₀ * r ^ 2 + B₀) S} / |K| ^ S.natDegree =
  admissibleDensity K A₀ S`. -/
theorem card_admissible_residues_eq [CharP K 2] {A₀ B₀ S : K[X]}
    (hcopAB : IsCoprime A₀ B₀) (hSmon : S.Monic) :
    (((lowDegPoly K S.natDegree).filter (fun r => IsCoprime (A₀ * r ^ 2 + B₀) S)).card : ℝ) /
        (Fintype.card K : ℝ) ^ S.natDegree =
      admissibleDensity K A₀ S := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  set S_bad := (CP20.Divisor.primes S).filter (fun P => ¬ P ∣ A₀)
  have hadm_iff : ∀ r : K[X],
      IsCoprime (A₀ * r ^ 2 + B₀) S ↔ ∀ P ∈ S_bad, ¬ P ∣ (A₀ * r ^ 2 + B₀) := by
    intro r
    rw [isCoprime_iff_forall_primes_not_dvd hSmon.ne_zero]
    constructor
    · intro h P hP; exact h P (Finset.mem_filter.mp hP).1
    · intro h P hPS hPdvd
      by_cases hPA : P ∣ A₀
      · have hPB : P ∣ B₀ := by
          have hsub := dvd_sub hPdvd (dvd_mul_of_dvd_left hPA (r ^ 2))
          rwa [add_sub_cancel_left] at hsub
        obtain ⟨a, b, hab⟩ := hcopAB
        have hP1 : P ∣ 1 := by
          rw [← hab]
          exact dvd_add (dvd_mul_of_dvd_right hPA a) (dvd_mul_of_dvd_right hPB b)
        exact ((CP20.Divisor.mem_primes hSmon.ne_zero).mp hPS).1.not_isUnit (isUnit_of_dvd_one hP1)
      · exact h P (Finset.mem_filter.mpr ⟨hPS, hPA⟩) hPdvd
  have hind : ∀ r : K[X],
      (if IsCoprime (A₀ * r ^ 2 + B₀) S then (1 : ℝ) else 0) =
      ∑ D ∈ S_bad.powerset, (-1 : ℝ) ^ D.card *
        (if CP20.Divisor.block D ∣ (A₀ * r ^ 2 + B₀) then (1 : ℝ) else 0) := by
    intro r
    have hprod : (if IsCoprime (A₀ * r ^ 2 + B₀) S then (1 : ℝ) else 0) =
        ∏ P ∈ S_bad, (1 - if P ∣ (A₀ * r ^ 2 + B₀) then (1 : ℝ) else 0) := by
      rw [hadm_iff]
      by_cases hall : ∀ P ∈ S_bad, ¬ P ∣ (A₀ * r ^ 2 + B₀)
      · rw [ite_eq_left hall]
        symm
        refine Finset.prod_eq_one fun P hP => ?_
        simp [hall P hP]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨P, hP, hPdvd⟩ := hall
        symm
        refine Finset.prod_eq_zero hP ?_
        simp [hPdvd]
    rw [hprod, prod_one_sub_eq_sum_powerset]
    refine Finset.sum_congr rfl fun D hD => ?_
    congr 1
    have hDsub : D ⊆ CP20.Divisor.primes S := (Finset.mem_powerset.mp hD).trans (Finset.filter_subset _ _)
    have hD_dvd_iff : CP20.Divisor.block D ∣ (A₀ * r ^ 2 + B₀) ↔ ∀ P ∈ D, P ∣ (A₀ * r ^ 2 + B₀) := by
      constructor
      · intro hblk P hPD
        exact (Finset.dvd_prod_of_mem id hPD).trans hblk
      · intro hall
        exact block_dvd_of_forall_mem_dvd
          (fun P hP => let h := (CP20.Divisor.mem_primes hSmon.ne_zero).mp (hDsub hP); ⟨h.2.1, h.1⟩)
          hall
    by_cases hblk : CP20.Divisor.block D ∣ (A₀ * r ^ 2 + B₀)
    · rw [ite_eq_left hblk]
      exact Finset.prod_eq_one fun P hP => by simp [hD_dvd_iff.mp hblk P hP]
    · rw [ite_eq_right hblk]
      have hnot : ¬ ∀ P ∈ D, P ∣ (A₀ * r ^ 2 + B₀) := fun h => hblk (hD_dvd_iff.mpr h)
      push Not at hnot
      obtain ⟨P, hP, hPnd⟩ := hnot
      exact Finset.prod_eq_zero hP (by simp [hPnd])
  have hsum :
      (((lowDegPoly K S.natDegree).filter (fun r => IsCoprime (A₀ * r ^ 2 + B₀) S)).card : ℝ) =
      ∑ D ∈ S_bad.powerset, (-1 : ℝ) ^ D.card *
        (((lowDegPoly K S.natDegree).filter (fun r => CP20.Divisor.block D ∣ (A₀ * r ^ 2 + B₀))).card : ℝ) := by
    have h1 : (((lowDegPoly K S.natDegree).filter (fun r => IsCoprime (A₀ * r ^ 2 + B₀) S)).card : ℝ) =
        ∑ r ∈ lowDegPoly K S.natDegree, if IsCoprime (A₀ * r ^ 2 + B₀) S then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [h1, Finset.sum_congr rfl (fun r _ => hind r), Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_D : ∀ D ∈ S_bad.powerset,
      (((lowDegPoly K S.natDegree).filter (fun r => CP20.Divisor.block D ∣ (A₀ * r ^ 2 + B₀))).card : ℝ) /
          (Fintype.card K : ℝ) ^ S.natDegree =
        ∏ P ∈ D, (polyNorm K P)⁻¹ := by
    intro D hD
    have hDsub_bad : D ⊆ S_bad := Finset.mem_powerset.mp hD
    have hDsub : D ⊆ CP20.Divisor.primes S := hDsub_bad.trans (Finset.filter_subset _ _)
    have hbp := CP20.Divisor.block_props hSmon hDsub
    set M := CP20.Divisor.block D
    have hMmon : M.Monic := hbp.1
    have hMsq : Squarefree M := by
      have hb : M = D.val.prod := by rw [show M = CP20.Divisor.block D from rfl, CP20.Divisor.block, Finset.prod_val]; rfl
      have hnf : normalizedFactors M = D.val := by
        rw [hb, normalizedFactors_prod_eq D.val (fun P hP => ((CP20.Divisor.mem_primes hSmon.ne_zero).mp (hDsub hP)).1)]
        exact (Multiset.map_congr rfl (g := id)
          (fun P hP => ((CP20.Divisor.mem_primes hSmon.ne_zero).mp (hDsub hP)).2.1.normalize_eq_self)).trans
          (Multiset.map_id _)
      exact (squarefree_iff_nodup_normalizedFactors hMmon.ne_zero).mpr (hnf.symm ▸ D.nodup)
    have hMcopA : IsCoprime M A₀ := by
      unfold M CP20.Divisor.block
      refine IsCoprime.prod_left fun P hP => ?_
      have hPbad := Finset.mem_filter.mp (hDsub_bad hP)
      have hPi := ((CP20.Divisor.mem_primes hSmon.ne_zero).mp hPbad.1).1
      exact hPi.coprime_iff_not_dvd.mpr hPbad.2
    have hMdeg_le : M.natDegree ≤ S.natDegree := natDegree_le_of_dvd hbp.2.1 hSmon.ne_zero
    have hcls_eq : polyClass K (1 : K[X]) 0 S.natDegree = lowDegPoly K S.natDegree := by
      ext r; simp [polyClass]
    have hcnt := card_polyClass_dvd_generalQuad (K := K) (A₀ := A₀) (B₀ := B₀)
      (S := 1) (f₀ := 0) (M := M) one_ne_zero hMmon hMsq hMcopA (isCoprime_one_right) hMdeg_le
    rw [hcls_eq] at hcnt
    rw [hcnt, Nat.cast_pow]
    have hpow : (Fintype.card K : ℝ) ^ S.natDegree =
        (Fintype.card K : ℝ) ^ M.natDegree * (Fintype.card K : ℝ) ^ (S.natDegree - M.natDegree) := by
      rw [← pow_add, Nat.add_sub_of_le hMdeg_le]
    have hprod_norm : ∏ P ∈ D, (polyNorm K P)⁻¹ = ((Fintype.card K : ℝ) ^ M.natDegree)⁻¹ := by
      rw [hbp.2.2.2.1, CP20.Divisor.weight, Finset.prod_inv_distrib]
      congr 1
      unfold polyNorm
      rw [Finset.prod_pow_eq_pow_sum]
    rw [hprod_norm, hpow]
    have h1 : (Fintype.card K : ℝ) ^ M.natDegree ≠ 0 := (pow_pos hq_pos _).ne'
    have h2 : (Fintype.card K : ℝ) ^ (S.natDegree - M.natDegree) ≠ 0 := (pow_pos hq_pos _).ne'
    field_simp [h1, h2]
  rw [hsum, div_eq_mul_inv, Finset.sum_mul]
  calc
    ∑ D ∈ S_bad.powerset, (-1 : ℝ) ^ D.card *
        (((lowDegPoly K S.natDegree).filter (fun r => CP20.Divisor.block D ∣ (A₀ * r ^ 2 + B₀))).card : ℝ) *
        ((Fintype.card K : ℝ) ^ S.natDegree)⁻¹
        = ∑ D ∈ S_bad.powerset, (-1 : ℝ) ^ D.card * ∏ P ∈ D, (polyNorm K P)⁻¹ := by
          refine Finset.sum_congr rfl fun D hD => ?_
          rw [mul_assoc, ← div_eq_mul_inv, hcard_D D hD]
    _ = ∏ P ∈ S_bad, (1 - (polyNorm K P)⁻¹) := (prod_one_sub_eq_sum_powerset S_bad _).symm
    _ = admissibleDensity K A₀ S := rfl

/-- Density of monic squarefree multiples of `R` that are coprime to `S`:
`sqfDensityCoprime K S R = sqfDensity K R * ∏_{P ∈ primes S} (1 + |P|⁻¹)⁻¹`. -/
def sqfDensityCoprime (K : Type) [Field K] [Fintype K] (S R : K[X]) : ℝ :=
  sqfDensity K R * ∏ P ∈ CP20.Divisor.primes S, (1 + (polyNorm K P)⁻¹)⁻¹

lemma sqfDensityCoprime_le_sqfDensity (S R : K[X]) :
    sqfDensityCoprime K S R ≤ sqfDensity K R := by
  unfold sqfDensityCoprime
  have h1 : ∏ P ∈ CP20.Divisor.primes S, (1 + (polyNorm K P)⁻¹)⁻¹ ≤ 1 := by
    have hgen : ∀ s : Finset K[X], ∏ P ∈ s, (1 + (polyNorm K P)⁻¹)⁻¹ ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha]
        have ha_nn : 0 ≤ (1 + (polyNorm K a)⁻¹)⁻¹ := by unfold polyNorm; positivity
        have ha_le : (1 + (polyNorm K a)⁻¹)⁻¹ ≤ 1 := by
          have hnn : 0 ≤ (polyNorm K a)⁻¹ := by unfold polyNorm; positivity
          exact inv_le_one_of_one_le₀ (by linarith)
        have ht_nn : 0 ≤ ∏ P ∈ t, (1 + (polyNorm K P)⁻¹)⁻¹ :=
          Finset.prod_nonneg fun P _ => by unfold polyNorm; positivity
        exact (mul_le_mul ha_le ih ht_nn (by norm_num)).trans (by norm_num)
    exact hgen (CP20.Divisor.primes S)
  exact mul_le_of_le_one_right (sqfDensity_bounds K R).1 h1

/-- Asymptotic count of `sqfMultiplesCoprime K S U m` via inclusion-exclusion on `primes S`
and `PrimePolyCount.card_sqfMultiples_approx`. -/
theorem card_sqfMultiplesCoprime_approx {S U : K[X]} (hSmon : S.Monic)
    (hUm : U.Monic) (hUsq : Squarefree U) (hcopUS : IsCoprime U S) (m : ℕ) :
    |((sqfMultiplesCoprime K S U m).card : ℝ) / (Fintype.card K : ℝ) ^ m -
        sqfDensityCoprime K S U| ≤
      (6 : ℝ) ^ S.natDegree * (3 : ℝ) ^ U.natDegree *
        (Fintype.card K : ℝ) ^ (-(m : ℝ) / 2) := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  set Pset := CP20.Divisor.primes S
  have hcard_ie :
      ((sqfMultiplesCoprime K S U m).card : ℝ) =
      ∑ D ∈ Pset.powerset, (-1 : ℝ) ^ D.card *
        ((sqfMultiples K (U * CP20.Divisor.block D) m).card : ℝ) := by
    have h1 : ((sqfMultiplesCoprime K S U m).card : ℝ) =
        ∑ L ∈ sqfMultiples K U m, if IsCoprime L S then (1 : ℝ) else 0 := by
      unfold sqfMultiplesCoprime
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hind : ∀ L ∈ sqfMultiples K U m,
        (if IsCoprime L S then (1 : ℝ) else 0) =
        ∑ D ∈ Pset.powerset, (-1 : ℝ) ^ D.card *
          (if (U * CP20.Divisor.block D) ∣ L then (1 : ℝ) else 0) := by
      intro L hL
      have hUL : U ∣ L := (mem_sqfMultiples.mp hL).2.2.2
      have hprod : (if IsCoprime L S then (1 : ℝ) else 0) =
          ∏ P ∈ Pset, (1 - if P ∣ L then (1 : ℝ) else 0) := by
        rw [isCoprime_iff_forall_primes_not_dvd hSmon.ne_zero]
        by_cases hall : ∀ P ∈ Pset, ¬ P ∣ L
        · rw [ite_eq_left hall]
          exact (Finset.prod_eq_one fun P hP => by simp [hall P hP]).symm
        · rw [ite_eq_right hall]
          push Not at hall
          obtain ⟨P, hP, hPL⟩ := hall
          exact (Finset.prod_eq_zero hP (by simp [hPL])).symm
      rw [hprod, prod_one_sub_eq_sum_powerset]
      refine Finset.sum_congr rfl fun D hD => ?_
      congr 1
      have hDsub : D ⊆ Pset := Finset.mem_powerset.mp hD
      have hcopUD : IsCoprime U (CP20.Divisor.block D) := by
        unfold CP20.Divisor.block
        refine IsCoprime.prod_right fun P hP => ?_
        have hPpr := (CP20.Divisor.mem_primes hSmon.ne_zero).mp (hDsub hP)
        have hPnotU : ¬ P ∣ U := fun hPU =>
          (isCoprime_iff_forall_primes_not_dvd hSmon.ne_zero).mp hcopUS P (hDsub hP) hPU
        exact (hPpr.1.coprime_iff_not_dvd.mpr hPnotU).symm
      have hD_dvd_iff : (U * CP20.Divisor.block D) ∣ L ↔ ∀ P ∈ D, P ∣ L := by
        constructor
        · intro hUD P hPD
          exact ((Finset.dvd_prod_of_mem id hPD).trans (dvd_mul_left _ U)).trans hUD
        · intro hall
          have hblk : CP20.Divisor.block D ∣ L :=
            block_dvd_of_forall_mem_dvd
              (fun P hP => let h := (CP20.Divisor.mem_primes hSmon.ne_zero).mp (hDsub hP); ⟨h.2.1, h.1⟩)
              hall
          exact hcopUD.mul_dvd hUL hblk
      by_cases hUD : (U * CP20.Divisor.block D) ∣ L
      · rw [ite_eq_left hUD]
        exact Finset.prod_eq_one fun P hP => by simp [hD_dvd_iff.mp hUD P hP]
      · rw [ite_eq_right hUD]
        have hnot : ¬ ∀ P ∈ D, P ∣ L := fun h => hUD (hD_dvd_iff.mpr h)
        push Not at hnot
        obtain ⟨P, hP, hPnd⟩ := hnot
        exact Finset.prod_eq_zero hP (by simp [hPnd])
    rw [h1, Finset.sum_congr rfl hind, Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1; congr 1
    ext L
    simp only [Finset.mem_filter, mem_sqfMultiples]
    constructor
    · rintro ⟨⟨hLm, hLd, hLsq, _⟩, hUD⟩; exact ⟨hLm, hLd, hLsq, hUD⟩
    · rintro ⟨hLm, hLd, hLsq, hUD⟩; exact ⟨⟨hLm, hLd, hLsq, (dvd_mul_right U _).trans hUD⟩, hUD⟩
  have hdens_ie :
      sqfDensityCoprime K S U =
      ∑ D ∈ Pset.powerset, (-1 : ℝ) ^ D.card * sqfDensity K (U * CP20.Divisor.block D) := by
    have hterm : ∀ D ∈ Pset.powerset,
        sqfDensity K (U * CP20.Divisor.block D) =
          sqfDensity K U * ∏ P ∈ D, (1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) := by
      intro D hD
      have hDsub : D ⊆ Pset := Finset.mem_powerset.mp hD
      have hbp := CP20.Divisor.block_props hSmon hDsub
      have hcopUD : IsCoprime U (CP20.Divisor.block D) := by
        unfold CP20.Divisor.block
        refine IsCoprime.prod_right fun P hP => ?_
        have hPpr := (CP20.Divisor.mem_primes hSmon.ne_zero).mp (hDsub hP)
        have hPnotU : ¬ P ∣ U := fun hPU =>
          (isCoprime_iff_forall_primes_not_dvd hSmon.ne_zero).mp hcopUS P (hDsub hP) hPU
        exact (hPpr.1.coprime_iff_not_dvd.mpr hPnotU).symm
      have hDsq : Squarefree (CP20.Divisor.block D) := by
        have hb : CP20.Divisor.block D = D.val.prod := by
          rw [CP20.Divisor.block, Finset.prod_val]; rfl
        have hnf : normalizedFactors (CP20.Divisor.block D) = D.val := by
          rw [hb, normalizedFactors_prod_eq D.val (fun P hP => ((CP20.Divisor.mem_primes hSmon.ne_zero).mp (hDsub hP)).1)]
          exact (Multiset.map_congr rfl (g := id)
            (fun P hP => ((CP20.Divisor.mem_primes hSmon.ne_zero).mp (hDsub hP)).2.1.normalize_eq_self)).trans
            (Multiset.map_id _)
        exact (squarefree_iff_nodup_normalizedFactors hbp.1.ne_zero).mpr (hnf.symm ▸ D.nodup)
      have hsqUD : Squarefree (U * CP20.Divisor.block D) :=
        gen_squarefree_mul_of_coprime hUsq hDsq hcopUD
      obtain ⟨hdisj, hunion⟩ := primes_mul_of_squarefree hUm hbp.1 hsqUD
      have hprD : CP20.Divisor.primes (CP20.Divisor.block D) = D := by
        unfold CP20.Divisor.primes; rw [hbp.2.2.1]; ext P; simp
      rw [hprD] at hdisj hunion
      unfold sqfDensity
      rw [hunion, Finset.prod_union hdisj, mul_assoc]
    have hrew :
        ∑ D ∈ Pset.powerset, (-1 : ℝ) ^ D.card * sqfDensity K (U * CP20.Divisor.block D) =
        sqfDensity K U * ∑ D ∈ Pset.powerset, (-1 : ℝ) ^ D.card *
          ∏ P ∈ D, (1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D hD => ?_
      rw [hterm D hD]; ring
    rw [hrew, ← prod_one_sub_eq_sum_powerset]
    unfold sqfDensityCoprime
    congr 1
    refine Finset.prod_congr rfl fun P _ => ?_
    unfold polyNorm
    have hqp : (0 : ℝ) < (Fintype.card K : ℝ) ^ P.natDegree := pow_pos hq_pos _
    field_simp [hqp.ne']
    ring
  rw [hcard_ie, div_eq_mul_inv, Finset.sum_mul, hdens_ie, ← Finset.sum_sub_distrib]
  have hterm_bd : ∀ D ∈ Pset.powerset,
      |(-1 : ℝ) ^ D.card * ((sqfMultiples K (U * CP20.Divisor.block D) m).card : ℝ) *
          ((Fintype.card K : ℝ) ^ m)⁻¹ -
        (-1 : ℝ) ^ D.card * sqfDensity K (U * CP20.Divisor.block D)| ≤
      (3 : ℝ) ^ S.natDegree * (3 : ℝ) ^ U.natDegree * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 2) := by
    intro D hD
    have hDsub : D ⊆ Pset := Finset.mem_powerset.mp hD
    have hbp := CP20.Divisor.block_props hSmon hDsub
    have hcopUD : IsCoprime U (CP20.Divisor.block D) := by
      unfold CP20.Divisor.block
      refine IsCoprime.prod_right fun P hP => ?_
      have hPpr := (CP20.Divisor.mem_primes hSmon.ne_zero).mp (hDsub hP)
      have hPnotU : ¬ P ∣ U := fun hPU =>
        (isCoprime_iff_forall_primes_not_dvd hSmon.ne_zero).mp hcopUS P (hDsub hP) hPU
      exact (hPpr.1.coprime_iff_not_dvd.mpr hPnotU).symm
    have hDsq : Squarefree (CP20.Divisor.block D) := by
      have hb : CP20.Divisor.block D = D.val.prod := by
        rw [CP20.Divisor.block, Finset.prod_val]; rfl
      have hnf : normalizedFactors (CP20.Divisor.block D) = D.val := by
        rw [hb, normalizedFactors_prod_eq D.val (fun P hP => ((CP20.Divisor.mem_primes hSmon.ne_zero).mp (hDsub hP)).1)]
        exact (Multiset.map_congr rfl (g := id)
          (fun P hP => ((CP20.Divisor.mem_primes hSmon.ne_zero).mp (hDsub hP)).2.1.normalize_eq_self)).trans
          (Multiset.map_id _)
      exact (squarefree_iff_nodup_normalizedFactors hbp.1.ne_zero).mpr (hnf.symm ▸ D.nodup)
    have hfac :
        (-1 : ℝ) ^ D.card * ((sqfMultiples K (U * CP20.Divisor.block D) m).card : ℝ) *
            ((Fintype.card K : ℝ) ^ m)⁻¹ -
          (-1 : ℝ) ^ D.card * sqfDensity K (U * CP20.Divisor.block D) =
        (-1 : ℝ) ^ D.card *
          (((sqfMultiples K (U * CP20.Divisor.block D) m).card : ℝ) / (Fintype.card K : ℝ) ^ m -
            sqfDensity K (U * CP20.Divisor.block D)) := by rw [div_eq_mul_inv]; ring
    rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have happrox := card_sqfMultiples_approx K (hUm.mul hbp.1)
      (gen_squarefree_mul_of_coprime hUsq hDsq hcopUD) m
    have hdeg_le : (U * CP20.Divisor.block D).natDegree ≤ U.natDegree + S.natDegree := by
      rw [natDegree_mul hUm.ne_zero hbp.1.ne_zero]
      have := natDegree_le_of_dvd hbp.2.1 hSmon.ne_zero
      omega
    have h3pow : (3 : ℝ) ^ (U * CP20.Divisor.block D).natDegree ≤
        (3 : ℝ) ^ S.natDegree * (3 : ℝ) ^ U.natDegree := by
      rw [← pow_add, Nat.add_comm]
      exact pow_le_pow_right₀ (by norm_num) hdeg_le
    refine happrox.trans ?_
    exact mul_le_mul_of_nonneg_right h3pow (by positivity)
  have hcard_pow : (Pset.powerset.card : ℝ) ≤ (2 : ℝ) ^ S.natDegree := by
    rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (card_primes_le_natDegree hSmon)
  calc
    |∑ D ∈ Pset.powerset, _|
        ≤ ∑ D ∈ Pset.powerset, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _D ∈ Pset.powerset,
          (3 : ℝ) ^ S.natDegree * (3 : ℝ) ^ U.natDegree * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 2) :=
          Finset.sum_le_sum hterm_bd
    _ = (Pset.powerset.card : ℝ) *
          ((3 : ℝ) ^ S.natDegree * (3 : ℝ) ^ U.natDegree * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ S.natDegree *
          ((3 : ℝ) ^ S.natDegree * (3 : ℝ) ^ U.natDegree * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hcard_pow (by positivity)
    _ = (6 : ℝ) ^ S.natDegree * (3 : ℝ) ^ U.natDegree * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 2) := by
          have h23 : (2 : ℝ) ^ S.natDegree * (3 : ℝ) ^ S.natDegree = (6 : ℝ) ^ S.natDegree := by
            rw [← mul_pow]; norm_num
          rw [← mul_assoc, ← mul_assoc, h23]

end UnsignedCoprimeSeries

/-! ### Section 2 (Steps A & B): Arbitrary-Parity Half-Integer Folding, 3-Term Split, and Outer/Main Errors -/

section GeneralStepsAB

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- **Arbitrary-parity real-centered pointwise identity** (works for BOTH even and odd `N ≥ 1`!):
`N * 1_{Irreducible Y} = ∑_{j=0}^N (N/2 - j) * B_j(Y)`. -/
theorem folding_centered_sum_real {Y : K[X]} {N : ℕ}
    (hY : Y.Monic) (hsq : Squarefree Y) (hdeg : Y.natDegree = N) (hN : 1 ≤ N) :
    (N : ℝ) * (if Irreducible Y then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range (N + 1), ((N : ℝ) / 2 - (j : ℝ)) * (CP20.Divisor.B Y j : ℝ) := by
  have hpos : 0 < Y.natDegree := by omega
  have hL : (N : ℤ) * (if Irreducible Y then (1 : ℤ) else 0) = (CP20.Divisor.mangoldt Y : ℤ) := by
    rw [mangoldt_eq_of_squarefree hY hsq hpos, hdeg]
    split_ifs <;> simp
  have hopen := mangoldt_eq_sum_B hY hpos
  rw [← hL, hdeg] at hopen
  have hopen_r : (N : ℝ) * (if Irreducible Y then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range (N + 1), ((N : ℝ) - (j : ℝ)) * (CP20.Divisor.B Y j : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hopen
    push_cast at h
    convert h using 1
  have htot_r : ∑ j ∈ Finset.range (N + 1), (CP20.Divisor.B Y j : ℝ) = 0 := by
    have h := CP20.Divisor.B_total hY hpos
    rw [hdeg] at h
    exact_mod_cast h
  rw [hopen_r]
  have hdiff :
      (∑ j ∈ Finset.range (N + 1), ((N : ℝ) - (j : ℝ)) * (CP20.Divisor.B Y j : ℝ)) -
      (∑ j ∈ Finset.range (N + 1), ((N : ℝ) / 2 - (j : ℝ)) * (CP20.Divisor.B Y j : ℝ)) = 0 := by
    rw [← Finset.sum_sub_distrib]
    have hrew : ∀ j ∈ Finset.range (N + 1),
        ((N : ℝ) - (j : ℝ)) * (CP20.Divisor.B Y j : ℝ) -
          ((N : ℝ) / 2 - (j : ℝ)) * (CP20.Divisor.B Y j : ℝ) =
        ((N : ℝ) / 2) * (CP20.Divisor.B Y j : ℝ) := fun j _ => by ring
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, htot_r, mul_zero]
  linarith

omit [Fintype K] [CharP K 2] in
/-- **Arbitrary-parity pointwise symmetric folding identity** (valid for BOTH even and odd `N ≥ 1`):
`N * 1_{Irreducible Y} = ∑_{j < (N + 1)/2} (N/2 - j) * (B_j(Y) - μ(Y) * B_j(Y))`. -/
theorem symmetric_folding_pointwise_real {Y : K[X]} {N : ℕ}
    (hY : Y.Monic) (hsq : Squarefree Y) (hdeg : Y.natDegree = N) (hN : 1 ≤ N) :
    (N : ℝ) * (if Irreducible Y then (1 : ℝ) else 0) =
      ∑ j ∈ Finset.range ((N + 1) / 2),
        ((N : ℝ) / 2 - (j : ℝ)) *
          ((CP20.Divisor.B Y j : ℝ) - (CP20.mobius Y : ℝ) * (CP20.Divisor.B Y j : ℝ)) := by
  rw [folding_centered_sum_real hY hsq hdeg hN]
  set k := (N + 1) / 2
  -- Partition `range (N + 1)` into `range k` (low), optional middle `{N/2}` (when `N` even),
  -- and `Icc (N/2 + 1) N` (high, paired with `range k` via `j ↦ N - j`).
  have hhi_eq :
      ∑ j ∈ Finset.Icc (N / 2 + 1) N, ((N : ℝ) / 2 - (j : ℝ)) * (CP20.Divisor.B Y j : ℝ) =
      ∑ j ∈ Finset.range k,
        -((N : ℝ) / 2 - (j : ℝ)) * ((CP20.mobius Y : ℝ) * (CP20.Divisor.B Y j : ℝ)) := by
    symm
    refine Finset.sum_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hjlt : j < k := Finset.mem_range.mp hj
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ hEq
      have h1 : j₁ < k := Finset.mem_range.mp hj₁
      have h2 : j₂ < k := Finset.mem_range.mp hj₂
      omega
    · intro j hj
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hj
      exact ⟨N - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hjlt : j < k := Finset.mem_range.mp hj
      have hjle : j ≤ N := by omega
      have hcomp := CP20.Divisor.B_complement hY hsq (t := j) (by omega)
      rw [hdeg] at hcomp
      have hcomp_r : (CP20.Divisor.B Y (N - j) : ℝ) =
          (CP20.mobius Y : ℝ) * (CP20.Divisor.B Y j : ℝ) := by exact_mod_cast hcomp
      rw [hcomp_r, Nat.cast_sub hjle]
      ring
  -- Split `range (N + 1)` at `k` and `N / 2 + 1`
  have hsplit :
      ∑ j ∈ Finset.range (N + 1), ((N : ℝ) / 2 - (j : ℝ)) * (CP20.Divisor.B Y j : ℝ) =
      (∑ j ∈ Finset.range k, ((N : ℝ) / 2 - (j : ℝ)) * (CP20.Divisor.B Y j : ℝ)) +
      (∑ j ∈ Finset.Icc (N / 2 + 1) N, ((N : ℝ) / 2 - (j : ℝ)) * (CP20.Divisor.B Y j : ℝ)) := by
    have hdisj : Disjoint (Finset.range k) (Finset.Icc (N / 2 + 1) N) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := Finset.mem_range.mp hj1
      have h2 := (Finset.mem_Icc.mp hj2).1
      omega
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro j hj
      rcases Finset.mem_union.mp hj with h1 | h2
      · exact Finset.mem_range.mpr (by have := Finset.mem_range.mp h1; omega)
      · exact Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp h2).2; omega)
    · intro j hj hnot
      have hjN : j ≤ N := by have := Finset.mem_range.mp hj; omega
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc, not_or] at hnot
      -- Only possible missing element is `j = N / 2` when `N` is even!
      have heven : 2 * j = N := by omega
      have hzero : (N : ℝ) / 2 - (j : ℝ) = 0 := by
        have : (N : ℝ) = 2 * (j : ℝ) := by exact_mod_cast heven.symm
        linarith
      rw [hzero, zero_mul]
  rw [hsplit, hhi_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

omit [CharP K 2] in
/-- **Exact 3-term pointwise folding split (`[A] + [B] + [C]`)** for arbitrary parity `N ≥ 1`,
degree origin `m ≤ N / 2`, smooth cutoff `W ≥ 1`, and `c_ceil : ℕ` with
`(N : ℝ) / 2 - (m : ℝ) ≤ (c_ceil : ℝ) ≤ (W : ℝ)` and `2 * W + c_ceil ≤ N - m`:
```
N * 1_{Irreducible Y}
  = ∑_{j=0}^{m} (N/2 - j) * B_j(Y)                                           -- [A] unsigned exact main term
  + ∑_{d=1}^{2W + c_ceil} g W ((N/2 - m) - d) * B_{m + d}(Y)                 -- [B] inner positive d
  - ∑_{j < (N+1)/2} ((N/2 - j) - g W (N/2 - j)) * μ(Y) * B_j(Y)              -- [C] signed outer
```
Works identically for BOTH even and odd `N`! -/
theorem general_pointwise_folding_split {Y : K[X]} {N m W c_ceil : ℕ}
    (hY : Y.Monic) (hsq : Squarefree Y) (hdeg : Y.natDegree = N) (hN : 1 ≤ N)
    (hW1 : 1 ≤ W) (hm_le : m ≤ N / 2)
    (hc_le : (N : ℝ) / 2 - (m : ℝ) ≤ (c_ceil : ℝ)) (hcW : c_ceil ≤ W) :
    let c_shift : ℝ := (N : ℝ) / 2 - (m : ℝ)
    let D_max : ℕ := 2 * W + c_ceil
    (N : ℝ) * (if Irreducible Y then (1 : ℝ) else 0) =
      (∑ j ∈ Finset.range (m + 1), ((N : ℝ) / 2 - (j : ℝ)) * (CP20.Divisor.B Y j : ℝ)) +
      (∑ d ∈ Finset.Icc 1 D_max, g (W : ℝ) (c_shift - (d : ℝ)) * (CP20.Divisor.B Y (m + d) : ℝ)) -
      (∑ j ∈ Finset.range ((N + 1) / 2),
        (((N : ℝ) / 2 - (j : ℝ)) - g (W : ℝ) ((N : ℝ) / 2 - (j : ℝ))) *
          ((CP20.mobius Y : ℝ) * (CP20.Divisor.B Y j : ℝ))) := by
  intro c_shift D_max
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  rw [folding_centered_sum_real hY hsq hdeg hN]
  -- Rewrite Term [C] via `k = N - j` over `Icc (N/2 + 1) N`!
  have hC_eq :
      -(∑ j ∈ Finset.range ((N + 1) / 2),
        (((N : ℝ) / 2 - (j : ℝ)) - g (W : ℝ) ((N : ℝ) / 2 - (j : ℝ))) *
          ((CP20.mobius Y : ℝ) * (CP20.Divisor.B Y j : ℝ))) =
      ∑ k ∈ Finset.Icc (N / 2 + 1) N,
        (((N : ℝ) / 2 - (k : ℝ)) - g (W : ℝ) ((N : ℝ) / 2 - (k : ℝ))) * (CP20.Divisor.B Y k : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ hEq
      have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega
    · intro k hk
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hk
      exact ⟨N - k, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      have hjle : j ≤ N := by have := Finset.mem_range.mp hj; omega
      have hcomp := CP20.Divisor.B_complement hY hsq (t := j) (by omega)
      rw [hdeg] at hcomp
      have hcomp_r : (CP20.Divisor.B Y (N - j) : ℝ) =
          (CP20.mobius Y : ℝ) * (CP20.Divisor.B Y j : ℝ) := by exact_mod_cast hcomp
      have hneg_arg : (N : ℝ) / 2 - ((N - j : ℕ) : ℝ) = -((N : ℝ) / 2 - (j : ℝ)) := by
        rw [Nat.cast_sub hjle]; ring
      rw [hcomp_r, hneg_arg, g_neg]
      ring
  -- Rewrite Term [B] over `k = m + d ∈ Icc (m + 1) N`!
  have hB_eq :
      ∑ d ∈ Finset.Icc 1 D_max, g (W : ℝ) (c_shift - (d : ℝ)) * (CP20.Divisor.B Y (m + d) : ℝ) =
      ∑ k ∈ Finset.Icc (m + 1) N, g (W : ℝ) ((N : ℝ) / 2 - (k : ℝ)) * (CP20.Divisor.B Y k : ℝ) := by
    -- Extend or truncate both sides to `Icc (m + 1) (max N (m + D_max))`!
    -- For `k > N`, `B Y k = 0`; for `k > m + D_max`, `g W (N/2 - k) = 0`!
    set M := max N (m + D_max)
    have hB1 :
        ∑ d ∈ Finset.Icc 1 D_max, g (W : ℝ) (c_shift - (d : ℝ)) * (CP20.Divisor.B Y (m + d) : ℝ) =
        ∑ k ∈ Finset.Icc (m + 1) (m + D_max),
          g (W : ℝ) ((N : ℝ) / 2 - (k : ℝ)) * (CP20.Divisor.B Y k : ℝ) := by
      refine Finset.sum_bij (fun d _ => m + d) ?_ ?_ ?_ ?_
      · intro d hd; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hd; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro _ _ _ _ hEq; omega
      · intro k hk; obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        exact ⟨k - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro d _
        have harg : c_shift - (d : ℝ) = (N : ℝ) / 2 - ((m + d : ℕ) : ℝ) := by
          dsimp only [c_shift]; push_cast; ring
        rw [harg]
    have hB2 :
        ∑ k ∈ Finset.Icc (m + 1) (m + D_max),
          g (W : ℝ) ((N : ℝ) / 2 - (k : ℝ)) * (CP20.Divisor.B Y k : ℝ) =
        ∑ k ∈ Finset.Icc (m + 1) M,
          g (W : ℝ) ((N : ℝ) / 2 - (k : ℝ)) * (CP20.Divisor.B Y k : ℝ) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_right _ _)) ?_
      intro k hk hnot
      have hgt : m + D_max < k := by
        have := Finset.mem_Icc.mp hk
        simp only [Finset.mem_Icc] at hnot
        omega
      have hge2W : 2 * (W : ℝ) ≤ |(N : ℝ) / 2 - (k : ℝ)| := by
        have h1 : (m : ℝ) + (2 * (W : ℝ) + (c_ceil : ℝ)) ≤ (k : ℝ) := by
          have : m + D_max ≤ k := by omega
          have hcast : ((m + D_max : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
          dsimp only [D_max] at hcast; push_cast at hcast; exact hcast
        rw [abs_of_nonpos (by linarith)]
        linarith
      rw [g_eq_zero hW_pos hge2W, zero_mul]
    have hB3 :
        ∑ k ∈ Finset.Icc (m + 1) N,
          g (W : ℝ) ((N : ℝ) / 2 - (k : ℝ)) * (CP20.Divisor.B Y k : ℝ) =
        ∑ k ∈ Finset.Icc (m + 1) M,
          g (W : ℝ) ((N : ℝ) / 2 - (k : ℝ)) * (CP20.Divisor.B Y k : ℝ) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) ?_
      intro k hk hnot
      have hgt : N < k := by
        have := Finset.mem_Icc.mp hk
        simp only [Finset.mem_Icc] at hnot
        omega
      have hB0 : CP20.Divisor.B Y k = 0 := by
        rw [B_eq_sum_monics hY.ne_zero k]
        refine Finset.sum_eq_zero fun D hD => ?_
        split_ifs with hDY
        · exfalso
          have hDdeg := (CP20.Divisor.mem_monics.mp hD).2
          have hle := natDegree_le_of_dvd hDY hY.ne_zero
          omega
        · rfl
      rw [hB0, Int.cast_zero, mul_zero]
    rw [hB1, hB2, hB3]
  -- Split `Icc (m + 1) N` into `Icc (m + 1) (N / 2)` (where `g W (N/2 - k) = N/2 - k`) and `Icc (N/2 + 1) N`!
  rw [sub_eq_add_neg, add_assoc, hB_eq, hC_eq]
  have hIcc_split :
      ∑ k ∈ Finset.Icc (m + 1) N, g (W : ℝ) ((N : ℝ) / 2 - (k : ℝ)) * (CP20.Divisor.B Y k : ℝ) =
      (∑ k ∈ Finset.Icc (m + 1) (N / 2), ((N : ℝ) / 2 - (k : ℝ)) * (CP20.Divisor.B Y k : ℝ)) +
      (∑ k ∈ Finset.Icc (N / 2 + 1) N, g (W : ℝ) ((N : ℝ) / 2 - (k : ℝ)) * (CP20.Divisor.B Y k : ℝ)) := by
    have hdisj : Disjoint (Finset.Icc (m + 1) (N / 2)) (Finset.Icc (N / 2 + 1) N) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have := (Finset.mem_Icc.mp hk1).2
      have := (Finset.mem_Icc.mp hk2).1
      omega
    have hunion : Finset.Icc (m + 1) (N / 2) ∪ Finset.Icc (N / 2 + 1) N = Finset.Icc (m + 1) N := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    have hself : g (W : ℝ) ((N : ℝ) / 2 - (k : ℝ)) = (N : ℝ) / 2 - (k : ℝ) := by
      apply g_eq_self hW_pos
      have hnn : 0 ≤ (N : ℝ) / 2 - (k : ℝ) := by
        have : 2 * k ≤ N := by omega
        have hcast : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      rw [abs_of_nonneg hnn]
      have hm_le_k : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show m ≤ k by omega)
      have hcW_r : (c_ceil : ℝ) ≤ (W : ℝ) := by exact_mod_cast hcW
      linarith
    rw [hself]
  rw [hIcc_split, add_assoc, ← Finset.sum_add_distrib]
  have hhi_cancel :
      ∑ k ∈ Finset.Icc (N / 2 + 1) N,
        (g (W : ℝ) ((N : ℝ) / 2 - (k : ℝ)) * (CP20.Divisor.B Y k : ℝ) +
          (((N : ℝ) / 2 - (k : ℝ)) - g (W : ℝ) ((N : ℝ) / 2 - (k : ℝ))) * (CP20.Divisor.B Y k : ℝ)) =
      ∑ k ∈ Finset.Icc (N / 2 + 1) N, ((N : ℝ) / 2 - (k : ℝ)) * (CP20.Divisor.B Y k : ℝ) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [hhi_cancel, ← add_assoc]
  -- Recombine `range (m + 1) ∪ Icc (m + 1) (N / 2) ∪ Icc (N / 2 + 1) N = range (N + 1)`!
  have hd1 : Disjoint (Finset.range (m + 1)) (Finset.Icc (m + 1) (N / 2)) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega
  have hu1 : Finset.range (m + 1) ∪ Finset.Icc (m + 1) (N / 2) = Finset.range (N / 2 + 1) := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  have hd2 : Disjoint (Finset.range (N / 2 + 1)) (Finset.Icc (N / 2 + 1) N) := by
    rw [Finset.disjoint_left]; intro k h1 h2
    have := Finset.mem_range.mp h1; have := (Finset.mem_Icc.mp h2).1; omega
  have hu2 : Finset.range (N / 2 + 1) ∪ Finset.Icc (N / 2 + 1) N = Finset.range (N + 1) := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  rw [← Finset.sum_union hd1, hu1, ← Finset.sum_union hd2, hu2]

/-- Exact short-modulus expectation of `B_j(A₀ * F ^ 2 + B₀)` over an admissible class
`polyClass K S f₀ m` for `j ≤ m`:
`finAvg (polyClass K S f₀ m) (fun F => (B (A₀ * F ^ 2 + B₀) j : ℝ)) = uCoeff K S j`. -/
theorem finAvg_polyClass_B_eq {A₀ B₀ S f₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0) (hSmon : S.Monic)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    {γ : K} (hγ : γ ≠ 0) {n m j : ℕ}
    (hdegB : B₀.natDegree < 2 * n + A₀.natDegree) (hSm : S.natDegree + m ≤ n) (hjm : j ≤ m)
    (hf₀ : f₀ ∈ polyBox K γ n) (hadm : IsCoprime (A₀ * f₀ ^ 2 + B₀) S) :
    finAvg (polyClass K S f₀ m) (fun F => (CP20.Divisor.B (A₀ * F ^ 2 + B₀) j : ℝ)) =
      uCoeff K S j := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hsum_int :
      ∑ F ∈ polyClass K S f₀ m, CP20.Divisor.B (A₀ * F ^ 2 + B₀) j =
        (Fintype.card K : ℤ) ^ (m - j) * ∑ M ∈ sqfMonicsCoprime K S j, CP20.mobius M := by
    calc
      ∑ F ∈ polyClass K S f₀ m, CP20.Divisor.B (A₀ * F ^ 2 + B₀) j
          = ∑ F ∈ polyClass K S f₀ m, ∑ M ∈ CP20.Divisor.monics K j,
              if M ∣ (A₀ * F ^ 2 + B₀) then CP20.mobius M else 0 := by
            refine Finset.sum_congr rfl fun F hF => ?_
            have hFbox : F ∈ polyBox K γ n := polyClass_subset_polyBox hSmon hf₀ hSm hF
            exact B_eq_sum_monics (generalQuad_props hA₀ hγ hdegB hFbox).2.2 j
      _ = ∑ M ∈ CP20.Divisor.monics K j, ∑ F ∈ polyClass K S f₀ m,
            if M ∣ (A₀ * F ^ 2 + B₀) then CP20.mobius M else 0 := Finset.sum_comm
      _ = ∑ M ∈ sqfMonicsCoprime K S j, (Fintype.card K : ℤ) ^ (m - j) * CP20.mobius M := by
            have hfilt : sqfMonicsCoprime K S j =
                (CP20.Divisor.monics K j).filter (fun M => Squarefree M ∧ IsCoprime M S) := by
              ext M; simp only [sqfMonicsCoprime, sqfMonics, Finset.mem_filter]; tauto
            rw [hfilt, Finset.sum_filter]
            refine Finset.sum_congr rfl fun M hM => ?_
            obtain ⟨hMm, hMd⟩ := CP20.Divisor.mem_monics.mp hM
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            by_cases hcond : Squarefree M ∧ IsCoprime M S
            · rw [ite_eq_left hcond]
              have hcopA := isCoprime_A₀_of_isCoprime_S hA₀ hW₀ hS_bad hcond.2
              rw [card_polyClass_dvd_generalQuad hSmon.ne_zero hMm hcond.1 hcopA hcond.2 (hMd ▸ hjm),
                hMd, Nat.cast_pow]
            · rw [ite_eq_right hcond]
              by_cases hsq : Squarefree M
              · have hnotS : ¬ IsCoprime M S := fun h => hcond ⟨hsq, h⟩
                have hzero : ((polyClass K S f₀ m).filter (fun F => M ∣ (A₀ * F ^ 2 + B₀))).card = 0 := by
                  refine Finset.card_eq_zero.mpr ?_
                  ext F
                  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro hF hMF
                  obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hF
                  have hcopY := isCoprime_quad_of_mem_polyClass (T := T) hadm
                  obtain ⟨Q, hQ⟩ := hMF
                  rw [hQ] at hcopY
                  exact hnotS hcopY.of_mul_left_left
                rw [hzero, Nat.cast_zero, zero_mul]
              · rw [CP20.mobius_of_not_squarefree hsq, mul_zero]
      _ = (Fintype.card K : ℤ) ^ (m - j) * ∑ M ∈ sqfMonicsCoprime K S j, CP20.mobius M := by
            rw [← Finset.mul_sum]
  have hsum_r :
      ∑ F ∈ polyClass K S f₀ m, (CP20.Divisor.B (A₀ * F ^ 2 + B₀) j : ℝ) =
        (Fintype.card K : ℝ) ^ (m - j) * ∑ M ∈ sqfMonicsCoprime K S j, (CP20.mobius M : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hsum_int
    push_cast at h; exact h
  unfold finAvg uCoeff
  rw [card_polyClass hSmon.ne_zero m, Nat.cast_pow, hsum_r]
  have hpow : (Fintype.card K : ℝ) ^ m =
      (Fintype.card K : ℝ) ^ j * (Fintype.card K : ℝ) ^ (m - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjm]
  rw [hpow]
  have h1 : (Fintype.card K : ℝ) ^ j ≠ 0 := (pow_pos hq_pos _).ne'
  have h2 : (Fintype.card K : ℝ) ^ (m - j) ≠ 0 := (pow_pos hq_pos _).ne'
  field_simp [h1, h2]

/-- General inner-range window width `genW n = 2 * outerL0 n` (`CP20-Q4 §10`, line 339). -/
def genW (n : ℕ) : ℕ := 2 * outerL0 n

/-- Elementary exponential-vs-polynomial bound `(3 / 4) ^ m ≤ 24 * 4 ^ 4 / m ^ 4` for `m ≥ 1`. -/
lemma three_fourths_pow_le_poly {m : ℕ} (hm : 1 ≤ m) :
    ((3 : ℝ) / 4) ^ m ≤ 6144 / (m : ℝ) ^ 4 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : ((3 : ℝ) / 4) ≤ Real.exp (-(1 : ℝ) / 4) := by
    have := Real.add_one_le_exp (-(1 : ℝ) / 4); linarith
  have h2 : ((3 : ℝ) / 4) ^ m ≤ Real.exp (-(m : ℝ) / 4) := by
    calc
      ((3 : ℝ) / 4) ^ m ≤ (Real.exp (-(1 : ℝ) / 4)) ^ m := pow_le_pow_left₀ (by norm_num) h1 m
      _ = Real.exp ((m : ℝ) * (-(1 : ℝ) / 4)) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (-(m : ℝ) / 4) := by congr 1; ring
  have h3 : ((m : ℝ) / 4) ^ 4 / 24 ≤ Real.exp ((m : ℝ) / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / 4) 5
    have hterm : ((m : ℝ) / 4) ^ 4 / (Nat.factorial 4 : ℝ) ≤
        ∑ i ∈ Finset.range 5, ((m : ℝ) / 4) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => ((m : ℝ) / 4) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (Finset.mem_range.mpr (by decide))
    have h4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    rw [h4] at hterm
    exact hterm.trans hsum
  have h4 : Real.exp (-(m : ℝ) / 4) ≤ 6144 / (m : ℝ) ^ 4 := by
    rw [show -(m : ℝ) / 4 = -((m : ℝ) / 4) by ring, Real.exp_neg]
    have hpos : (0 : ℝ) < ((m : ℝ) / 4) ^ 4 / 24 := by positivity
    calc
      (Real.exp ((m : ℝ) / 4))⁻¹ ≤ (((m : ℝ) / 4) ^ 4 / 24)⁻¹ := inv_anti₀ hpos h3
      _ = 6144 / (m : ℝ) ^ 4 := by field_simp [hm_pos.ne']; ring
  exact h2.trans h4

/-- Lower bound `12 * n^(2/3) * log n ≤ outerL0 n` for all `n ≥ 2 ^ 36`. -/
theorem outerL0_lower_bound {n : ℕ} (hn36 : 2 ^ 36 ≤ n) :
    12 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) ≤ (outerL0 n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn36)
  obtain ⟨hk3, _, _, _, hlogn18⟩ := outerK_props hn36
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hlog2_pos : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) one_half_le_log_two
  set k := outerK n
  have h2k_ge8 : 8 ≤ 2 ^ k := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk3)
  have hm_pos : (0 : ℝ) < ((2 ^ k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 ^ k - 1 by omega)
  have hle_floor : (k : ℝ) ≤ Real.log ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) / Real.log 2 := by
    have hratio_ge1 : 1 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) := by
      rw [one_le_div hlogn_pos]
      have hlog6 := log_le_six_rpow_one_sixth hn_pos
      have hn16 : (6 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
        have h1 : (6 : ℝ) ^ (6 : ℕ) ≤ (n : ℝ) := by
          have hnat : 6 ^ 6 ≤ 2 ^ 36 := by norm_num
          exact_mod_cast (le_trans hnat hn36)
        have hpow := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 6)
        rw [← Real.rpow_natCast (6 : ℝ) 6, ← Real.rpow_mul (by norm_num)] at hpow
        norm_num at hpow; linarith
      have hprod : (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 6) = (n : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      have h6_le : 6 * (n : ℝ) ^ ((1 : ℝ) / 6) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 6) :=
        mul_le_mul_of_nonneg_right hn16 (Real.rpow_nonneg hn_pos.le _)
      linarith
    exact Nat.floor_le (div_nonneg (Real.log_nonneg hratio_ge1) hlog2_pos.le)
  have h2k_le : ((2 ^ k - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) := by
    have hmul : (k : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) :=
      (le_div_iff₀ hlog2_pos).mp hle_floor
    rw [← Real.log_pow] at hmul
    have h2k_le' : (2 : ℝ) ^ k ≤ (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp hmul
    have hsub : ((2 ^ k - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      have : 2 ^ k - 1 ≤ 2 ^ k := Nat.sub_le _ _
      exact_mod_cast this
    linarith
  have hdiv_ge : 12 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) ≤
      12 * (n : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have hprod : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    calc
      12 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) * ((2 ^ k - 1 : ℕ) : ℝ)
          ≤ 12 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) *
              ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h2k_le (by positivity)
      _ = 12 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
            field_simp [hlogn_pos.ne']
      _ = 12 * (n : ℝ) := by rw [hprod]
  exact hdiv_ge.trans (Nat.le_ceil _)

/-- Parameter inequalities for general `(A₀, B₀, S, J)` holding for all sufficiently large `n`. -/
theorem genParams_eventually (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ S : K[X]) (J : ℕ) :
    let c_ceil : ℕ := S.natDegree + J + (A₀.natDegree + 1) / 2
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let m := n - S.natDegree - J
      let N := 2 * n + A₀.natDegree
      let W := genW n
      let D_max := 2 * W + c_ceil
      let Z := innerZ m
      let R0 := innerR0 m
      let Kstar := innerKstar K m
      2 ^ 36 ≤ n ∧
      (40 : ℝ) ≤ Real.log (n : ℝ) ∧
      2 ≤ m ∧
      n ≤ 2 * m ∧
      S.natDegree + J ≤ n ∧
      B₀.natDegree < N ∧
      S.natDegree < N ∧
      1 ≤ W ∧
      (W : ℝ) ≤ 100 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) ∧
      c_ceil ≤ W ∧
      S.natDegree + A₀.natDegree + 1 ≤ outerL0 n ∧
      1 ≤ Kstar ∧
      (m : ℝ) ^ (50 : ℕ) ≤ (Fintype.card K : ℝ) ^ Kstar ∧
      (Kstar : ℝ) ≤ 101 * Real.log (m : ℝ) ∧
      1 ≤ Z ∧
      S.natDegree ≤ Z ∧
      4 * W + 2 * R0 < Z ∧
      D_max + Kstar ≤ Z ∧
      D_max + 3 * Z ≤ m / 10 ^ 6 ∧
      3 * Z ≤ m / 1000 ∧
      3 * W ≤ R0 ∧
      2 * Z ≤ m - 2 * Kstar ∧
      D_max ≤ m ∧
      (m : ℝ) / (3 * 10 ^ 8 : ℝ) ≤ (R0 : ℝ) + 1 ∧
      (m : ℝ) ^ (12 : ℕ) ≤ (Fintype.card K : ℝ) ^ ((m : ℝ) / 500) ∧
      Kstar + c_ceil < W := by
  intro c_ceil
  obtain ⟨N_in, h_in⟩ := innerParams_eventually K
  set shift : ℕ := S.natDegree + J
  set M_const : ℕ := c_ceil + S.natDegree + A₀.natDegree + 10
  set N_big : ℕ := max (max (2 * N_in + 2 * shift + 2 ^ 37) (B₀.natDegree + M_const ^ 2 + 100))
    ((6 * 10 ^ 12 : ℕ) ^ 6 + 10 ^ 12 * M_const)
  refine ⟨N_big, fun n hn => ?_⟩
  have h1 : 2 * N_in + 2 * shift + 2 ^ 37 ≤ n :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have h2 : B₀.natDegree + M_const ^ 2 + 100 ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have h3 : (6 * 10 ^ 12 : ℕ) ^ 6 + 10 ^ 12 * M_const ≤ n :=
    le_trans (le_max_right _ _) hn
  set m := n - S.natDegree - J
  set N := 2 * n + A₀.natDegree
  set W := genW n
  set D_max := 2 * W + c_ceil
  set Z := innerZ m
  set R0 := innerR0 m
  set Kstar := innerKstar K m
  have hm_ge_Nin : N_in ≤ m := by omega
  have hn_ge_Nin : N_in ≤ n := by omega
  have hm_ge_half : n ≤ 2 * m := by omega
  have hpm := h_in m hm_ge_Nin
  have hpn := h_in n hn_ge_Nin
  obtain ⟨hn36, hlog40, hWn1, hWn_up, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hpn
  obtain ⟨hm36, _, _, _, hKm1, hKmpow, hKm_up, hZm1, _, _, _, h3Zm1000, _, h2ZmK, _, hR0m_real, hpow12m, _⟩ := hpm
  have hW_up : (W : ℝ) ≤ 100 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) := by
    have : (W : ℝ) = 2 * (innerW n : ℝ) := by unfold W genW innerW; push_cast; ring
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_tiny : (W : ℝ) ≤ (n : ℝ) / (10 ^ 10 : ℝ) := by
    have hlog := log_le_six_rpow_one_sixth hn_pos
    have hW56 : (W : ℝ) ≤ 600 * (n : ℝ) ^ ((5 : ℝ) / 6) := by
      have hprod : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6) = (n : ℝ) ^ ((5 : ℝ) / 6) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc
        (W : ℝ) ≤ 100 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) := hW_up
        _ ≤ 100 * (n : ℝ) ^ ((2 : ℝ) / 3) * (6 * (n : ℝ) ^ ((1 : ℝ) / 6)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = 600 * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6)) := by ring
        _ = 600 * (n : ℝ) ^ ((5 : ℝ) / 6) := by rw [hprod]
    have hn16 : (6 * 10 ^ 12 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 6) := by
      have hnat : (6 * 10 ^ 12 : ℕ) ^ 6 ≤ n := by omega
      have hreal : ((6 * 10 ^ 12 : ℝ)) ^ (6 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hnat
      have hpow := Real.rpow_le_rpow (by positivity) hreal (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast (6 * 10 ^ 12 : ℝ) 6, ← Real.rpow_mul (by positivity)] at hpow
      norm_num at hpow
      linarith
    have h56_16 : (n : ℝ) ^ ((5 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 6) = (n : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [le_div_iff₀ (by positivity)]
    have h56_pos : (0 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 6) := by positivity
    calc
      (W : ℝ) * (10 ^ 10 : ℝ) ≤ 600 * (n : ℝ) ^ ((5 : ℝ) / 6) * (10 ^ 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hW56 (by positivity)
      _ = (n : ℝ) ^ ((5 : ℝ) / 6) * (6 * 10 ^ 12 : ℝ) := by ring
      _ ≤ (n : ℝ) ^ ((5 : ℝ) / 6) * (n : ℝ) ^ ((1 : ℝ) / 6) :=
        mul_le_mul_of_nonneg_left hn16 h56_pos
      _ = (n : ℝ) := h56_16
  have hW_nat_tiny : W ≤ n / 10 ^ 10 := by
    have hmul : (W : ℝ) * (10 ^ 10 : ℝ) ≤ (n : ℝ) := (le_div_iff₀ (by positivity)).mp hW_tiny
    have hnat : W * 10 ^ 10 ≤ n := by exact_mod_cast hmul
    exact Nat.le_div_iff_mul_le (by positivity) |>.mpr hnat
  have hL0_lo : 12 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) ≤ (outerL0 n : ℝ) :=
    outerL0_lower_bound hn36
  have hL0_big : M_const ≤ outerL0 n := by
    have hM2 : (M_const : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) := by exact_mod_cast (show M_const ^ 2 ≤ n by omega)
    have hM_le_half : (M_const : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 2) := by
      have hpow := Real.rpow_le_rpow (by positivity) hM2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast (M_const : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg M_const)] at hpow
      norm_num at hpow
      exact hpow
    have hhalf_le : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
    have hM_le_L0 : (M_const : ℝ) ≤ (outerL0 n : ℝ) := by
      have h1' : (1 : ℝ) ≤ 12 * Real.log (n : ℝ) := by linarith
      have h2' : (n : ℝ) ^ ((2 : ℝ) / 3) * 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * (12 * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h1' (Real.rpow_nonneg hn_pos.le _)
      linarith
    exact_mod_cast hM_le_L0
  have hK_lt_L0 : Kstar < outerL0 n := by
    have hlogm_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast (show m ≤ n by omega))
    have hn23_ge : (100 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have h100 : (100 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) := by
        have hnat : 100 ^ 3 ≤ 2 ^ 36 := by norm_num
        exact_mod_cast (le_trans hnat hn36)
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
        rw [sq]; exact le_mul_of_one_le_right hn_pos.le hn1
      have hpow := Real.rpow_le_rpow (by positivity) (h100.trans hsq) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast (100 : ℝ) 3, ← Real.rpow_natCast (n : ℝ) 2,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hn_pos.le] at hpow
      norm_num at hpow
      linarith
    have hK_r : (Kstar : ℝ) < (outerL0 n : ℝ) := by
      have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith
      have hmul1 : 12 * (100 : ℝ) * Real.log (n : ℝ) ≤ 12 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn23_ge (by norm_num)) hlogn_pos.le
      have hKm_n : (Kstar : ℝ) ≤ 101 * Real.log (n : ℝ) :=
        hKm_up.trans (mul_le_mul_of_nonneg_left hlogm_le (by norm_num))
      linarith
    exact_mod_cast hK_r
  have hK_le_Z : Kstar ≤ Z := by
    have : W = 2 * outerL0 n := rfl
    have : Z = m / 10 ^ 7 := rfl
    omega
  have hW_pos : 1 ≤ W := by unfold W genW; unfold innerW at hWn1; omega
  have hZ_def : Z = m / 10 ^ 7 := rfl
  have hR0_def : R0 = Z / 20 := rfl
  have hW_def : W = 2 * outerL0 n := rfl
  have hD_def : D_max = 2 * W + c_ceil := rfl
  refine ⟨hn36, hlog40, by omega, hm_ge_half, by omega, by omega, by omega, hW_pos, hW_up,
    by omega, by omega, hKm1, hKmpow, hKm_up, hZm1, by omega, by omega, by omega, by omega,
    h3Zm1000, by omega, by omega, by omega, hR0m_real, hpow12m, by omega⟩

/-- **Unsigned main term bound (`gen_unsigned_main_term_error`)**:
In the 3-term split `[A] + [B] + [C]`, the class average of `[A] = ∑_{j=0}^m (N/2 - j) * B_j(Y)`
converges exponentially fast to `localSieveFactor K S = H_S`, with error `≤ C_main / n`. -/
theorem gen_unsigned_main_term_error {A₀ B₀ S : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0) (hSmon : S.Monic)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S) (J : ℕ) :
    ∃ C_main : ℝ, 0 < C_main ∧ ∃ N_main : ℕ, ∀ n : ℕ, N_main ≤ n →
      ∀ γ : K, γ ≠ 0 → ∀ f₀ ∈ polyBox K γ n, IsCoprime (A₀ * f₀ ^ 2 + B₀) S →
      let m := n - S.natDegree - J
      let N := 2 * n + A₀.natDegree
      |finAvg (polyClass K S f₀ m)
          (fun F => ∑ j ∈ Finset.range (m + 1), ((N : ℝ) / 2 - (j : ℝ)) * (CP20.Divisor.B (A₀ * F ^ 2 + B₀) j : ℝ)) -
        localSieveFactor K S| ≤ C_main / (n : ℝ) := by
  obtain ⟨_, ⟨D, hDpos, hD⟩, ⟨E, hEpos, hE⟩⟩ := uCoeff_bounds (K := K) hSmon.ne_zero
  obtain ⟨N₀, hparams⟩ := genParams_eventually K A₀ B₀ S J
  set C_main : ℝ := 6144 * 16 * (2 * D * (2 + (A₀.natDegree : ℝ)) + 2 * E)
  refine ⟨C_main, by positivity, N₀, fun n hn γ hγ f₀ hf₀ hadm => ?_⟩
  obtain ⟨_, _, hm2, hm_half, hSJ_n, hdegB, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hparams n hn
  set m := n - S.natDegree - J
  set N := 2 * n + A₀.natDegree
  have hSm : S.natDegree + m ≤ n := by omega
  -- Swap `finAvg` and `∑ j ∈ range (m + 1)` and apply `finAvg_polyClass_B_eq`!
  have havg_eq :
      finAvg (polyClass K S f₀ m)
        (fun F => ∑ j ∈ Finset.range (m + 1), ((N : ℝ) / 2 - (j : ℝ)) * (CP20.Divisor.B (A₀ * F ^ 2 + B₀) j : ℝ)) =
      ((N : ℝ) / 2) * (∑ j ∈ Finset.range (m + 1), uCoeff K S j) -
      (∑ j ∈ Finset.range (m + 1), (j : ℝ) * uCoeff K S j) := by
    unfold finAvg
    rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        (∑ F ∈ polyClass K S f₀ m, ((N : ℝ) / 2 - (j : ℝ)) * (CP20.Divisor.B (A₀ * F ^ 2 + B₀) j : ℝ)) *
          ((polyClass K S f₀ m).card : ℝ)⁻¹ =
        ((N : ℝ) / 2 - (j : ℝ)) * uCoeff K S j := by
      intro j hj
      have hjm : j ≤ m := by have := Finset.mem_range.mp hj; omega
      rw [← Finset.mul_sum, mul_assoc, ← div_eq_mul_inv]
      have hb := finAvg_polyClass_B_eq hA₀ hW₀ hSmon hS_bad hγ hdegB hSm hjm hf₀ hadm
      unfold finAvg at hb
      rw [hb]
    rw [Finset.sum_congr rfl hterm]
    have hsplit : ∑ j ∈ Finset.range (m + 1), ((N : ℝ) / 2 - (j : ℝ)) * uCoeff K S j =
        (∑ j ∈ Finset.range (m + 1), ((N : ℝ) / 2) * uCoeff K S j) -
        (∑ j ∈ Finset.range (m + 1), (j : ℝ) * uCoeff K S j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, ← Finset.mul_sum]
  dsimp only
  rw [havg_eq]
  have hrew :
      ((N : ℝ) / 2) * (∑ j ∈ Finset.range (m + 1), uCoeff K S j) -
        (∑ j ∈ Finset.range (m + 1), (j : ℝ) * uCoeff K S j) - localSieveFactor K S =
      ((N : ℝ) / 2) * (∑ j ∈ Finset.range (m + 1), uCoeff K S j) -
        ((∑ j ∈ Finset.range (m + 1), (j : ℝ) * uCoeff K S j) + localSieveFactor K S) := by ring
  rw [hrew]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)]
  have h1 := mul_le_mul_of_nonneg_left (hD m) (by positivity : (0 : ℝ) ≤ (N : ℝ) / 2)
  have h2 := hE m
  have hpow := three_fourths_pow_le_poly (by omega : 1 ≤ m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hN_le : (N : ℝ) / 2 ≤ (2 + (A₀.natDegree : ℝ)) * (n : ℝ) := by
    have : (N : ℝ) = 2 * (n : ℝ) + (A₀.natDegree : ℝ) := by dsimp only [N]; push_cast; ring
    nlinarith
  have hm1_le : (m : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
    linarith
  have hm4_ge : (n : ℝ) ^ 4 / 16 ≤ (m : ℝ) ^ 4 := by
    have : (n : ℝ) / 2 ≤ (m : ℝ) := by
      have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm_half
      linarith
    have h4 := pow_le_pow_left₀ (by positivity) this 4
    have hpow2 : ((n : ℝ) / 2) ^ 4 = (n : ℝ) ^ 4 / 16 := by ring
    linarith
  have hC_main_pos : 0 < C_main := by dsimp only [C_main]; positivity
  have hinv_m4 : 6144 / (m : ℝ) ^ 4 ≤ 6144 * 16 / (n : ℝ) ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [hm4_ge]
  have h34_le : ((3 : ℝ) / 4) ^ m ≤ 6144 * 16 / (n : ℝ) ^ 4 := hpow.trans hinv_m4
  have hcoeff_bd :
      ((N : ℝ) / 2) * (D * ((3 : ℝ) / 4) ^ m) + E * ((m : ℝ) + 1) * ((3 : ℝ) / 4) ^ m ≤
        C_main / (n : ℝ) := by
    have hfac :
        ((N : ℝ) / 2) * (D * ((3 : ℝ) / 4) ^ m) + E * ((m : ℝ) + 1) * ((3 : ℝ) / 4) ^ m =
        (((N : ℝ) / 2) * D + E * ((m : ℝ) + 1)) * ((3 : ℝ) / 4) ^ m := by ring
    rw [hfac]
    have hlin : ((N : ℝ) / 2) * D + E * ((m : ℝ) + 1) ≤
        (2 * D * (2 + (A₀.natDegree : ℝ)) + 2 * E) * (n : ℝ) := by
      have h1' : ((N : ℝ) / 2) * D ≤ D * (2 + (A₀.natDegree : ℝ)) * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_right hN_le hDpos.le; linarith
      have h2' : E * ((m : ℝ) + 1) ≤ 2 * E * (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hm1_le hEpos.le; linarith
      have hnn : 0 ≤ D * (2 + (A₀.natDegree : ℝ)) * (n : ℝ) := by positivity
      linarith
    have hmul := mul_le_mul hlin h34_le (by positivity) (by positivity)
    have hn_le_n3 : (n : ℝ) / (n : ℝ) ^ 4 ≤ 1 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      have hn2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn_ge1 (by decide)
      nlinarith [hn2]
    calc
      (((N : ℝ) / 2) * D + E * ((m : ℝ) + 1)) * ((3 : ℝ) / 4) ^ m
          ≤ ((2 * D * (2 + (A₀.natDegree : ℝ)) + 2 * E) * (n : ℝ)) * (6144 * 16 / (n : ℝ) ^ 4) := hmul
      _ = C_main * ((n : ℝ) / (n : ℝ) ^ 4) := by dsimp only [C_main]; ring
      _ ≤ C_main * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hn_le_n3 hC_main_pos.le
      _ = C_main / (n : ℝ) := by ring
  linarith

/-- **Signed outer term bound (`gen_signed_outer_error`)**:
From `hOuter`, the class average of Term `[C] = ∑_{j < (N+1)/2} ((N/2 - j) - g W (N/2 - j)) * μ(Y) * B_j(Y)`
is `O(1 / n)` uniformly over all admissible classes. -/
theorem gen_signed_outer_error {A₀ B₀ S : K[X]} {J : ℕ}
    {C_out c_out : ℝ} (hCout : 0 < C_out) (hcout : 0 < c_out) {N_out : ℕ}
    (hdecay : ∀ n : ℕ, N_out ≤ n → ∀ γ : K, γ ≠ 0 →
      ∀ f₀ ∈ polyBox K γ n, IsCoprime (A₀ * f₀ ^ 2 + B₀) S →
      let m := n - S.natDegree - J
      ∀ d : ℕ, outerL0 n + S.natDegree ≤ d → d ≤ n →
        |genOuterCoeff K A₀ B₀ S f₀ m (n - d)| ≤
          C_out * Real.exp (-c_out * (Real.log (n : ℝ)) ^ 2)) :
    ∃ C_so : ℝ, 0 < C_so ∧ ∃ N_so : ℕ, ∀ n : ℕ, N_so ≤ n →
      ∀ γ : K, γ ≠ 0 → ∀ f₀ ∈ polyBox K γ n, IsCoprime (A₀ * f₀ ^ 2 + B₀) S →
      let m := n - S.natDegree - J
      let N := 2 * n + A₀.natDegree
      let W := genW n
      |finAvg (polyClass K S f₀ m) (fun F =>
        ∑ j ∈ Finset.range ((N + 1) / 2),
          (((N : ℝ) / 2 - (j : ℝ)) - g (W : ℝ) ((N : ℝ) / 2 - (j : ℝ))) *
            ((CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ) * (CP20.Divisor.B (A₀ * F ^ 2 + B₀) j : ℝ)))| ≤
        C_so / (n : ℝ) := by
  obtain ⟨N₀, hparams⟩ := genParams_eventually K A₀ B₀ S J
  -- Choose `N_so` large enough that `c_out * log n ≥ 3` (so `exp(-c_out * (log n)^2) ≤ 1 / n^3`).
  set N_exp : ℕ := Nat.ceil (Real.exp (3 / c_out)) + 2
  set N_so : ℕ := max (max N_out N₀) N_exp
  set C_so : ℝ := C_out * (4 + 2 * (A₀.natDegree : ℝ)) ^ 2
  refine ⟨C_so, by positivity, N_so, fun n hn γ hγ f₀ hf₀ hadm => ?_⟩
  have hn_out : N_out ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_exp : N_exp ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hn36, hlog40, _, _, _, _, _, hW1, _, _, hL0_big, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    hparams n hn0
  set m := n - S.natDegree - J
  set N := 2 * n + A₀.natDegree
  set W := genW n
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Swap `finAvg` and `∑ j ∈ range ((N + 1) / 2)`
  have hswap :
      finAvg (polyClass K S f₀ m) (fun F =>
        ∑ j ∈ Finset.range ((N + 1) / 2),
          (((N : ℝ) / 2 - (j : ℝ)) - g (W : ℝ) ((N : ℝ) / 2 - (j : ℝ))) *
            ((CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ) * (CP20.Divisor.B (A₀ * F ^ 2 + B₀) j : ℝ))) =
      ∑ j ∈ Finset.range ((N + 1) / 2),
        (((N : ℝ) / 2 - (j : ℝ)) - g (W : ℝ) ((N : ℝ) / 2 - (j : ℝ))) *
          genOuterCoeff K A₀ B₀ S f₀ m j := by
    unfold finAvg genOuterCoeff
    rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, mul_assoc, ← div_eq_mul_inv]
    rfl
  dsimp only
  rw [hswap]
  have hexp_le : Real.exp (-c_out * (Real.log (n : ℝ)) ^ 2) ≤ ((n : ℝ) ^ 3)⁻¹ := by
    have hlog_ge : 3 / c_out ≤ Real.log (n : ℝ) := by
      have h1 : Real.exp (3 / c_out) ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (show Nat.ceil (Real.exp (3 / c_out)) ≤ n by omega))
      have h2 := Real.log_le_log (Real.exp_pos _) h1
      rwa [Real.log_exp] at h2
    have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
    have hmul : ((3 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ c_out * (Real.log (n : ℝ)) ^ 2 := by
      have h3 : 3 ≤ c_out * Real.log (n : ℝ) := (div_le_iff₀ hcout).mp hlog_ge |>.trans_eq (mul_comm _ _)
      push_cast; nlinarith
    have h2 : Real.exp (-c_out * (Real.log (n : ℝ)) ^ 2) ≤
        Real.exp (-(((3 : ℕ) : ℝ) * Real.log (n : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)] at h2
    exact h2
  have hterm : ∀ j ∈ Finset.range ((N + 1) / 2),
      |(((N : ℝ) / 2 - (j : ℝ)) - g (W : ℝ) ((N : ℝ) / 2 - (j : ℝ))) *
          genOuterCoeff K A₀ B₀ S f₀ m j| ≤
        (4 + 2 * (A₀.natDegree : ℝ)) * (n : ℝ) * (C_out * ((n : ℝ) ^ 3)⁻¹) := by
    intro j hj
    rw [abs_mul]
    by_cases hleW : (N : ℝ) / 2 - (j : ℝ) ≤ (W : ℝ)
    · have hnn : 0 ≤ (N : ℝ) / 2 - (j : ℝ) := by
        have : j < (N + 1) / 2 := Finset.mem_range.mp hj
        have : 2 * j ≤ N := by omega
        have hcast : 2 * (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
        linarith
      have hself : g (W : ℝ) ((N : ℝ) / 2 - (j : ℝ)) = (N : ℝ) / 2 - (j : ℝ) :=
        g_eq_self hW_pos (by rwa [abs_of_nonneg hnn])
      rw [hself, sub_self, abs_zero, zero_mul]
      positivity
    · -- `(N : ℝ) / 2 - j > W = 2 * outerL0 n`, so `j + outerL0 n + S.natDegree ≤ n`!
      have hj_lt : (j : ℝ) < (N : ℝ) / 2 - (W : ℝ) := by linarith
      have hj_nat : j + outerL0 n + S.natDegree ≤ n := by
        have hW_eq : (W : ℝ) = 2 * (outerL0 n : ℝ) := by unfold W genW; push_cast; ring
        have hN_eq : (N : ℝ) = 2 * (n : ℝ) + (A₀.natDegree : ℝ) := by dsimp only [N]; push_cast; ring
        have hL0_r : (S.natDegree : ℝ) + (A₀.natDegree : ℝ) + 1 ≤ (outerL0 n : ℝ) := by
          exact_mod_cast hL0_big
        have hj_r : (j : ℝ) + (outerL0 n : ℝ) + (S.natDegree : ℝ) ≤ (n : ℝ) := by linarith
        exact_mod_cast hj_r
      have hd_lo : outerL0 n + S.natDegree ≤ n - j := by omega
      have hd_hi : n - j ≤ n := Nat.sub_le n j
      have hdec := hdecay n hn_out γ hγ f₀ hf₀ hadm (n - j) hd_lo hd_hi
      rw [Nat.sub_sub_self (by omega : j ≤ n)] at hdec
      have ha_bd : |genOuterCoeff K A₀ B₀ S f₀ m j| ≤ C_out * ((n : ℝ) ^ 3)⁻¹ :=
        hdec.trans (mul_le_mul_of_nonneg_left hexp_le hCout.le)
      have hwt_bd : |((N : ℝ) / 2 - (j : ℝ)) - g (W : ℝ) ((N : ℝ) / 2 - (j : ℝ))| ≤
          (4 + 2 * (A₀.natDegree : ℝ)) * (n : ℝ) := by
        have h1 := abs_sub ((N : ℝ) / 2 - (j : ℝ)) (g (W : ℝ) ((N : ℝ) / 2 - (j : ℝ)))
        have h2 : |(N : ℝ) / 2 - (j : ℝ)| ≤ (N : ℝ) / 2 := by
          have hnn : 0 ≤ (N : ℝ) / 2 - (j : ℝ) := by linarith
          rw [abs_of_nonneg hnn]; linarith [Nat.cast_nonneg (α := ℝ) j]
        have h3 : |g (W : ℝ) ((N : ℝ) / 2 - (j : ℝ))| ≤ 2 * (W : ℝ) := abs_g_le hW_pos _
        have h4 : 2 * (W : ℝ) ≤ (N : ℝ) := by
          have : 2 * (W : ℝ) ≤ (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
          exact this
        have hN_r : (N : ℝ) ≤ (2 + (A₀.natDegree : ℝ)) * (n : ℝ) := by
          have h1' : (N : ℝ) = 2 * (n : ℝ) + (A₀.natDegree : ℝ) := by dsimp only [N]; push_cast; ring
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
          nlinarith
        linarith
      exact mul_le_mul hwt_bd ha_bd (abs_nonneg _) (by positivity)
  have hcard_le : (((N + 1) / 2 : ℕ) : ℝ) ≤ (4 + 2 * (A₀.natDegree : ℝ)) * (n : ℝ) := by
    have h1 : (N + 1) / 2 ≤ N + 1 := Nat.div_le_self _ _
    have h1' : (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast h1
    have hN_eq : (N : ℝ) = 2 * (n : ℝ) + (A₀.natDegree : ℝ) := by dsimp only [N]; push_cast; ring
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith
  calc
    |∑ j ∈ Finset.range ((N + 1) / 2), _|
        ≤ ∑ j ∈ Finset.range ((N + 1) / 2), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range ((N + 1) / 2),
          (4 + 2 * (A₀.natDegree : ℝ)) * (n : ℝ) * (C_out * ((n : ℝ) ^ 3)⁻¹) :=
          Finset.sum_le_sum hterm
    _ = (((N + 1) / 2 : ℕ) : ℝ) * ((4 + 2 * (A₀.natDegree : ℝ)) * (n : ℝ) * (C_out * ((n : ℝ) ^ 3)⁻¹)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ((4 + 2 * (A₀.natDegree : ℝ)) * (n : ℝ)) *
          ((4 + 2 * (A₀.natDegree : ℝ)) * (n : ℝ) * (C_out * ((n : ℝ) ^ 3)⁻¹)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = C_so / (n : ℝ) := by
          dsimp only [C_so]; field_simp [hn_pos.ne']

/-- **Equation (3) & Equation (16) on an admissible class (`gen_inner_coeff_eq_sum_indicator` &
`gen_inner_coeff_eq16`)**:
For `1 ≤ d`,
`finAvg cls (B_{m + d}(Y)) = (1 / q^m) * ∑_{L ∈ sqfMonicsCoprime K S (m + d)} μ(L) * classIndicatorI L
  = (1 / q^(m + d)) * ∑_{L ∈ sqfMonicsCoprime K S (m + d)} μ(L) * (q^d * classIndicatorI L - 1)
    + uCoeff K S (m + d)`. -/
theorem gen_inner_coeff_eq16 {A₀ B₀ S f₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0) (hSmon : S.Monic)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    {γ : K} (hγ : γ ≠ 0) {n m d : ℕ} (hd1 : 1 ≤ d)
    (hdegB : B₀.natDegree < 2 * n + A₀.natDegree) (hSm : S.natDegree + m ≤ n)
    (hf₀ : f₀ ∈ polyBox K γ n) (hadm : IsCoprime (A₀ * f₀ ^ 2 + B₀) S) :
    finAvg (polyClass K S f₀ m) (fun F => (CP20.Divisor.B (A₀ * F ^ 2 + B₀) (m + d) : ℝ)) =
      (1 / (Fintype.card K : ℝ) ^ (m + d)) *
        ∑ L ∈ sqfMonicsCoprime K S (m + d),
          (CP20.mobius L : ℝ) *
            ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1) +
      uCoeff K S (m + d) := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  -- First express `finAvg cls (B_{m+d}(Y))` via `classIndicatorI`!
  have hsum_int :
      ∑ F ∈ polyClass K S f₀ m, CP20.Divisor.B (A₀ * F ^ 2 + B₀) (m + d) =
        ∑ L ∈ sqfMonicsCoprime K S (m + d),
          CP20.mobius L * classIndicatorI K A₀ B₀ S f₀ m L := by
    calc
      ∑ F ∈ polyClass K S f₀ m, CP20.Divisor.B (A₀ * F ^ 2 + B₀) (m + d)
          = ∑ F ∈ polyClass K S f₀ m, ∑ L ∈ CP20.Divisor.monics K (m + d),
              if L ∣ (A₀ * F ^ 2 + B₀) then CP20.mobius L else 0 := by
            refine Finset.sum_congr rfl fun F hF => ?_
            have hFbox := polyClass_subset_polyBox hSmon hf₀ hSm hF
            exact B_eq_sum_monics (generalQuad_props hA₀ hγ hdegB hFbox).2.2 (m + d)
      _ = ∑ L ∈ CP20.Divisor.monics K (m + d), ∑ F ∈ polyClass K S f₀ m,
            if L ∣ (A₀ * F ^ 2 + B₀) then CP20.mobius L else 0 := Finset.sum_comm
      _ = ∑ L ∈ sqfMonicsCoprime K S (m + d),
            CP20.mobius L * classIndicatorI K A₀ B₀ S f₀ m L := by
            have hfilt : sqfMonicsCoprime K S (m + d) =
                (CP20.Divisor.monics K (m + d)).filter (fun L => Squarefree L ∧ IsCoprime L S) := by
              ext L; simp only [sqfMonicsCoprime, sqfMonics, Finset.mem_filter]; tauto
            rw [hfilt, Finset.sum_filter]
            refine Finset.sum_congr rfl fun L hL => ?_
            obtain ⟨hLm, hLd⟩ := CP20.Divisor.mem_monics.mp hL
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            by_cases hcond : Squarefree L ∧ IsCoprime L S
            · rw [ite_eq_left hcond]
              have hcopA := isCoprime_A₀_of_isCoprime_S hA₀ hW₀ hS_bad hcond.2
              rw [card_polyClass_large_divisor_int hSmon.ne_zero hd1 hLm hcond.1 hcopA hcond.2 hLd, mul_comm]
            · rw [ite_eq_right hcond]
              by_cases hsq : Squarefree L
              · have hnotS : ¬ IsCoprime L S := fun h => hcond ⟨hsq, h⟩
                have hzero : ((polyClass K S f₀ m).filter (fun F => L ∣ (A₀ * F ^ 2 + B₀))).card = 0 := by
                  refine Finset.card_eq_zero.mpr ?_
                  ext F
                  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                  intro hF hLF
                  obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hF
                  have hcopY := isCoprime_quad_of_mem_polyClass (T := T) hadm
                  obtain ⟨Q, hQ⟩ := hLF
                  rw [hQ] at hcopY
                  exact hnotS hcopY.of_mul_left_left
                rw [hzero, Nat.cast_zero, zero_mul]
              · rw [CP20.mobius_of_not_squarefree hsq, mul_zero]
  have hsum_r :
      ∑ F ∈ polyClass K S f₀ m, (CP20.Divisor.B (A₀ * F ^ 2 + B₀) (m + d) : ℝ) =
        ∑ L ∈ sqfMonicsCoprime K S (m + d),
          (CP20.mobius L : ℝ) * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) hsum_int
    push_cast at h; exact h
  unfold finAvg uCoeff
  rw [card_polyClass hSmon.ne_zero m, Nat.cast_pow, hsum_r]
  have hsplit :
      ∑ L ∈ sqfMonicsCoprime K S (m + d),
        (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1) =
      (Fintype.card K : ℝ) ^ d *
        (∑ L ∈ sqfMonicsCoprime K S (m + d),
          (CP20.mobius L : ℝ) * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ)) -
      (∑ L ∈ sqfMonicsCoprime K S (m + d), (CP20.mobius L : ℝ)) := by
    have h1 :
        ∑ L ∈ sqfMonicsCoprime K S (m + d),
          (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1) =
        (∑ L ∈ sqfMonicsCoprime K S (m + d),
          (Fintype.card K : ℝ) ^ d * ((CP20.mobius L : ℝ) * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ))) -
        (∑ L ∈ sqfMonicsCoprime K S (m + d), (CP20.mobius L : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun L _ => by ring
    rw [h1, ← Finset.mul_sum]
  rw [hsplit, pow_add]
  have hqm : (Fintype.card K : ℝ) ^ m ≠ 0 := (pow_pos hq_pos _).ne'
  have hqd : (Fintype.card K : ℝ) ^ d ≠ 0 := (pow_pos hq_pos _).ne'
  field_simp [hqm, hqd]
  ring

end GeneralStepsAB

/-! ### Section 3 (Step C): Prefix Splitting on `sqfMonicsCoprime` & Equation (17) (`CP20-Q4 §§6, 10`) -/

section GeneralStepC

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- Prefix subset of `sqfMonicsCoprime K S (m + d)`: those `L` coprime to `S` whose `Z`-smooth
part has degree `≥ d + K_*`. -/
def prefixSqfCoprime (K : Type) [Field K] [Fintype K] (S : K[X]) (Z Kstar m d : ℕ) : Finset K[X] :=
  (sqfMonicsCoprime K S (m + d)).filter (fun L => d + Kstar ≤ (smallPart Z L).natDegree)

/-- Remainder subset of `sqfMonicsCoprime K S (m + d)`: those `L` coprime to `S` whose `Z`-smooth
part has degree `< d + K_*`. -/
def remSqfCoprime (K : Type) [Field K] [Fintype K] (S : K[X]) (Z Kstar m d : ℕ) : Finset K[X] :=
  (sqfMonicsCoprime K S (m + d)).filter (fun L => (smallPart Z L).natDegree < d + Kstar)

/-- General separated bilinear bound on `sqfMonicsCoprime K S r` and `fGen A₀ B₀ S f₀`
(`CP20-Q4 §§6, 10`, eq. (17) per separated sum). -/
theorem gen_separated_bilinear_bound
    {A₀ B₀ S f₀ : K[X]} {C₅ : ℝ} (hC₅ : 0 < C₅) {m d r : ℕ}
    (hd1 : 1 ≤ d) (hdr : d ≤ r) (hrm : r ≤ m + d)
    (hcorr : ∀ A A' : K[X], A ∈ sqfMonicsCoprime K S r → A' ∈ sqfMonicsCoprime K S r →
      ∀ h h' : K[X], h ∈ lowDegPoly K d → h' ∈ lowDegPoly K d →
      h ≠ 0 → h' ≠ 0 → h * A' ≠ h' * A →
      |(1 / (Fintype.card K : ℝ) ^ (m + d - r)) *
        ∑ B ∈ CP20.Divisor.monics K (m + d - r),
          fGen A₀ B₀ S f₀ A h B * fGen A₀ B₀ S f₀ A' h' B| ≤
        C₅ * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 100))
    (α β c : K[X] → ℂ)
    (hα : ∀ A ∈ sqfMonicsCoprime K S r, ‖α A‖ ≤ 1)
    (hβ : ∀ B ∈ CP20.Divisor.monics K (m + d - r), ‖β B‖ ≤ 1)
    (hc : ∀ h ∈ nonzeroDegLT K d, ‖c h‖ ≤ 1) :
    ‖(1 / ((Fintype.card K : ℂ) ^ (m + d))) *
      ∑ B ∈ CP20.Divisor.monics K (m + d - r), β B *
        ∑ A ∈ sqfMonicsCoprime K S r, α A *
          ∑ h ∈ nonzeroDegLT K d, c h * (fGen A₀ B₀ S f₀ A h B : ℂ)‖ ≤
      Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (((d : ℝ) - (r : ℝ)) / 2) +
        Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (m : ℝ) / 200) := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  set q : ℝ := (Fintype.card K : ℝ)
  set M_B := CP20.Divisor.monics K (m + d - r)
  set P_Ah := sqfMonicsCoprime K S r ×ˢ nonzeroDegLT K d
  let z : K[X] → ℂ := fun B =>
    ∑ A ∈ sqfMonicsCoprime K S r, α A * ∑ h ∈ nonzeroDegLT K d, c h * (fGen A₀ B₀ S f₀ A h B : ℂ)
  have hz_eq : ∀ B, z B = ∑ p ∈ P_Ah, (α p.1 * c p.2) * (fGen A₀ B₀ S f₀ p.1 p.2 B : ℂ) := by
    intro B; dsimp only [z, P_Ah]; rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => by ring
  have hstep1 :
      ‖(1 / ((Fintype.card K : ℂ) ^ (m + d))) * ∑ B ∈ M_B, β B * z B‖ ≤
        (1 / q ^ (m + d)) * ∑ B ∈ M_B, ‖z B‖ := by
    rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      ‖∑ B ∈ M_B, β B * z B‖ ≤ ∑ B ∈ M_B, ‖β B * z B‖ := norm_sum_le _ _
      _ ≤ ∑ B ∈ M_B, ‖z B‖ := Finset.sum_le_sum fun B hB => by
            rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hβ B hB)
  have hcs : (∑ B ∈ M_B, ‖z B‖) ^ 2 ≤ q ^ (m + d - r) * ∑ B ∈ M_B, ‖z B‖ ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq M_B (fun _ => (1 : ℝ)) (fun B => ‖z B‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    have hcard : (M_B.card : ℝ) = q ^ (m + d - r) := by
      simp only [M_B, CP20.Divisor.card_monics, Nat.cast_pow, q]
    rwa [hcard] at h1
  have hL2_eq :
      ((∑ B ∈ M_B, ‖z B‖ ^ 2 : ℝ) : ℂ) =
        ∑ p ∈ P_Ah, ∑ p' ∈ P_Ah,
          (α p.1 * c p.2) * starRingEnd ℂ (α p'.1 * c p'.2) *
            ((∑ B ∈ M_B, fGen A₀ B₀ S f₀ p.1 p.2 B * fGen A₀ B₀ S f₀ p'.1 p'.2 B : ℝ) : ℂ) := by
    have hnorm_sq : ∀ B, ((‖z B‖ ^ 2 : ℝ) : ℂ) = z B * starRingEnd ℂ (z B) := fun B => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_sum]
    simp_rw [hnorm_sq, hz_eq]
    have hexp : ∀ B,
        (∑ p ∈ P_Ah, (α p.1 * c p.2) * (fGen A₀ B₀ S f₀ p.1 p.2 B : ℂ)) *
          starRingEnd ℂ (∑ p' ∈ P_Ah, (α p'.1 * c p'.2) * (fGen A₀ B₀ S f₀ p'.1 p'.2 B : ℂ)) =
        ∑ p ∈ P_Ah, ∑ p' ∈ P_Ah,
          (α p.1 * c p.2) * starRingEnd ℂ (α p'.1 * c p'.2) *
            ((fGen A₀ B₀ S f₀ p.1 p.2 B * fGen A₀ B₀ S f₀ p'.1 p'.2 B : ℝ) : ℂ) := by
      intro B; rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p' _ => ?_
      rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]; ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ => ?_
    rw [← Finset.mul_sum, Complex.ofReal_sum]
  have hL2_bound :
      ∑ B ∈ M_B, ‖z B‖ ^ 2 ≤
        ∑ p ∈ P_Ah, ∑ p' ∈ P_Ah, |∑ B ∈ M_B, fGen A₀ B₀ S f₀ p.1 p.2 B * fGen A₀ B₀ S f₀ p'.1 p'.2 B| := by
    have hnn : 0 ≤ ∑ B ∈ M_B, ‖z B‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnorm_eq : ∑ B ∈ M_B, ‖z B‖ ^ 2 = ‖((∑ B ∈ M_B, ‖z B‖ ^ 2 : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [hnorm_eq, hL2_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p' hp' => ?_)
    obtain ⟨hA, hh⟩ := Finset.mem_product.mp hp
    obtain ⟨hA', hh'⟩ := Finset.mem_product.mp hp'
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    have hw1 : ‖α p.1 * c p.2‖ ≤ 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hα _ hA)).trans (hc _ hh)
    have hw2 : ‖α p'.1 * c p'.2‖ ≤ 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hα _ hA')).trans (hc _ hh')
    exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) hw1).trans hw2)
  let diagPred : (K[X] × K[X]) × (K[X] × K[X]) → Prop := fun pp => pp.1.2 * pp.2.1 = pp.2.2 * pp.1.1
  have hsplit :
      ∑ p ∈ P_Ah, ∑ p' ∈ P_Ah, |∑ B ∈ M_B, fGen A₀ B₀ S f₀ p.1 p.2 B * fGen A₀ B₀ S f₀ p'.1 p'.2 B| =
        (∑ pp ∈ (P_Ah ×ˢ P_Ah).filter diagPred,
          |∑ B ∈ M_B, fGen A₀ B₀ S f₀ pp.1.1 pp.1.2 B * fGen A₀ B₀ S f₀ pp.2.1 pp.2.2 B|) +
        (∑ pp ∈ (P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp),
          |∑ B ∈ M_B, fGen A₀ B₀ S f₀ pp.1.1 pp.1.2 B * fGen A₀ B₀ S f₀ pp.2.1 pp.2.2 B|) := by
    rw [← Finset.sum_product']
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hdiag_card : ((P_Ah ×ˢ P_Ah).filter diagPred).card ≤ d * Fintype.card K ^ (r + d) := by
    let φ : (K[X] × K[X]) × (K[X] × K[X]) → K[X] × K[X] × K[X] × K[X] :=
      fun pp => (pp.1.1, pp.1.2, pp.2.1, pp.2.2)
    have hinj : Function.Injective φ := by
      rintro ⟨⟨a1, h1⟩, ⟨a2, h2⟩⟩ ⟨⟨b1, k1⟩, ⟨b2, k2⟩⟩ heq
      simp only [φ, Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl⟩; rfl
    have hsub : ((P_Ah ×ˢ P_Ah).filter diagPred).image φ ⊆ diagQuads K d r := by
      intro x hx
      obtain ⟨⟨⟨A, h⟩, ⟨A', h'⟩⟩, hmem, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hprod, hdp⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
      obtain ⟨hA, hh⟩ := Finset.mem_product.mp hp1
      obtain ⟨hA', hh'⟩ := Finset.mem_product.mp hp2
      obtain ⟨hAm, hAd, _⟩ := mem_sqfMonics.mp (Finset.mem_filter.mp hA).1
      obtain ⟨hA'm, hA'd, _⟩ := mem_sqfMonics.mp (Finset.mem_filter.mp hA').1
      obtain ⟨hh0, hhd⟩ := mem_nonzeroDegLT.mp hh
      obtain ⟨hh'0, hh'd⟩ := mem_nonzeroDegLT.mp hh'
      exact mem_diagQuads.mpr ⟨⟨hAm, hAd⟩, ⟨hh0, hhd⟩, ⟨hA'm, hA'd⟩, ⟨hh'0, hh'd⟩, hdp⟩
    calc
      ((P_Ah ×ˢ P_Ah).filter diagPred).card
          = (((P_Ah ×ˢ P_Ah).filter diagPred).image φ).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (diagQuads K d r).card := Finset.card_le_card hsub
      _ ≤ d * Fintype.card K ^ (r + d) := diagonal_fraction_count_eq17 K hd1 hdr
  have hdiag_bound :
      ∑ pp ∈ (P_Ah ×ˢ P_Ah).filter diagPred,
        |∑ B ∈ M_B, fGen A₀ B₀ S f₀ pp.1.1 pp.1.2 B * fGen A₀ B₀ S f₀ pp.2.1 pp.2.2 B| ≤
        (d : ℝ) * q ^ (r + d) * q ^ (m + d - r) := by
    have hpt : ∀ pp ∈ (P_Ah ×ˢ P_Ah).filter diagPred,
        |∑ B ∈ M_B, fGen A₀ B₀ S f₀ pp.1.1 pp.1.2 B * fGen A₀ B₀ S f₀ pp.2.1 pp.2.2 B| ≤ q ^ (m + d - r) := by
      intro pp _
      calc
        |∑ B ∈ M_B, fGen A₀ B₀ S f₀ pp.1.1 pp.1.2 B * fGen A₀ B₀ S f₀ pp.2.1 pp.2.2 B|
            ≤ ∑ B ∈ M_B, |fGen A₀ B₀ S f₀ pp.1.1 pp.1.2 B * fGen A₀ B₀ S f₀ pp.2.1 pp.2.2 B| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _B ∈ M_B, (1 : ℝ) := Finset.sum_le_sum fun B _ => by
              rw [abs_mul]
              exact (mul_le_of_le_one_left (abs_nonneg _) (abs_fGen_le_one _ _ _ _ _ _ _)).trans
                (abs_fGen_le_one _ _ _ _ _ _ _)
        _ = (M_B.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = q ^ (m + d - r) := by simp only [M_B, CP20.Divisor.card_monics, Nat.cast_pow, q]
    calc
      ∑ pp ∈ (P_Ah ×ˢ P_Ah).filter diagPred, _
          ≤ ∑ _pp ∈ (P_Ah ×ˢ P_Ah).filter diagPred, q ^ (m + d - r) := Finset.sum_le_sum hpt
      _ = (((P_Ah ×ˢ P_Ah).filter diagPred).card : ℝ) * q ^ (m + d - r) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((d * Fintype.card K ^ (r + d) : ℕ) : ℝ) * q ^ (m + d - r) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hdiag_card) (by positivity)
      _ = (d : ℝ) * q ^ (r + d) * q ^ (m + d - r) := by push_cast; rfl
  have hoff_card : (((P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp)).card : ℝ) ≤ q ^ (2 * (r + d)) := by
    have hP_card : P_Ah.card ≤ Fintype.card K ^ (r + d) := by
      have hA_le : (sqfMonicsCoprime K S r).card ≤ Fintype.card K ^ r := by
        calc
          (sqfMonicsCoprime K S r).card ≤ (sqfMonics K r).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ ≤ (CP20.Divisor.monics K r).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = Fintype.card K ^ r := CP20.Divisor.card_monics K r
      have hh_le : (nonzeroDegLT K d).card ≤ Fintype.card K ^ d := by
        calc
          (nonzeroDegLT K d).card ≤ (lowDegPoly K d).card := Finset.card_le_card (nonzeroDegLT_subset_lowDegPoly hd1)
          _ = Fintype.card K ^ d := card_lowDegPoly K d
      rw [Finset.card_product, pow_add]
      exact Nat.mul_le_mul hA_le hh_le
    have htot : ((P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp)).card ≤ Fintype.card K ^ (2 * (r + d)) := by
      calc
        ((P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp)).card
            ≤ (P_Ah ×ˢ P_Ah).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = P_Ah.card * P_Ah.card := Finset.card_product _ _
        _ ≤ Fintype.card K ^ (r + d) * Fintype.card K ^ (r + d) := Nat.mul_le_mul hP_card hP_card
        _ = Fintype.card K ^ (2 * (r + d)) := by rw [← pow_add, two_mul]
    dsimp only [q]; exact_mod_cast htot
  have hoff_bound :
      ∑ pp ∈ (P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp),
        |∑ B ∈ M_B, fGen A₀ B₀ S f₀ pp.1.1 pp.1.2 B * fGen A₀ B₀ S f₀ pp.2.1 pp.2.2 B| ≤
        q ^ (2 * (r + d)) * (q ^ (m + d - r) * (C₅ * q ^ (-(m : ℝ) / 100))) := by
    have hpt : ∀ pp ∈ (P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp),
        |∑ B ∈ M_B, fGen A₀ B₀ S f₀ pp.1.1 pp.1.2 B * fGen A₀ B₀ S f₀ pp.2.1 pp.2.2 B| ≤
          q ^ (m + d - r) * (C₅ * q ^ (-(m : ℝ) / 100)) := by
      intro pp hpp
      obtain ⟨hprod, hnd⟩ := Finset.mem_filter.mp hpp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
      obtain ⟨hA, hh⟩ := Finset.mem_product.mp hp1
      obtain ⟨hA', hh'⟩ := Finset.mem_product.mp hp2
      have hh0 := (mem_nonzeroDegLT.mp hh).1
      have hh'0 := (mem_nonzeroDegLT.mp hh').1
      have hsub := nonzeroDegLT_subset_lowDegPoly (K := K) hd1
      have hc := hcorr pp.1.1 pp.2.1 hA hA' pp.1.2 pp.2.2 (hsub hh) (hsub hh') hh0 hh'0 hnd
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / q ^ (m + d - r))] at hc
      have hmul := mul_le_mul_of_nonneg_left hc (pow_nonneg hq_pos.le (m + d - r))
      rwa [← mul_assoc, mul_one_div_cancel (pow_pos hq_pos _).ne', one_mul] at hmul
    calc
      ∑ pp ∈ (P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp), _
          ≤ ∑ _pp ∈ (P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp),
              q ^ (m + d - r) * (C₅ * q ^ (-(m : ℝ) / 100)) := Finset.sum_le_sum hpt
      _ = (((P_Ah ×ˢ P_Ah).filter (fun pp => ¬ diagPred pp)).card : ℝ) *
            (q ^ (m + d - r) * (C₅ * q ^ (-(m : ℝ) / 100))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ q ^ (2 * (r + d)) * (q ^ (m + d - r) * (C₅ * q ^ (-(m : ℝ) / 100))) :=
            mul_le_mul_of_nonneg_right hoff_card (by positivity)
  set T₁ : ℝ := (d : ℝ) * q ^ (r + d) * (q ^ (m + d - r)) ^ 2 / (q ^ (m + d)) ^ 2
  set T₂ : ℝ := C₅ * q ^ (-(m : ℝ) / 100) * q ^ (2 * (r + d)) * (q ^ (m + d - r)) ^ 2 / (q ^ (m + d)) ^ 2
  have hsq_le : ((1 / q ^ (m + d)) * ∑ B ∈ M_B, ‖z B‖) ^ 2 ≤ T₁ + T₂ := by
    have hL2_tot : ∑ B ∈ M_B, ‖z B‖ ^ 2 ≤
        (d : ℝ) * q ^ (r + d) * q ^ (m + d - r) +
          q ^ (2 * (r + d)) * (q ^ (m + d - r) * (C₅ * q ^ (-(m : ℝ) / 100))) := by
      linarith [hL2_bound, hsplit, hdiag_bound, hoff_bound]
    have hcs2 : (∑ B ∈ M_B, ‖z B‖) ^ 2 ≤
        q ^ (m + d - r) * ((d : ℝ) * q ^ (r + d) * q ^ (m + d - r) +
          q ^ (2 * (r + d)) * (q ^ (m + d - r) * (C₅ * q ^ (-(m : ℝ) / 100)))) :=
      hcs.trans (mul_le_mul_of_nonneg_left hL2_tot (by positivity))
    calc
      ((1 / q ^ (m + d)) * ∑ B ∈ M_B, ‖z B‖) ^ 2
          = (∑ B ∈ M_B, ‖z B‖) ^ 2 / (q ^ (m + d)) ^ 2 := by ring
      _ ≤ (q ^ (m + d - r) * ((d : ℝ) * q ^ (r + d) * q ^ (m + d - r) +
            q ^ (2 * (r + d)) * (q ^ (m + d - r) * (C₅ * q ^ (-(m : ℝ) / 100))))) /
            (q ^ (m + d)) ^ 2 := div_le_div_of_nonneg_right hcs2 (by positivity)
      _ = T₁ + T₂ := by dsimp only [T₁, T₂]; ring
  have hT₁_eq : T₁ = (Real.sqrt (d : ℝ) * q ^ (((d : ℝ) - (r : ℝ)) / 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), ← Real.rpow_natCast (q ^ (((d : ℝ) - (r : ℝ)) / 2)) 2,
      ← Real.rpow_mul hq_pos.le]
    have hexp : (((d : ℝ) - (r : ℝ)) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) - (r : ℝ) := by push_cast; ring
    rw [hexp]
    dsimp only [T₁]
    have hpow_m : q ^ (m + d) = q ^ r * q ^ (m + d - r) := by rw [← pow_add, Nat.add_sub_of_le hrm]
    rw [hpow_m, mul_pow, pow_add]
    have h1 : q ^ (m + d - r) ≠ 0 := (pow_pos hq_pos _).ne'
    have h2 : q ^ r ≠ 0 := (pow_pos hq_pos _).ne'
    have hq_sub : q ^ ((d : ℝ) - (r : ℝ)) = q ^ d / q ^ r := by
      rw [Real.rpow_sub hq_pos, Real.rpow_natCast, Real.rpow_natCast]
    rw [hq_sub]
    field_simp [h1, h2]
  have hT₂_eq : T₂ = (Real.sqrt C₅ * q ^ ((d : ℝ) - (m : ℝ) / 200)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC₅.le, ← Real.rpow_natCast (q ^ ((d : ℝ) - (m : ℝ) / 200)) 2,
      ← Real.rpow_mul hq_pos.le]
    have hexp : ((d : ℝ) - (m : ℝ) / 200) * ((2 : ℕ) : ℝ) = 2 * (d : ℝ) - (m : ℝ) / 100 := by
      push_cast; ring
    rw [hexp, Real.rpow_sub hq_pos, Real.rpow_mul hq_pos.le, Real.rpow_natCast, Real.rpow_two]
    dsimp only [T₂]
    have hpow_m : q ^ (m + d) = q ^ r * q ^ (m + d - r) := by rw [← pow_add, Nat.add_sub_of_le hrm]
    have hpow_2 : q ^ (2 * (r + d)) = (q ^ r) ^ 2 * (q ^ d) ^ 2 := by
      rw [mul_add, pow_add, pow_mul', pow_mul']
    rw [hpow_m, mul_pow, hpow_2]
    have h1 : q ^ (m + d - r) ≠ 0 := (pow_pos hq_pos _).ne'
    have h2 : q ^ r ≠ 0 := (pow_pos hq_pos _).ne'
    have h3 : q ^ ((m : ℝ) / 100) ≠ 0 := (Real.rpow_pos_of_pos hq_pos _).ne'
    have hneg : q ^ (-(m : ℝ) / 100) = (q ^ ((m : ℝ) / 100))⁻¹ := by
      rw [← Real.rpow_neg hq_pos.le]; congr 1; ring
    rw [hneg]
    field_simp [h1, h2, h3]
    ring
  have hsqrt_le : (1 / q ^ (m + d)) * ∑ B ∈ M_B, ‖z B‖ ≤ Real.sqrt T₁ + Real.sqrt T₂ := by
    have hnn : 0 ≤ (1 / q ^ (m + d)) * ∑ B ∈ M_B, ‖z B‖ := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have h1 := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq hnn] at h1
    have h2 : Real.sqrt (T₁ + T₂) ≤ Real.sqrt T₁ + Real.sqrt T₂ := by
      have hsq : T₁ + T₂ ≤ (Real.sqrt T₁ + Real.sqrt T₂) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (by dsimp only [T₁]; positivity),
          Real.sq_sqrt (by dsimp only [T₂]; positivity)]
        have : 0 ≤ 2 * Real.sqrt T₁ * Real.sqrt T₂ := by positivity
        linarith
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
    exact h1.trans h2
  rw [hT₁_eq, Real.sqrt_sq (by positivity), hT₂_eq, Real.sqrt_sq (by positivity)] at hsqrt_le
  exact hstep1.trans hsqrt_le

private def gSmallIdxOf {Z Np : ℕ} (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np) (L : K[X]) :
    Finset (Fin Np) :=
  ((irreduciblesUpTo K Z).attach.filter (fun P => P.1 ∈ smallPrimes Z L)).image e

private def gBlockIdxOf {Z Np : ℕ} (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np) (I : Finset (Fin Np)) :
    K[X] :=
  ∏ i ∈ I, (e.symm i).1

omit [CharP K 2] in
private lemma gBlockIdxOf_props {Z Np : ℕ} (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np)
    (I : Finset (Fin Np)) :
    (gBlockIdxOf e I).Monic ∧ Squarefree (gBlockIdxOf e I) ∧
    (gBlockIdxOf e I).natDegree = ∑ i ∈ I, (e.symm i).1.natDegree ∧
    CP20.Divisor.primes (gBlockIdxOf e I) = I.image (fun i => (e.symm i).1) ∧
    gSmallIdxOf e (gBlockIdxOf e I) = I := by
  let S : Finset K[X] := I.image (fun i => (e.symm i).1)
  have hinj : Function.Injective (fun i : Fin Np => (e.symm i).1) :=
    fun i₁ i₂ h => e.symm.injective (Subtype.ext h)
  have hS_sub : ∀ P ∈ S, P.Monic ∧ Irreducible P := by
    intro P hP; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hP
    have hm := mem_irreduciblesUpTo.mp (e.symm i).2; exact ⟨hm.1, hm.2.1⟩
  have hblk_eq : gBlockIdxOf e I = CP20.Divisor.block S := by
    unfold gBlockIdxOf S CP20.Divisor.block
    rw [Finset.prod_image (fun a _ b _ h => hinj h)]
  have hmon : (gBlockIdxOf e I).Monic := by
    rw [hblk_eq]; exact monic_prod_of_monic S id (fun P hP => (hS_sub P hP).1)
  have hnf : normalizedFactors (gBlockIdxOf e I) = S.val := by
    rw [hblk_eq]
    have hb : CP20.Divisor.block S = S.val.prod := by rw [CP20.Divisor.block, Finset.prod_val]; rfl
    rw [hb, normalizedFactors_prod_eq S.val (fun P hP => (hS_sub P hP).2)]
    exact (Multiset.map_congr rfl (g := id) (fun P hP => (hS_sub P hP).1.normalize_eq_self)).trans
      (Multiset.map_id _)
  have hsq : Squarefree (gBlockIdxOf e I) :=
    (squarefree_iff_nodup_normalizedFactors hmon.ne_zero).mpr (hnf.symm ▸ S.nodup)
  have hpr : CP20.Divisor.primes (gBlockIdxOf e I) = S := by
    unfold CP20.Divisor.primes; rw [hnf]; ext P; simp
  have hdeg : (gBlockIdxOf e I).natDegree = ∑ i ∈ I, (e.symm i).1.natDegree := by
    unfold gBlockIdxOf
    exact natDegree_prod_of_monic I _ (fun i _ => (mem_irreduciblesUpTo.mp (e.symm i).2).1)
  have hsm : gSmallIdxOf e (gBlockIdxOf e I) = I := by
    ext i
    simp only [gSmallIdxOf, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      smallPrimes, hpr, S]
    constructor
    · rintro ⟨P, ⟨⟨j, hjI, hPj⟩, _⟩, rfl⟩
      have hPeq : P = e.symm j := Subtype.ext hPj.symm
      rw [hPeq, e.apply_symm_apply]; exact hjI
    · intro hiI
      refine ⟨e.symm i, ⟨⟨i, hiI, rfl⟩, (mem_irreduciblesUpTo.mp (e.symm i).2).2.2.2⟩,
        e.apply_symm_apply i⟩
  exact ⟨hmon, hsq, hdeg, hpr, hsm⟩

omit [CharP K 2] in
private lemma gSmallIdxOf_props {Z Np : ℕ} (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np)
    {L : K[X]} (hL : L.Monic) (_hsq : Squarefree L) :
    (gSmallIdxOf e L).image (fun i => (e.symm i).1) = smallPrimes Z L ∧
    gBlockIdxOf e (gSmallIdxOf e L) = smallPart Z L ∧
    ∑ i ∈ gSmallIdxOf e L, (e.symm i).1.natDegree = (smallPart Z L).natDegree := by
  have himg : (gSmallIdxOf e L).image (fun i => (e.symm i).1) = smallPrimes Z L := by
    ext P
    simp only [gSmallIdxOf, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨i, ⟨Q, hQ, rfl⟩, rfl⟩; simpa using hQ
    · intro hP
      have hPall : P ∈ irreduciblesUpTo K Z := smallPrimes_subset_irreduciblesUpTo hL hP
      exact ⟨e ⟨P, hPall⟩, ⟨⟨P, hPall⟩, hP, rfl⟩, by simp⟩
  have hblk : gBlockIdxOf e (gSmallIdxOf e L) = smallPart Z L := by
    unfold gBlockIdxOf smallPart CP20.Divisor.block
    have hinj : Function.Injective (fun i : Fin Np => (e.symm i).1) :=
      fun i₁ i₂ h => e.symm.injective (Subtype.ext h)
    rw [← himg, Finset.prod_image (fun a _ b _ h => hinj h)]
  have hwt : ∑ i ∈ gSmallIdxOf e L, (e.symm i).1.natDegree = (smallPart Z L).natDegree := by
    rw [← (gBlockIdxOf_props e (gSmallIdxOf e L)).2.2.1, hblk]
  exact ⟨himg, hblk, hwt⟩

omit [CharP K 2] in
private lemma gSmallIdxOf_mul {Z Np : ℕ} (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np)
    {A B : K[X]} (hA : A.Monic) (hB : B.Monic) (hsq : Squarefree (A * B)) :
    Disjoint (gSmallIdxOf e A) (gSmallIdxOf e B) ∧
    gSmallIdxOf e (A * B) = gSmallIdxOf e A ∪ gSmallIdxOf e B := by
  obtain ⟨hdisj_p, hunion_p⟩ := primes_mul_of_squarefree hA hB hsq
  have hsm_union : smallPrimes Z (A * B) = smallPrimes Z A ∪ smallPrimes Z B := by
    ext P; simp only [smallPrimes, Finset.mem_filter, Finset.mem_union, hunion_p]; tauto
  have hsm_disj : Disjoint (smallPrimes Z A) (smallPrimes Z B) :=
    Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj_p
  constructor
  · rw [Finset.disjoint_left]
    intro i hiA hiB
    simp only [gSmallIdxOf, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at hiA hiB
    obtain ⟨P, hPA, rfl⟩ := hiA
    obtain ⟨Q, hQB, hPQ⟩ := hiB
    have hEq : P = Q := e.injective hPQ.symm
    rw [← hEq] at hQB
    exact Finset.disjoint_left.mp hsm_disj hPA hQB
  · ext i
    simp only [gSmallIdxOf, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      Finset.mem_union, hsm_union]
    constructor
    · rintro ⟨P, hPA | hPB, rfl⟩
      · exact Or.inl ⟨P, hPA, rfl⟩
      · exact Or.inr ⟨P, hPB, rfl⟩
    · rintro (⟨P, hPA, rfl⟩ | ⟨P, hPB, rfl⟩)
      · exact ⟨P, Or.inl hPA, rfl⟩
      · exact ⟨P, Or.inr hPB, rfl⟩

private def gValidPrefixIdx {Z Np : ℕ} (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np) (T r : ℕ) :
    Finset (Finset (Fin Np)) :=
  (Finset.univ : Finset (Fin Np)).powerset.filter fun I =>
    ∃ hI : I.Nonempty,
      ∑ i ∈ I, (e.symm i).1.natDegree = r ∧
      ∑ i ∈ I.erase (I.max' hI), (e.symm i).1.natDegree < T

private def gPrefixMaxRank {Np : ℕ} (I : Finset (Fin Np)) : ℕ :=
  if hI : I.Nonempty then 1 + (I.max' hI).val else 1

private def gSuffixMinRank {Z Np : ℕ} (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np) (B : K[X]) : ℕ :=
  if hB : (gSmallIdxOf e B).Nonempty then 1 + ((gSmallIdxOf e B).min' hB).val else Np + 1

private lemma gFinset_min'_val_congr {Np : ℕ} {S T : Finset (Fin Np)}
    (h : S = T) (hS : S.Nonempty) (hT : T.Nonempty) :
    (S.min' hS).val = (T.min' hT).val := by
  subst h; rfl

omit [CharP K 2] in
private lemma gPrefixSqfCoprime_crossing_sum_eq {S : K[X]} {Z Np Kstar m d : ℕ}
    (e : ↥(irreduciblesUpTo K Z) ≃ Fin Np)
    (hT_pos : 0 < d + Kstar) (hr_max_m : d + Kstar + Z ≤ m + d)
    (F : K[X] → ℝ) :
    ∑ L ∈ prefixSqfCoprime K S Z Kstar m d, F L =
      ∑ r ∈ Finset.Ico (d + Kstar) (d + Kstar + Z),
        ∑ p ∈ ((gValidPrefixIdx e (d + Kstar) r) ×ˢ (sqfMonics K (m + d - r))).filter
            (fun p => Squarefree (gBlockIdxOf e p.1 * p.2) ∧
              IsCoprime (gBlockIdxOf e p.1 * p.2) S ∧
              gPrefixMaxRank p.1 < gSuffixMinRank e p.2),
          F (gBlockIdxOf e p.1 * p.2) := by
  set T := d + Kstar
  let tFam : ℕ → Finset (Finset (Fin Np) × K[X]) := fun r =>
    ((gValidPrefixIdx e T r) ×ˢ (sqfMonics K (m + d - r))).filter
      (fun p => Squarefree (gBlockIdxOf e p.1 * p.2) ∧
        IsCoprime (gBlockIdxOf e p.1 * p.2) S ∧
        gPrefixMaxRank p.1 < gSuffixMinRank e p.2)
  change ∑ L ∈ prefixSqfCoprime K S Z Kstar m d, F L =
    ∑ r ∈ Finset.Ico T (T + Z), ∑ p ∈ tFam r, F (gBlockIdxOf e p.1 * p.2)
  rw [← Finset.sum_sigma (Finset.Ico T (T + Z)) tFam
    (fun t => F (gBlockIdxOf e t.2.1 * t.2.2))]
  symm
  refine Finset.sum_bij (fun t _ => gBlockIdxOf e t.2.1 * t.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨r, ⟨I, B⟩⟩ ht
    rcases Finset.mem_sigma.mp ht with ⟨hr, hp⟩
    rcases Finset.mem_filter.mp hp with ⟨hprod, hsqAB, hcopAB, _⟩
    rcases Finset.mem_product.mp hprod with ⟨hI, hB⟩
    rcases Finset.mem_Ico.mp hr with ⟨hrT, hrZ⟩
    obtain ⟨_, hIwt, _⟩ := (Finset.mem_filter.mp hI).2
    obtain ⟨hBm, hBd, _⟩ := mem_sqfMonics.mp hB
    obtain ⟨hAm, _, hAd, _, hAsm⟩ := gBlockIdxOf_props e I
    have hABm : (gBlockIdxOf e I * B).Monic := hAm.mul hBm
    have hABd : (gBlockIdxOf e I * B).natDegree = m + d := by
      rw [natDegree_mul hAm.ne_zero hBm.ne_zero, hAd, hIwt, hBd]; omega
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨mem_sqfMonics.mpr ⟨hABm, hABd, hsqAB⟩, hcopAB⟩, ?_⟩
    obtain ⟨hdisj, hunion⟩ := gSmallIdxOf_mul e hAm hBm hsqAB
    have hsm_deg := (gSmallIdxOf_props e hABm hsqAB).2.2
    rw [← hsm_deg, hunion, Finset.sum_union hdisj, hAsm, hIwt]
    omega
  · rintro ⟨r₁, ⟨I₁, B₁⟩⟩ ht₁ ⟨r₂, ⟨I₂, B₂⟩⟩ ht₂ hEq
    rcases Finset.mem_sigma.mp ht₁ with ⟨hr₁, hp₁⟩
    rcases Finset.mem_filter.mp hp₁ with ⟨hprod₁, hsq₁, _, hxy₁⟩
    rcases Finset.mem_product.mp hprod₁ with ⟨hI₁, hB₁⟩
    rcases Finset.mem_sigma.mp ht₂ with ⟨hr₂, hp₂⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hprod₂, hsq₂, _, hxy₂⟩
    rcases Finset.mem_product.mp hprod₂ with ⟨hI₂, hB₂⟩
    dsimp only at hr₁ hsq₁ hxy₁ hI₁ hB₁ hr₂ hsq₂ hxy₂ hI₂ hB₂ hEq
    let w : Fin Np → ℕ := fun i => (e.symm i).1.natDegree
    obtain ⟨hI₁ne, hI₁wt, hI₁er⟩ := (Finset.mem_filter.mp hI₁).2
    obtain ⟨hI₂ne, hI₂wt, hI₂er⟩ := (Finset.mem_filter.mp hI₂).2
    obtain ⟨hB₁m, _, _⟩ := mem_sqfMonics.mp hB₁
    obtain ⟨hB₂m, _, _⟩ := mem_sqfMonics.mp hB₂
    obtain ⟨hA₁m, _, _, _, hA₁sm⟩ := gBlockIdxOf_props e I₁
    obtain ⟨hA₂m, _, _, _, hA₂sm⟩ := gBlockIdxOf_props e I₂
    have hr₁T := (Finset.mem_Ico.mp hr₁).1
    have hr₂T := (Finset.mem_Ico.mp hr₂).1
    have hsp₁ : IsCrossingSplit w T I₁ (gSmallIdxOf e B₁) := by
      refine IsCrossingSplit.of_max_lt_min (by change T ≤ ∑ i ∈ I₁, (e.symm i).1.natDegree; omega)
        hI₁ne hI₁er fun hne => ?_
      unfold gPrefixMaxRank gSuffixMinRank at hxy₁
      rw [dite_eq_left hI₁ne, dite_eq_left hne] at hxy₁
      exact Fin.lt_def.mpr (by omega)
    have hsp₂ : IsCrossingSplit w T I₂ (gSmallIdxOf e B₂) := by
      refine IsCrossingSplit.of_max_lt_min (by change T ≤ ∑ i ∈ I₂, (e.symm i).1.natDegree; omega)
        hI₂ne hI₂er fun hne => ?_
      unfold gPrefixMaxRank gSuffixMinRank at hxy₂
      rw [dite_eq_left hI₂ne, dite_eq_left hne] at hxy₂
      exact Fin.lt_def.mpr (by omega)
    have hU₁ := (gSmallIdxOf_mul e hA₁m hB₁m hsq₁).2
    have hU₂ := (gSmallIdxOf_mul e hA₂m hB₂m hsq₂).2
    rw [hA₁sm] at hU₁; rw [hA₂sm] at hU₂
    have hUeq : I₁ ∪ gSmallIdxOf e B₁ = I₂ ∪ gSmallIdxOf e B₂ := by
      rw [← hU₁, ← hU₂, hEq]
    have hIeq : I₁ = I₂ := (crossing_split_unique hsp₁ hsp₂ hUeq).1
    have hreq : r₁ = r₂ := by rw [← hI₁wt, ← hI₂wt, hIeq]
    have hBeq : B₁ = B₂ := by rw [hIeq] at hEq; exact mul_left_cancel₀ hA₂m.ne_zero hEq
    subst hreq; subst hIeq; subst hBeq; rfl
  · intro L hL
    obtain ⟨hLcop_sqf, hLge⟩ := Finset.mem_filter.mp hL
    obtain ⟨hLsqf, hLcop⟩ := Finset.mem_filter.mp hLcop_sqf
    obtain ⟨hLm, hLd, hLsq⟩ := mem_sqfMonics.mp hLsqf
    let w : Fin Np → ℕ := fun i => (e.symm i).1.natDegree
    have hw_le : ∀ i : Fin Np, w i ≤ Z := fun i => (mem_irreduciblesUpTo.mp (e.symm i).2).2.2.2
    have hwt_ge : T ≤ ∑ i ∈ gSmallIdxOf e L, w i := by
      change T ≤ ∑ i ∈ gSmallIdxOf e L, (e.symm i).1.natDegree
      rw [(gSmallIdxOf_props e hLm hLsq).2.2]; exact hLge
    obtain ⟨hU_eq, hsp⟩ := crossingPrefix_spec hT_pos hwt_ge
    generalize hIA_eq : crossingPrefix w T (gSmallIdxOf e L) = I_A at hU_eq hsp
    generalize hIB_eq : crossingSuffix w T (gSmallIdxOf e L) = I_B at hU_eq hsp
    generalize hr_eq : (∑ i ∈ I_A, w i) = r
    let A := gBlockIdxOf e I_A
    let B := gBlockIdxOf e I_B * largePart Z L
    obtain ⟨hAm, _, hAd, _, hAsm⟩ := gBlockIdxOf_props e I_A
    obtain ⟨hIBm, _, _, _, _⟩ := gBlockIdxOf_props e I_B
    obtain ⟨_, _, hVm, _, _, _, _⟩ := smallPart_largePart_props (Z := Z) hLm hLsq
    have hAB_eq : A * B = L := by
      calc
        A * B = (gBlockIdxOf e I_A * gBlockIdxOf e I_B) * largePart Z L := by ring
        _ = gBlockIdxOf e (I_A ∪ I_B) * largePart Z L := by
              unfold gBlockIdxOf; rw [← Finset.prod_union hsp.disjoint]
        _ = gBlockIdxOf e (gSmallIdxOf e L) * largePart Z L := by rw [hU_eq]
        _ = smallPart Z L * largePart Z L := by rw [(gSmallIdxOf_props e hLm hLsq).2.1]
        _ = L := smallPart_mul_largePart hLm hLsq
    have hBm : B.Monic := hIBm.mul hVm
    have hBsq : Squarefree B := hLsq.squarefree_of_dvd ⟨A, by rw [mul_comm, hAB_eq]⟩
    have hr_bounds : T ≤ r ∧ r < T + Z := by
      rw [← hr_eq]; exact hsp.sum_bounds (fun i _ => hw_le i)
    have hBd : B.natDegree = m + d - r := by
      have h1 : A.natDegree + B.natDegree = L.natDegree := by
        rw [← natDegree_mul hAm.ne_zero hBm.ne_zero, hAB_eq]
      rw [hAd, hLd] at h1
      change ∑ i ∈ I_A, (e.symm i).1.natDegree = r at hr_eq
      omega
    have hsmB : gSmallIdxOf e B = I_B := by
      have hdisjAB := (gSmallIdxOf_mul e hAm hBm (hAB_eq.symm ▸ hLsq)).1
      have hunionAB := (gSmallIdxOf_mul e hAm hBm (hAB_eq.symm ▸ hLsq)).2
      rw [hAB_eq, hAsm] at hunionAB
      rw [hAsm] at hdisjAB
      have h1 : (I_A ∪ gSmallIdxOf e B) \ I_A = gSmallIdxOf e B := Finset.union_sdiff_cancel_left hdisjAB
      have h2 : (I_A ∪ I_B) \ I_A = I_B := Finset.union_sdiff_cancel_left hsp.disjoint
      rw [← h1, ← hunionAB, ← hU_eq, h2]
    have hxy : gPrefixMaxRank I_A < gSuffixMinRank e B := by
      unfold gPrefixMaxRank gSuffixMinRank
      rw [dite_eq_left hsp.nonempty]
      split_ifs with hBne
      · have hIBne : I_B.Nonempty := hsmB ▸ hBne
        have hlt : (I_A.max' hsp.nonempty).val < (I_B.min' hIBne).val := hsp.max_lt_min hIBne
        rw [gFinset_min'_val_congr hsmB hBne hIBne]; omega
      · have hlt := (I_A.max' hsp.nonempty).isLt; omega
    have hIA_val : I_A ∈ gValidPrefixIdx e T r :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        hsp.nonempty, hr_eq, hsp.erase_max_lt⟩
    have hB_mem : B ∈ sqfMonics K (m + d - r) := mem_sqfMonics.mpr ⟨hBm, hBd, hBsq⟩
    refine ⟨⟨r, (I_A, B)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ico.mpr hr_bounds,
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hIA_val, hB_mem⟩,
        hAB_eq.symm ▸ hLsq, hAB_eq.symm ▸ hLcop, hxy⟩⟩, hAB_eq⟩

/-- Single-`d` prefix sum bound on `prefixSqfCoprime K S Z Kstar m d` (`CP20-Q4 §§6, 10`, eq. (17)). -/
theorem gen_prefix_sum_single_d_bound
    {A₀ B₀ S f₀ : K[X]} (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    {C₅ : ℝ} (hC₅ : 0 < C₅) {m d Z Kstar : ℕ}
    (hd1 : 1 ≤ d) (hK1 : 1 ≤ Kstar) (_hZ1 : 1 ≤ Z)
    (hr_max_m : d + Kstar + Z ≤ m + d)
    (hcorr : ∀ r : ℕ, d + Kstar ≤ r → r < d + Kstar + Z →
      ∀ A A' : K[X], A ∈ sqfMonicsCoprime K S r → A' ∈ sqfMonicsCoprime K S r →
      ∀ h h' : K[X], h ∈ lowDegPoly K d → h' ∈ lowDegPoly K d →
      h ≠ 0 → h' ≠ 0 → h * A' ≠ h' * A →
      |(1 / (Fintype.card K : ℝ) ^ (m + d - r)) *
        ∑ B ∈ CP20.Divisor.monics K (m + d - r),
          fGen A₀ B₀ S f₀ A h B * fGen A₀ B₀ S f₀ A' h' B| ≤
        C₅ * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 100)) :
    |(1 / (Fintype.card K : ℝ) ^ (m + d)) *
      ∑ L ∈ prefixSqfCoprime K S Z Kstar m d,
        (CP20.mobius L : ℝ) *
          ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1)| ≤
      (3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2)) * (Z : ℝ) *
        (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
          Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (m : ℝ) / 200)) := by
  have hq_ge1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.card_pos (α := K))
  set P_all := irreduciblesUpTo K Z
  suffices hgen : ∀ (Np : ℕ) (e : ↥P_all ≃ Fin Np), Np = P_all.card →
      |(1 / (Fintype.card K : ℝ) ^ (m + d)) *
        ∑ L ∈ prefixSqfCoprime K S Z Kstar m d,
          (CP20.mobius L : ℝ) *
            ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1)| ≤
      (3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2)) * (Z : ℝ) *
        (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
          Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (m : ℝ) / 200)) by
    exact hgen P_all.card ((Fintype.equivFin ↥P_all).trans (finCongr (Fintype.card_coe P_all))) rfl
  intro Np e hNp_eq
  set T := d + Kstar
  set J0 := Np + 1
  have hJ0 : 1 ≤ J0 := by omega
  have : NeZero (2 * J0 + 1) := ⟨by omega⟩
  have hx_bounds : ∀ I : Finset (Fin Np), 1 ≤ gPrefixMaxRank I ∧ gPrefixMaxRank I ≤ J0 := by
    intro I; unfold gPrefixMaxRank; split_ifs with hI
    · have := (I.max' hI).isLt; omega
    · omega
  have hy_bounds : ∀ B : K[X], 1 ≤ gSuffixMinRank e B ∧ gSuffixMinRank e B ≤ J0 := by
    intro B; unfold gSuffixMinRank; split_ifs with hB
    · have := ((gSmallIdxOf e B).min' hB).isLt; omega
    · omega
  have hbij_sum := gPrefixSqfCoprime_crossing_sum_eq (S := S) e (by omega : 0 < T) hr_max_m
    (fun L => (CP20.mobius L : ℝ) *
      ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1))
  have hterm_fourier : ∀ {r : ℕ} {I : Finset (Fin Np)} {B : K[X]},
      I ∈ gValidPrefixIdx e T r → B ∈ CP20.Divisor.monics K (m + d - r) → r ≤ m + d →
      Squarefree (gBlockIdxOf e I * B) → IsCoprime (gBlockIdxOf e I * B) S →
      (((CP20.mobius (gBlockIdxOf e I * B) : ℝ) *
        ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m (gBlockIdxOf e I * B) : ℝ) - 1)) : ℂ) =
      (CP20.mobius (gBlockIdxOf e I) : ℂ) * (CP20.mobius B : ℂ) *
        ∑ h ∈ nonzeroDegLT K d, (1 : ℂ) * (fGen A₀ B₀ S f₀ (gBlockIdxOf e I) h B : ℂ) := by
    intro r I B hIv hBm' hrle hsqAB hcopAB
    obtain ⟨hAm, _, hAd, _, _⟩ := gBlockIdxOf_props e I
    obtain ⟨_, hIwt, _⟩ := (Finset.mem_filter.mp hIv).2
    obtain ⟨hBm, hBd⟩ := CP20.Divisor.mem_monics.mp hBm'
    have hABm : (gBlockIdxOf e I * B).Monic := hAm.mul hBm
    have hABd : (gBlockIdxOf e I * B).natDegree = m + d := by
      rw [natDegree_mul hAm.ne_zero hBm.ne_zero, hAd, hIwt, hBd]; omega
    have hcopA := isCoprime_A₀_of_isCoprime_S hA₀ hW₀ hS_bad hcopAB
    have hdet := fourier_detector_classIndicatorI (A₀ := A₀) (B₀ := B₀) (S := S) (f₀ := f₀)
      hd1 hABm hsqAB hcopA hcopAB hABd
    have hsub_c :
        ((Fintype.card K : ℂ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m (gBlockIdxOf e I * B) : ℂ) - 1) =
          ∑ h ∈ nonzeroDegLT K d, (1 : ℂ) * (fGen A₀ B₀ S f₀ (gBlockIdxOf e I) h B : ℂ) := by
      have h1 := congrArg (fun z : ℤ => (z : ℂ)) hdet
      push_cast at h1 ⊢
      rw [h1]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp only [one_mul, fGen, hsqAB, hcopAB, and_self, ↓reduceIte, Complex.ofReal_intCast]
    push_cast
    rw [hsub_c, CP20.mobius_mul hsqAB]
    push_cast; rfl
  have hfull_complex :
      (((1 / (Fintype.card K : ℝ) ^ (m + d)) *
        ∑ L ∈ prefixSqfCoprime K S Z Kstar m d,
          (CP20.mobius L : ℝ) *
            ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1) : ℝ) : ℂ) =
      ∑ r ∈ Finset.Ico T (T + Z),
        ∑ j : ZMod (2 * J0 + 1),
          fourierCoeff J0 j *
            ((1 / ((Fintype.card K : ℂ) ^ (m + d))) *
              ∑ B ∈ CP20.Divisor.monics K (m + d - r),
                ((CP20.mobius B : ℂ) * cyclicChar (2 * J0 + 1) (j * (gSuffixMinRank e B : ZMod (2 * J0 + 1)))) *
                ∑ A ∈ sqfMonicsCoprime K S r,
                  (if A ∈ (gValidPrefixIdx e T r).image (gBlockIdxOf e) then
                    (CP20.mobius A : ℂ) *
                      cyclicChar (2 * J0 + 1) (-(j * (gPrefixMaxRank (gSmallIdxOf e A) : ZMod (2 * J0 + 1))))
                  else 0) *
                  ∑ h ∈ nonzeroDegLT K d, (1 : ℂ) * (fGen A₀ B₀ S f₀ A h B : ℂ)) := by
    rw [hbij_sum, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_natCast, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    obtain ⟨hrT, hrZ⟩ := Finset.mem_Ico.mp hr
    have hrle : r ≤ m + d := by omega
    rw [Complex.ofReal_sum]
    let αj : ZMod (2 * J0 + 1) → K[X] → ℂ := fun j A =>
      if A ∈ (gValidPrefixIdx e T r).image (gBlockIdxOf e) then
        (CP20.mobius A : ℂ) *
          cyclicChar (2 * J0 + 1) (-(j * (gPrefixMaxRank (gSmallIdxOf e A) : ZMod (2 * J0 + 1))))
      else 0
    have hblock_inj : Function.Injective (gBlockIdxOf e) := by
      intro I₁ I₂ hEq
      have h1 := (gBlockIdxOf_props e I₁).2.2.2.2
      have h2 := (gBlockIdxOf_props e I₂).2.2.2.2
      rw [← h1, ← h2, hEq]
    -- Collapse RHS for fixed `r`: move `∑ j` inside and apply `lt_indicator_fourier_separation`!
    have hrhs_collapse :
        ∑ j : ZMod (2 * J0 + 1),
          fourierCoeff J0 j *
            ((1 / ((Fintype.card K : ℂ) ^ (m + d))) *
              ∑ B ∈ CP20.Divisor.monics K (m + d - r),
                ((CP20.mobius B : ℂ) * cyclicChar (2 * J0 + 1) (j * (gSuffixMinRank e B : ZMod (2 * J0 + 1)))) *
                ∑ A ∈ sqfMonicsCoprime K S r,
                  αj j A * ∑ h ∈ nonzeroDegLT K d, (1 : ℂ) * (fGen A₀ B₀ S f₀ A h B : ℂ)) =
        (1 / ((Fintype.card K : ℂ) ^ (m + d))) *
          ∑ B ∈ CP20.Divisor.monics K (m + d - r),
            ∑ A ∈ (sqfMonicsCoprime K S r).filter (fun A => A ∈ (gValidPrefixIdx e T r).image (gBlockIdxOf e)),
              (if gPrefixMaxRank (gSmallIdxOf e A) < gSuffixMinRank e B then (1 : ℂ) else 0) *
                ((CP20.mobius A : ℂ) * (CP20.mobius B : ℂ) *
                  ∑ h ∈ nonzeroDegLT K d, (1 : ℂ) * (fGen A₀ B₀ S f₀ A h B : ℂ)) := by
      have hpull : ∀ j : ZMod (2 * J0 + 1),
          fourierCoeff J0 j *
            ((1 / ((Fintype.card K : ℂ) ^ (m + d))) *
              ∑ B ∈ CP20.Divisor.monics K (m + d - r),
                ((CP20.mobius B : ℂ) * cyclicChar (2 * J0 + 1) (j * (gSuffixMinRank e B : ZMod (2 * J0 + 1)))) *
                ∑ A ∈ sqfMonicsCoprime K S r,
                  αj j A * ∑ h ∈ nonzeroDegLT K d, (1 : ℂ) * (fGen A₀ B₀ S f₀ A h B : ℂ)) =
          (1 / ((Fintype.card K : ℂ) ^ (m + d))) *
            ∑ B ∈ CP20.Divisor.monics K (m + d - r),
              ∑ A ∈ (sqfMonicsCoprime K S r).filter (fun A => A ∈ (gValidPrefixIdx e T r).image (gBlockIdxOf e)),
                (fourierCoeff J0 j *
                  cyclicChar (2 * J0 + 1) (-(j * (gPrefixMaxRank (gSmallIdxOf e A) : ZMod (2 * J0 + 1)))) *
                  cyclicChar (2 * J0 + 1) (j * (gSuffixMinRank e B : ZMod (2 * J0 + 1)))) *
                ((CP20.mobius A : ℂ) * (CP20.mobius B : ℂ) *
                  ∑ h ∈ nonzeroDegLT K d, (1 : ℂ) * (fGen A₀ B₀ S f₀ A h B : ℂ)) := by
        intro j
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun B _ => ?_
        have hA_filt :
            ∑ A ∈ sqfMonicsCoprime K S r,
              αj j A * ∑ h ∈ nonzeroDegLT K d, (1 : ℂ) * (fGen A₀ B₀ S f₀ A h B : ℂ) =
            ∑ A ∈ (sqfMonicsCoprime K S r).filter (fun A => A ∈ (gValidPrefixIdx e T r).image (gBlockIdxOf e)),
              ((CP20.mobius A : ℂ) *
                cyclicChar (2 * J0 + 1) (-(j * (gPrefixMaxRank (gSmallIdxOf e A) : ZMod (2 * J0 + 1))))) *
              ∑ h ∈ nonzeroDegLT K d, (1 : ℂ) * (fGen A₀ B₀ S f₀ A h B : ℂ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun A _ => ?_
          dsimp only [αj]; split_ifs <;> simp
        rw [hA_filt, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => by ring
      simp_rw [hpull]
      rw [← Finset.mul_sum]
      refine congrArg ((1 / ((Fintype.card K : ℂ) ^ (m + d))) * ·) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.sum_mul]
      refine congrArg (· * _) ?_
      rw [lt_indicator_fourier_separation hJ0 (hx_bounds (gSmallIdxOf e A)).1 (hx_bounds (gSmallIdxOf e A)).2
        (hy_bounds B).1 (hy_bounds B).2]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrhs_collapse]
    refine congrArg ((1 / ((Fintype.card K : ℂ) ^ (m + d))) * ·) ?_
    -- Match the LHS filtered pair sum with the RHS `(B, A)` sum!
    have hA_filt_eq :
        (sqfMonicsCoprime K S r).filter (fun A => A ∈ (gValidPrefixIdx e T r).image (gBlockIdxOf e)) =
        ((gValidPrefixIdx e T r).filter (fun I => IsCoprime (gBlockIdxOf e I) S)).image (gBlockIdxOf e) := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_image, sqfMonicsCoprime]
      constructor
      · rintro ⟨⟨_, hAcop⟩, ⟨I, hI, rfl⟩⟩
        exact ⟨I, ⟨hI, hAcop⟩, rfl⟩
      · rintro ⟨I, ⟨hI, hIcop⟩, rfl⟩
        obtain ⟨hAm, hAsq, hAd, _, _⟩ := gBlockIdxOf_props e I
        obtain ⟨_, hIwt, _⟩ := (Finset.mem_filter.mp hI).2
        exact ⟨⟨mem_sqfMonics.mpr ⟨hAm, by rw [hAd, hIwt], hAsq⟩, hIcop⟩, ⟨I, hI, rfl⟩⟩
    rw [hA_filt_eq]
    have hsum_img :
        ∑ B ∈ CP20.Divisor.monics K (m + d - r),
          ∑ A ∈ ((gValidPrefixIdx e T r).filter (fun I => IsCoprime (gBlockIdxOf e I) S)).image (gBlockIdxOf e),
            (if gPrefixMaxRank (gSmallIdxOf e A) < gSuffixMinRank e B then (1 : ℂ) else 0) *
              ((CP20.mobius A : ℂ) * (CP20.mobius B : ℂ) *
                ∑ h ∈ nonzeroDegLT K d, (1 : ℂ) * (fGen A₀ B₀ S f₀ A h B : ℂ)) =
        ∑ p ∈ (gValidPrefixIdx e T r) ×ˢ (CP20.Divisor.monics K (m + d - r)),
          if IsCoprime (gBlockIdxOf e p.1) S ∧ gPrefixMaxRank p.1 < gSuffixMinRank e p.2 then
            (CP20.mobius (gBlockIdxOf e p.1) : ℂ) * (CP20.mobius p.2 : ℂ) *
              ∑ h ∈ nonzeroDegLT K d, (1 : ℂ) * (fGen A₀ B₀ S f₀ (gBlockIdxOf e p.1) h p.2 : ℂ)
          else 0 := by
      symm
      rw [Finset.sum_product, Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => hblock_inj h), Finset.sum_filter]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [(gBlockIdxOf_props e I).2.2.2.2]
      by_cases hc1 : IsCoprime (gBlockIdxOf e I) S <;>
      by_cases hc2 : gPrefixMaxRank I < gSuffixMinRank e B <;>
      simp [hc1, hc2]
    rw [hsum_img, ← Finset.sum_filter]
    -- Rewrite LHS summands via `hterm_fourier` so both sides sum the same expression!
    have hlhs_rew :
        ∑ p ∈ ((gValidPrefixIdx e (d + Kstar) r) ×ˢ (sqfMonics K (m + d - r))).filter
            (fun p => Squarefree (gBlockIdxOf e p.1 * p.2) ∧
              IsCoprime (gBlockIdxOf e p.1 * p.2) S ∧
              gPrefixMaxRank p.1 < gSuffixMinRank e p.2),
          (((CP20.mobius (gBlockIdxOf e p.1 * p.2) : ℝ) *
            ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m (gBlockIdxOf e p.1 * p.2) : ℝ) - 1) : ℝ) : ℂ) =
        ∑ p ∈ ((gValidPrefixIdx e T r) ×ˢ (sqfMonics K (m + d - r))).filter
            (fun p => Squarefree (gBlockIdxOf e p.1 * p.2) ∧
              IsCoprime (gBlockIdxOf e p.1 * p.2) S ∧
              gPrefixMaxRank p.1 < gSuffixMinRank e p.2),
          (CP20.mobius (gBlockIdxOf e p.1) : ℂ) * (CP20.mobius p.2 : ℂ) *
            ∑ h ∈ nonzeroDegLT K d, (1 : ℂ) * (fGen A₀ B₀ S f₀ (gBlockIdxOf e p.1) h p.2 : ℂ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hprod, hsqAB, hcopAB, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hI, hB⟩ := Finset.mem_product.mp hprod
      have htf := hterm_fourier hI (Finset.mem_filter.mp hB).1 hrle hsqAB hcopAB
      push_cast at htf ⊢
      exact htf
    rw [hlhs_rew]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      obtain ⟨hprod, hsqAB, hcopAB, hxy⟩ := Finset.mem_filter.mp hp
      obtain ⟨hI, hB⟩ := Finset.mem_product.mp hprod
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hI, (Finset.mem_filter.mp hB).1⟩,
        hcopAB.of_mul_left_left, hxy⟩
    · intro p hp hnot
      obtain ⟨hprod, _, hxy⟩ := Finset.mem_filter.mp hp
      obtain ⟨hI, hBm⟩ := Finset.mem_product.mp hprod
      have hbad : ¬ (Squarefree (gBlockIdxOf e p.1 * p.2) ∧ IsCoprime (gBlockIdxOf e p.1 * p.2) S) := by
        intro ⟨hsqAB, hcopAB⟩
        apply hnot
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hI, ?_⟩, hsqAB, hcopAB, hxy⟩
        exact Finset.mem_filter.mpr ⟨hBm, hsqAB.squarefree_of_dvd (dvd_mul_left p.2 _)⟩
      have h0 : ∑ h ∈ nonzeroDegLT K d, (1 : ℂ) * (fGen A₀ B₀ S f₀ (gBlockIdxOf e p.1) h p.2 : ℂ) = 0 :=
        Finset.sum_eq_zero fun h _ => by simp [fGen, hbad]
      rw [h0, mul_zero]
  -- Take norms and apply `gen_separated_bilinear_bound` + `sum_norm_fourierCoeff_le`!
  have hnorm_eq :
      |(1 / (Fintype.card K : ℝ) ^ (m + d)) *
        ∑ L ∈ prefixSqfCoprime K S Z Kstar m d,
          (CP20.mobius L : ℝ) *
            ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1)| =
      ‖(((1 / (Fintype.card K : ℝ) ^ (m + d)) *
        ∑ L ∈ prefixSqfCoprime K S Z Kstar m d,
          (CP20.mobius L : ℝ) *
            ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq, hfull_complex]
  have hfc_sum : ∑ j : ZMod (2 * J0 + 1), ‖fourierCoeff J0 j‖ ≤
      3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2) := by
    have h1 := sum_norm_fourierCoeff_le J0
    have h2 := (harmonicSum_log_bounds J0).2
    have hJ0_le : ((J0 : ℝ) + 1) ≤ 2 * (Fintype.card K : ℝ) ^ Z + 2 := by
      have hNp_le : Np ≤ 2 * Fintype.card K ^ Z := hNp_eq.symm ▸ card_irreduciblesUpTo_le (K := K) Z
      have : J0 + 1 ≤ 2 * Fintype.card K ^ Z + 2 := by omega
      exact_mod_cast this
    have hlog_le : Real.log ((J0 : ℝ) + 1) ≤ Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2) :=
      Real.log_le_log (by positivity) hJ0_le
    unfold harmonicSum at h2
    linarith
  have hchar_norm : ∀ (a : ZMod (2 * J0 + 1)), ‖cyclicChar (2 * J0 + 1) a‖ = 1 := fun a => by
    unfold cyclicChar
    rw [Complex.norm_exp_ofReal_mul_I]
  have hmob_norm : ∀ P : K[X], ‖(CP20.mobius P : ℂ)‖ ≤ 1 := fun P => by
    unfold CP20.mobius; split_ifs <;> simp
  have hr_bound : ∀ r ∈ Finset.Ico T (T + Z),
      ‖∑ j : ZMod (2 * J0 + 1),
        fourierCoeff J0 j *
          ((1 / ((Fintype.card K : ℂ) ^ (m + d))) *
            ∑ B ∈ CP20.Divisor.monics K (m + d - r),
              ((CP20.mobius B : ℂ) * cyclicChar (2 * J0 + 1) (j * (gSuffixMinRank e B : ZMod (2 * J0 + 1)))) *
              ∑ A ∈ sqfMonicsCoprime K S r,
                (if A ∈ (gValidPrefixIdx e T r).image (gBlockIdxOf e) then
                  (CP20.mobius A : ℂ) *
                    cyclicChar (2 * J0 + 1) (-(j * (gPrefixMaxRank (gSmallIdxOf e A) : ZMod (2 * J0 + 1))))
                else 0) *
                ∑ h ∈ nonzeroDegLT K d, (1 : ℂ) * (fGen A₀ B₀ S f₀ A h B : ℂ))‖ ≤
      (3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2)) *
        (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
          Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (m : ℝ) / 200)) := by
    intro r hr
    obtain ⟨hrT, hrZ⟩ := Finset.mem_Ico.mp hr
    refine (norm_sum_le _ _).trans ?_
    have hj_bd : ∀ j : ZMod (2 * J0 + 1),
        ‖fourierCoeff J0 j *
          ((1 / ((Fintype.card K : ℂ) ^ (m + d))) *
            ∑ B ∈ CP20.Divisor.monics K (m + d - r),
              ((CP20.mobius B : ℂ) * cyclicChar (2 * J0 + 1) (j * (gSuffixMinRank e B : ZMod (2 * J0 + 1)))) *
              ∑ A ∈ sqfMonicsCoprime K S r,
                (if A ∈ (gValidPrefixIdx e T r).image (gBlockIdxOf e) then
                  (CP20.mobius A : ℂ) *
                    cyclicChar (2 * J0 + 1) (-(j * (gPrefixMaxRank (gSmallIdxOf e A) : ZMod (2 * J0 + 1))))
                else 0) *
                ∑ h ∈ nonzeroDegLT K d, (1 : ℂ) * (fGen A₀ B₀ S f₀ A h B : ℂ))‖ ≤
        ‖fourierCoeff J0 j‖ *
          (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
            Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (m : ℝ) / 200)) := by
      intro j
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hbil := gen_separated_bilinear_bound (A₀ := A₀) (B₀ := B₀) (S := S) (f₀ := f₀)
        hC₅ hd1 (by omega) (by omega) (hcorr r hrT hrZ)
        (fun A => if A ∈ (gValidPrefixIdx e T r).image (gBlockIdxOf e) then
          (CP20.mobius A : ℂ) *
            cyclicChar (2 * J0 + 1) (-(j * (gPrefixMaxRank (gSmallIdxOf e A) : ZMod (2 * J0 + 1))))
        else 0)
        (fun B => (CP20.mobius B : ℂ) * cyclicChar (2 * J0 + 1) (j * (gSuffixMinRank e B : ZMod (2 * J0 + 1))))
        (fun _ => (1 : ℂ))
        (fun A _ => by
          split_ifs
          · rw [norm_mul, hchar_norm, mul_one]; exact hmob_norm A
          · simp)
        (fun B _ => by rw [norm_mul, hchar_norm, mul_one]; exact hmob_norm B)
        (fun _ _ => by simp)
      refine hbil.trans (add_le_add ?_ le_rfl)
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      apply Real.rpow_le_rpow_of_exponent_le hq_ge1
      have hr_ge : (d : ℝ) + (Kstar : ℝ) ≤ (r : ℝ) := by exact_mod_cast hrT
      linarith
    calc
      ∑ j : ZMod (2 * J0 + 1), _
          ≤ ∑ j : ZMod (2 * J0 + 1), ‖fourierCoeff J0 j‖ *
              (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
                Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (m : ℝ) / 200)) :=
            Finset.sum_le_sum fun j _ => hj_bd j
      _ = (∑ j : ZMod (2 * J0 + 1), ‖fourierCoeff J0 j‖) *
            (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
              Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (m : ℝ) / 200)) :=
            (Finset.sum_mul _ _ _).symm
      _ ≤ (3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2)) *
            (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
              Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (m : ℝ) / 200)) :=
            mul_le_mul_of_nonneg_right hfc_sum (by positivity)
  calc
    ‖∑ r ∈ Finset.Ico T (T + Z), _‖
        ≤ ∑ r ∈ Finset.Ico T (T + Z), ‖_‖ := norm_sum_le _ _
    _ ≤ ∑ _r ∈ Finset.Ico T (T + Z),
          (3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2)) *
            (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
              Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (m : ℝ) / 200)) :=
          Finset.sum_le_sum hr_bound
    _ = (3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2)) * (Z : ℝ) *
          (Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
            Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (m : ℝ) / 200)) := by
          rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel_left, nsmul_eq_mul]; ring

/-- **Step C (`gen_prefix_error_bound_eq17`)**:
Summing the weighted prefix contribution over `1 ≤ d ≤ D_max = 2 * W + c_ceil` yields `O(1 / n)`. -/
theorem gen_prefix_error_bound_eq17 {A₀ B₀ S : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    (hCorr : GeneralCorrelationHyp K A₀ B₀ S) (J : ℕ) :
    let c_ceil : ℕ := S.natDegree + J + (A₀.natDegree + 1) / 2
    ∃ C_pref : ℝ, 0 < C_pref ∧ ∃ N_pref : ℕ, ∀ n : ℕ, N_pref ≤ n →
      ∀ γ : K, γ ≠ 0 → ∀ f₀ ∈ polyBox K γ n, IsCoprime (A₀ * f₀ ^ 2 + B₀) S →
      let m := n - S.natDegree - J
      let N := 2 * n + A₀.natDegree
      let c_shift : ℝ := (N : ℝ) / 2 - (m : ℝ)
      let W := genW n
      let D_max := 2 * W + c_ceil
      |∑ d ∈ Finset.Icc 1 D_max,
        g (W : ℝ) (c_shift - (d : ℝ)) *
          ((1 / (Fintype.card K : ℝ) ^ (m + d)) *
            ∑ L ∈ prefixSqfCoprime K S (innerZ m) (innerKstar K m) m d,
              (CP20.mobius L : ℝ) *
                ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1))| ≤
        C_pref / (n : ℝ) := by
  intro c_ceil
  obtain ⟨C₅, hC₅, N₅, hcorr5⟩ := hCorr.corr_eq5 J
  obtain ⟨N₀, hparams⟩ := genParams_eventually K A₀ B₀ S J
  have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K))
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (Fintype.card K : ℝ) := Real.log_pos (by linarith)
  refine ⟨8 * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅), by positivity,
    max N₅ N₀, fun n hn γ hγ f₀ hf₀ hadm => ?_⟩
  dsimp only
  have hn5 : N₅ ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨_, _, hm2, hm_half, _, _, _, hW1, _, hcW, _, hK1, hKpow, _, hZ1, _, _, hDKZ, hD3Z, h3Z1000,
    _, _, hDm, _, hpow12, _⟩ := hparams n hn0
  set m := n - S.natDegree - J
  set N := 2 * n + A₀.natDegree
  set c_shift : ℝ := (N : ℝ) / 2 - (m : ℝ)
  set W := genW n
  set D_max := 2 * W + c_ceil
  set Z := innerZ m
  set Kstar := innerKstar K m
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hZm : Z ≤ m := Nat.div_le_self _ _
  have hlog_fc : 3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2) ≤
      (4 + Real.log (Fintype.card K : ℝ)) * (m : ℝ) := by
    have h4q : 2 * (Fintype.card K : ℝ) ^ Z + 2 ≤ 4 * (Fintype.card K : ℝ) ^ Z := by
      have : (1 : ℝ) ≤ (Fintype.card K : ℝ) ^ Z := one_le_pow₀ (by linarith)
      linarith
    have hlog1 : Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2) ≤ Real.log (4 * (Fintype.card K : ℝ) ^ Z) :=
      Real.log_le_log (by positivity) h4q
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog1
    have hlog4 : Real.log 4 ≤ 2 := by
      have h2 : Real.log (2 : ℝ) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
      have h42 : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; norm_num
      linarith
    have hZm_r : (Z : ℝ) ≤ (m : ℝ) := by exact_mod_cast hZm
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
    nlinarith
  have hK_neg : (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) ≤ ((m : ℝ) ^ (12 : ℕ))⁻¹ := by
    have h1 : (m : ℝ) ^ (24 : ℕ) ≤ (Fintype.card K : ℝ) ^ Kstar :=
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ m by omega)) (by decide)).trans hKpow
    have hsqrt := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (m : ℝ) 24,
      ← Real.rpow_natCast (Fintype.card K : ℝ) Kstar, ← Real.rpow_mul hm_pos.le,
      ← Real.rpow_mul hq_pos.le] at hsqrt
    have h24 : ((24 : ℕ) : ℝ) * (1 / 2) = ((12 : ℕ) : ℝ) := by norm_num
    rw [h24, Real.rpow_natCast] at hsqrt
    have hneg_eq : (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) =
        ((Fintype.card K : ℝ) ^ ((Kstar : ℝ) * (1 / 2)))⁻¹ := by
      rw [← Real.rpow_neg hq_pos.le]; congr 1; ring
    rw [hneg_eq]
    exact inv_anti₀ (by positivity) hsqrt
  have hterm : ∀ d ∈ Finset.Icc 1 D_max,
      |g (W : ℝ) (c_shift - (d : ℝ)) *
        ((1 / (Fintype.card K : ℝ) ^ (m + d)) *
          ∑ L ∈ prefixSqfCoprime K S Z Kstar m d,
            (CP20.mobius L : ℝ) *
              ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1))| ≤
      (m : ℝ) ^ (4 : ℕ) * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) * ((m : ℝ) ^ (12 : ℕ))⁻¹ := by
    intro d hd
    obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
    rw [abs_mul]
    have hg_le : |g (W : ℝ) (c_shift - (d : ℝ))| ≤ (m : ℝ) := by
      have h1 := abs_g_le hW_pos (c_shift - (d : ℝ))
      have h2 : 2 * (W : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 * W ≤ m by omega)
      linarith
    have hpref := gen_prefix_sum_single_d_bound hA₀ hW₀ hS_bad (f₀ := f₀) hC₅ hd1 hK1 hZ1 (by omega)
      (fun r hrT hrZ A A' hA hA' h h' hh hh' h0 h0' hne =>
        hcorr5 n d r hn5 hd1 (by omega) (by omega) γ hγ f₀ hf₀ hadm A A' hA hA' h h' hh hh' h0 h0' hne)
    have hsqrt_d : Real.sqrt (d : ℝ) ≤ (m : ℝ) := by
      have hd_le_m : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast (le_trans hdD hDm)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      have hsq : (d : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq hm_pos.le])
    have hq_exp : (Fintype.card K : ℝ) ^ ((d : ℝ) - (m : ℝ) / 200) ≤ ((m : ℝ) ^ (12 : ℕ))⁻¹ := by
      have hd_small : (d : ℝ) ≤ (m : ℝ) / 1000 := by
        have : d ≤ m / 1000 := by omega
        have : (d : ℝ) ≤ ((m / 1000 : ℕ) : ℝ) := by exact_mod_cast this
        have hdiv : ((m / 1000 : ℕ) : ℝ) ≤ (m : ℝ) / 1000 := by
          rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self m 1000
        linarith
      have hexp_le : (d : ℝ) - (m : ℝ) / 200 ≤ -(m : ℝ) / 500 := by linarith
      calc
        (Fintype.card K : ℝ) ^ ((d : ℝ) - (m : ℝ) / 200)
            ≤ (Fintype.card K : ℝ) ^ (-(m : ℝ) / 500) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
        _ = ((Fintype.card K : ℝ) ^ ((m : ℝ) / 500))⁻¹ := by
              rw [← Real.rpow_neg hq_pos.le]; congr 1; ring
        _ ≤ ((m : ℝ) ^ (12 : ℕ))⁻¹ := inv_anti₀ (by positivity) hpow12
    have hbrack :
        Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) +
          Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (m : ℝ) / 200) ≤
        (m : ℝ) * (1 + Real.sqrt C₅) * ((m : ℝ) ^ (12 : ℕ))⁻¹ := by
      have h1 : Real.sqrt (d : ℝ) * (Fintype.card K : ℝ) ^ (-(Kstar : ℝ) / 2) ≤
          (m : ℝ) * ((m : ℝ) ^ (12 : ℕ))⁻¹ := mul_le_mul hsqrt_d hK_neg (by positivity) hm_pos.le
      have h2 : Real.sqrt C₅ * (Fintype.card K : ℝ) ^ ((d : ℝ) - (m : ℝ) / 200) ≤
          (m : ℝ) * Real.sqrt C₅ * ((m : ℝ) ^ (12 : ℕ))⁻¹ := by
        have h3 := mul_le_mul_of_nonneg_left hq_exp (Real.sqrt_nonneg C₅)
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
        have h4 : Real.sqrt C₅ * ((m : ℝ) ^ (12 : ℕ))⁻¹ ≤ (m : ℝ) * (Real.sqrt C₅ * ((m : ℝ) ^ (12 : ℕ))⁻¹) :=
          le_mul_of_one_le_left (by positivity) hm1
        linarith
      linarith
    have hZ_r : (Z : ℝ) ≤ (m : ℝ) := by exact_mod_cast hZm
    have hpref2 :
        |(1 / (Fintype.card K : ℝ) ^ (m + d)) *
          ∑ L ∈ prefixSqfCoprime K S Z Kstar m d,
            (CP20.mobius L : ℝ) *
              ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1)| ≤
        ((4 + Real.log (Fintype.card K : ℝ)) * (m : ℝ)) * (m : ℝ) *
          ((m : ℝ) * (1 + Real.sqrt C₅) * ((m : ℝ) ^ (12 : ℕ))⁻¹) := by
      refine hpref.trans ?_
      have hmul1 : (3 / 2 + Real.log (2 * (Fintype.card K : ℝ) ^ Z + 2)) * (Z : ℝ) ≤
          ((4 + Real.log (Fintype.card K : ℝ)) * (m : ℝ)) * (m : ℝ) :=
        mul_le_mul hlog_fc hZ_r (Nat.cast_nonneg Z) (by positivity)
      exact mul_le_mul hmul1 hbrack (by positivity) (by positivity)
    have hprod := mul_le_mul hg_le hpref2 (abs_nonneg _) hm_pos.le
    calc
      |g (W : ℝ) (c_shift - (d : ℝ))| * _
          ≤ (m : ℝ) * (((4 + Real.log (Fintype.card K : ℝ)) * (m : ℝ)) * (m : ℝ) *
              ((m : ℝ) * (1 + Real.sqrt C₅) * ((m : ℝ) ^ (12 : ℕ))⁻¹)) := hprod
      _ = (m : ℝ) ^ (4 : ℕ) * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) *
            ((m : ℝ) ^ (12 : ℕ))⁻¹ := by ring
  have hcard_le : ((Finset.Icc 1 D_max).card : ℝ) ≤ (m : ℝ) := by
    rw [Nat.card_Icc]
    have : D_max + 1 - 1 ≤ m := by omega
    exact_mod_cast this
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hpow_le : (m : ℝ) ^ (5 : ℕ) * ((m : ℝ) ^ (12 : ℕ))⁻¹ ≤ 2 / (n : ℝ) := by
    have h1 : (m : ℝ) ^ (5 : ℕ) * ((m : ℝ) ^ (12 : ℕ))⁻¹ ≤ 1 / (m : ℝ) := by
      have h6 : (m : ℝ) ^ (6 : ℕ) ≤ (m : ℝ) ^ (12 : ℕ) := pow_le_pow_right₀ hm_ge1 (by decide)
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hm_pos]
      have : (m : ℝ) ^ (5 : ℕ) * (m : ℝ) = (m : ℝ) ^ (6 : ℕ) := by ring
      linarith
    have h2 : 1 / (m : ℝ) ≤ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ hm_pos hn_pos]
      have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm_half
      linarith
    exact h1.trans h2
  calc
    |∑ d ∈ Finset.Icc 1 D_max, _|
        ≤ ∑ d ∈ Finset.Icc 1 D_max, |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 D_max,
          (m : ℝ) ^ (4 : ℕ) * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) *
            ((m : ℝ) ^ (12 : ℕ))⁻¹ := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 D_max).card : ℝ) *
          ((m : ℝ) ^ (4 : ℕ) * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) *
            ((m : ℝ) ^ (12 : ℕ))⁻¹) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) *
          ((m : ℝ) ^ (4 : ℕ) * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) *
            ((m : ℝ) ^ (12 : ℕ))⁻¹) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
    _ = (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) *
          ((m : ℝ) ^ (5 : ℕ) * ((m : ℝ) ^ (12 : ℕ))⁻¹) := by ring
    _ ≤ (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) * (2 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ ≤ 8 * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) / (n : ℝ) := by
          have hpos_c : 0 ≤ (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) / (n : ℝ) := by positivity
          have h1 : (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) * (2 / (n : ℝ)) =
              2 * ((4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) / (n : ℝ)) := by ring
          have h8 : 8 * (4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) / (n : ℝ) =
              8 * ((4 + Real.log (Fintype.card K : ℝ)) * (1 + Real.sqrt C₅) / (n : ℝ)) := by ring
          linarith

end GeneralStepC

/-! ### Section 4 (Step D): Two-Colour Upper Sieve Excluding Primes of `S` & Equation (20) (`CP20-Q4 §§7, 10`) -/

section GeneralStepD

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- The positive divisor measure on an admissible boundary class `polyClass K S f₀ m`:
`genMeasureM K A₀ B₀ S f₀ γ m d H = q^(-m) * ∑_{F ∈ cls} ∑_{L ∣ monicGenY F, deg L = m + d} H(L, monicGenY F / L)`. -/
def genMeasureM (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ S f₀ : K[X]) (γ : K) (m d : ℕ) (H : K[X] → K[X] → ℝ) : ℝ :=
  (1 / (Fintype.card K : ℝ) ^ m) *
    ∑ F ∈ polyClass K S f₀ m,
      ∑ L ∈ (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F),
        H L (monicGenY A₀ B₀ γ F / L)

lemma genMeasureM_add (A₀ B₀ S f₀ : K[X]) (γ : K) (m d : ℕ) (H₁ H₂ : K[X] → K[X] → ℝ) :
    genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q => H₁ L Q + H₂ L Q) =
      genMeasureM K A₀ B₀ S f₀ γ m d H₁ + genMeasureM K A₀ B₀ S f₀ γ m d H₂ := by
  unfold genMeasureM
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun F _ => Finset.sum_add_distrib

lemma genMeasureM_sum {ι : Type*} (s : Finset ι) (A₀ B₀ S f₀ : K[X]) (γ : K) (m d : ℕ)
    (H : ι → K[X] → K[X] → ℝ) :
    genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q => ∑ i ∈ s, H i L Q) =
      ∑ i ∈ s, genMeasureM K A₀ B₀ S f₀ γ m d (H i) := by
  induction s using Finset.induction_on with
  | empty => simp [genMeasureM]
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [genMeasureM_add, ih]

lemma genMeasureM_const_mul (A₀ B₀ S f₀ : K[X]) (γ : K) (m d : ℕ) (c : ℝ) (H : K[X] → K[X] → ℝ) :
    genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q => c * H L Q) =
      c * genMeasureM K A₀ B₀ S f₀ γ m d H := by
  unfold genMeasureM
  have h1 : ∀ F, ∑ L ∈ (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F),
      c * H L (monicGenY A₀ B₀ γ F / L) =
      c * ∑ L ∈ (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F),
        H L (monicGenY A₀ B₀ γ F / L) := fun F => (Finset.mul_sum _ _ _).symm
  simp_rw [h1, ← Finset.mul_sum]
  ring

lemma genMeasureM_mono {A₀ B₀ S f₀ : K[X]} {γ : K} {m d : ℕ} {H₁ H₂ : K[X] → K[X] → ℝ}
    (h : ∀ F ∈ polyClass K S f₀ m,
      ∀ L ∈ (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F),
        H₁ L (monicGenY A₀ B₀ γ F / L) ≤ H₂ L (monicGenY A₀ B₀ γ F / L)) :
    genMeasureM K A₀ B₀ S f₀ γ m d H₁ ≤ genMeasureM K A₀ B₀ S f₀ γ m d H₂ := by
  unfold genMeasureM
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun F hF => Finset.sum_le_sum fun L hL => h F hF L hL

lemma genMeasureM_congr {A₀ B₀ S f₀ : K[X]} {γ : K} {m d : ℕ} {H₁ H₂ : K[X] → K[X] → ℝ}
    (h : ∀ F ∈ polyClass K S f₀ m,
      ∀ L ∈ (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F),
        H₁ L (monicGenY A₀ B₀ γ F / L) = H₂ L (monicGenY A₀ B₀ γ F / L)) :
    genMeasureM K A₀ B₀ S f₀ γ m d H₁ = genMeasureM K A₀ B₀ S f₀ γ m d H₂ := by
  unfold genMeasureM
  congr 1
  refine Finset.sum_congr rfl fun F hF => Finset.sum_congr rfl fun L hL => h F hF L hL

/-- Exact divisor-switch identity for `genMeasureM` (`CP20-Q4 §§7, 10`):
for coprime squarefree monic `A, B` both coprime to `S`,
`genMeasureM ... (1_{A ∣ L ∧ B ∣ Q}) = #{L' ∈ sqfMultiplesCoprime K S (A * B) (m + d + deg B) : classRootMod L' ∈ lowDegPoly K m} / q^m`. -/
theorem genMeasureM_two_color_exact {A₀ B₀ S f₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0) (hSmon : S.Monic)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    {γ : K} (hγ : γ ≠ 0) {n m d : ℕ} (hd : 1 ≤ d)
    (hdegB : B₀.natDegree < 2 * n + A₀.natDegree) (hSm : S.natDegree + m ≤ n)
    (hf₀ : f₀ ∈ polyBox K γ n) (hadm : IsCoprime (A₀ * f₀ ^ 2 + B₀) S)
    {A B : K[X]} (hAm : A.Monic) (hAsq : Squarefree A)
    (hBm : B.Monic) (hBsq : Squarefree B) (hcop : IsCoprime A B) :
    genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q => if A ∣ L ∧ B ∣ Q then (1 : ℝ) else 0) =
      (((sqfMultiplesCoprime K S (A * B) (m + d + B.natDegree)).filter
        (fun L' => classRootMod A₀ B₀ S f₀ L' ∈ lowDegPoly K m)).card : ℝ) / (Fintype.card K : ℝ) ^ m := by
  unfold genMeasureM
  rw [one_div_mul_eq_div]
  congr 1
  have hF_card : ∀ F ∈ polyClass K S f₀ m,
      ((CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F ∧ A ∣ L ∧ B ∣ (monicGenY A₀ B₀ γ F / L))).card =
      ((sqfMultiplesCoprime K S (A * B) (m + d + B.natDegree)).filter (fun L' => L' ∣ (A₀ * F ^ 2 + B₀))).card := by
    intro F hF
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hF
    have hFbox := polyClass_subset_polyBox hSmon hf₀ hSm (Finset.mem_image.mpr ⟨T, ‹_›, rfl⟩)
    have hcopY := isCoprime_quad_of_mem_polyClass (T := T) hadm
    obtain ⟨hYm, hYsq, _, hassoc, hcopM⟩ := monicGenY_props hA₀ hW₀ hS_bad hγ hdegB hFbox hcopY
    have hbij := two_color_divisor_switch_bijOn (n := m) (d := d) hYm hYsq hAm hAsq hBm hBsq hcop
    refine Finset.card_bij (fun L _ => L * B) ?_ ?_ ?_
    · intro L hL
      obtain ⟨hLmon, hLdvd, hAd, hBd⟩ := Finset.mem_filter.mp hL
      obtain ⟨hLm, hLdeg⟩ := CP20.Divisor.mem_monics.mp hLmon
      have hmemL : L ∈ TwoColorLeftSet (monicGenY A₀ B₀ γ (f₀ + S * T)) A B m d := ⟨hLm, hLdvd, hLdeg, hAd, hBd⟩
      have hmemR := hbij.1 hmemL
      have hsqR : Squarefree (L * B) := hYsq.squarefree_of_dvd hmemR.2.1
      have hcopR : IsCoprime (L * B) S := by
        obtain ⟨Q, hQ⟩ := hmemR.2.1
        rw [hQ] at hcopM
        exact hcopM.of_mul_left_left
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_sqfMultiples.mpr ⟨hmemR.1, hmemR.2.2.1, hsqR, hmemR.2.2.2⟩, hcopR⟩,
        hassoc.dvd_iff_dvd_right.mp hmemR.2.1⟩
    · intro L₁ _ L₂ _ hEq; exact mul_right_cancel₀ hBm.ne_zero hEq
    · intro L' hL'
      obtain ⟨hL'mc, hL'dvd⟩ := Finset.mem_filter.mp hL'
      obtain ⟨hL'm, _⟩ := Finset.mem_filter.mp hL'mc
      obtain ⟨hL'mon, hL'deg, _, hAB⟩ := mem_sqfMultiples.mp hL'm
      have hmemR : L' ∈ TwoColorRightSet (monicGenY A₀ B₀ γ (f₀ + S * T)) A B m d :=
        ⟨hL'mon, hassoc.dvd_iff_dvd_right.mpr hL'dvd, hL'deg, hAB⟩
      obtain ⟨L, hmemL, hLB⟩ := hbij.2.2 hmemR
      refine ⟨L, Finset.mem_filter.mpr ⟨CP20.Divisor.mem_monics.mpr ⟨hmemL.1, hmemL.2.2.1⟩,
        hmemL.2.1, hmemL.2.2.2.1, hmemL.2.2.2.2⟩, hLB⟩
  have hsum_nat :
      (∑ F ∈ polyClass K S f₀ m,
        ((CP20.Divisor.monics K (m + d)).filter
          (fun L => L ∣ monicGenY A₀ B₀ γ F ∧ A ∣ L ∧ B ∣ (monicGenY A₀ B₀ γ F / L))).card) =
      ((sqfMultiplesCoprime K S (A * B) (m + d + B.natDegree)).filter
        (fun L' => classRootMod A₀ B₀ S f₀ L' ∈ lowDegPoly K m)).card := by
    calc
      ∑ F ∈ polyClass K S f₀ m,
          ((CP20.Divisor.monics K (m + d)).filter
            (fun L => L ∣ monicGenY A₀ B₀ γ F ∧ A ∣ L ∧ B ∣ (monicGenY A₀ B₀ γ F / L))).card
          = ∑ F ∈ polyClass K S f₀ m,
              ((sqfMultiplesCoprime K S (A * B) (m + d + B.natDegree)).filter (fun L' => L' ∣ (A₀ * F ^ 2 + B₀))).card :=
            Finset.sum_congr rfl hF_card
      _ = ∑ F ∈ polyClass K S f₀ m,
            ∑ L' ∈ sqfMultiplesCoprime K S (A * B) (m + d + B.natDegree),
              if L' ∣ (A₀ * F ^ 2 + B₀) then 1 else 0 := by
            refine Finset.sum_congr rfl fun F _ => ?_; rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ L' ∈ sqfMultiplesCoprime K S (A * B) (m + d + B.natDegree),
            ((polyClass K S f₀ m).filter (fun F => L' ∣ (A₀ * F ^ 2 + B₀))).card := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun L' _ => ?_; rw [Finset.sum_boole, Nat.cast_id]
      _ = ∑ L' ∈ sqfMultiplesCoprime K S (A * B) (m + d + B.natDegree),
            if classRootMod A₀ B₀ S f₀ L' ∈ lowDegPoly K m then 1 else 0 := by
            refine Finset.sum_congr rfl fun L' hL' => ?_
            obtain ⟨hL'm_all, hL'copS⟩ := Finset.mem_filter.mp hL'
            obtain ⟨hL'm, hL'd, hL'sq, _⟩ := mem_sqfMultiples.mp hL'm_all
            have hL'copA := isCoprime_A₀_of_isCoprime_S hA₀ hW₀ hS_bad hL'copS
            exact card_polyClass_large_divisor hSmon.ne_zero (by omega : 1 ≤ d + B.natDegree)
              hL'm hL'sq hL'copA hL'copS (by rw [hL'd]; omega)
      _ = ((sqfMultiplesCoprime K S (A * B) (m + d + B.natDegree)).filter
            (fun L' => classRootMod A₀ B₀ S f₀ L' ∈ lowDegPoly K m)).card := by
            rw [Finset.sum_boole, Nat.cast_id]
  rw [← hsum_nat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.filter_filter]

/-- **Equation (19) on an admissible class (`gen_two_color_moment_eq19`)**:
for coprime squarefree monic `A, B` coprime to `S` with `deg A + deg B ≤ 3 * Z` and `1 ≤ d ≤ D_max`,
`|genMeasureM ... (1_{A ∣ L ∧ B ∣ Q}) - sqfDensityCoprime K S (A * B)| ≤
  C₈ * q^(D_max - m/100) + 6^(deg S) * 3^(3 Z) * q^(-m/2)`. -/
theorem gen_two_color_moment_eq19 {A₀ B₀ S f₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0) (hSmon : S.Monic)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    {C₈ : ℝ} (hC₈ : 0 < C₈) {γ : K} (hγ : γ ≠ 0)
    {n m d D_max Z : ℕ} (hd1 : 1 ≤ d) (hdD : d ≤ D_max)
    (hdegB : B₀.natDegree < 2 * n + A₀.natDegree) (hSm : S.natDegree + m ≤ n)
    (hf₀ : f₀ ∈ polyBox K γ n) (hadm : IsCoprime (A₀ * f₀ ^ 2 + B₀) S)
    {A B : K[X]} (hAm : A.Monic) (hAsq : Squarefree A) (hAcopS : IsCoprime A S)
    (hBm : B.Monic) (hBsq : Squarefree B) (hBcopS : IsCoprime B S) (hcop : IsCoprime A B)
    (hdegAB : A.natDegree + B.natDegree ≤ 3 * Z)
    (hunif :
      |(((sqfMultiplesCoprime K S (A * B) (m + (d + B.natDegree))).filter
          (fun L' => classRootMod A₀ B₀ S f₀ L' ∈ lowDegPoly K m)).card : ℝ) / (Fintype.card K : ℝ) ^ m -
        ((sqfMultiplesCoprime K S (A * B) (m + (d + B.natDegree))).card : ℝ) /
          (Fintype.card K : ℝ) ^ (m + (d + B.natDegree))| ≤
      C₈ * (Fintype.card K : ℝ) ^ (-((A * B).natDegree : ℝ) + ((d + B.natDegree : ℕ) : ℝ) - (m : ℝ) / 100)) :
    |genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q => if A ∣ L ∧ B ∣ Q then (1 : ℝ) else 0) -
        sqfDensityCoprime K S (A * B)| ≤
      C₈ * (Fintype.card K : ℝ) ^ ((D_max : ℝ) - (m : ℝ) / 100) +
        (6 : ℝ) ^ S.natDegree * (3 : ℝ) ^ (3 * Z) * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 2) := by
  have hq1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast (Fintype.card_pos (α := K))
  have hABm : (A * B).Monic := hAm.mul hBm
  have hABsq : Squarefree (A * B) := gen_squarefree_mul_of_coprime hAsq hBsq hcop
  have hABcopS : IsCoprime (A * B) S := hAcopS.mul_left hBcopS
  have hABd : (A * B).natDegree = A.natDegree + B.natDegree := natDegree_mul hAm.ne_zero hBm.ne_zero
  rw [genMeasureM_two_color_exact hA₀ hW₀ hSmon hS_bad hγ hd1 hdegB hSm hf₀ hadm hAm hAsq hBm hBsq hcop]
  have hassoc_idx : m + d + B.natDegree = m + (d + B.natDegree) := by omega
  rw [hassoc_idx]
  have happrox := card_sqfMultiplesCoprime_approx hSmon hABm hABsq hABcopS (m + (d + B.natDegree))
  have htri := abs_sub_le
    ((((sqfMultiplesCoprime K S (A * B) (m + (d + B.natDegree))).filter
      (fun L' => classRootMod A₀ B₀ S f₀ L' ∈ lowDegPoly K m)).card : ℝ) / (Fintype.card K : ℝ) ^ m)
    (((sqfMultiplesCoprime K S (A * B) (m + (d + B.natDegree))).card : ℝ) /
      (Fintype.card K : ℝ) ^ (m + (d + B.natDegree)))
    (sqfDensityCoprime K S (A * B))
  have hterm1 :
      C₈ * (Fintype.card K : ℝ) ^ (-((A * B).natDegree : ℝ) + ((d + B.natDegree : ℕ) : ℝ) - (m : ℝ) / 100) ≤
        C₈ * (Fintype.card K : ℝ) ^ ((D_max : ℝ) - (m : ℝ) / 100) := by
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 ?_) hC₈.le
    rw [hABd]; push_cast
    have hdD_r : (d : ℝ) ≤ (D_max : ℝ) := by exact_mod_cast hdD
    linarith [Nat.cast_nonneg (α := ℝ) A.natDegree]
  have hterm2 :
      (6 : ℝ) ^ S.natDegree * (3 : ℝ) ^ (A * B).natDegree *
          (Fintype.card K : ℝ) ^ (-((m + (d + B.natDegree) : ℕ) : ℝ) / 2) ≤
        (6 : ℝ) ^ S.natDegree * (3 : ℝ) ^ (3 * Z) * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 2) := by
    have h3 : (3 : ℝ) ^ (A * B).natDegree ≤ (3 : ℝ) ^ (3 * Z) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hq_exp : (Fintype.card K : ℝ) ^ (-((m + (d + B.natDegree) : ℕ) : ℝ) / 2) ≤
        (Fintype.card K : ℝ) ^ (-(m : ℝ) / 2) := by
      apply Real.rpow_le_rpow_of_exponent_le hq1
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) B.natDegree]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) hq_exp (by positivity) (by positivity)
  linarith

omit [CharP K 2] in
lemma sqfDensityCoprime_mul_prime {S R P : K[X]} (hRm : R.Monic) (hPm : P.Monic)
    (hPi : Irreducible P) (hPnd : ¬ P ∣ R) :
    sqfDensityCoprime K S (R * P) =
      sqfDensityCoprime K S R * (1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) := by
  unfold sqfDensityCoprime
  rw [sqfDensity_mul_prime hRm hPm hPi hPnd]
  ring

/-- Local product-expectation transfer for `genMeasureM` and `sqfDensityCoprime`. -/
theorem gen_two_color_product_approx {A₀ B₀ S f₀ : K[X]} {γ : K} {m d : ℕ}
    (U : Finset K[X]) (hU : ∀ P ∈ U, P.Monic ∧ Irreducible P)
    (α β γ' : K[X] → ℝ) {M err : ℝ} (hM : 0 ≤ M) (herr : 0 ≤ err)
    (hcoef : ∀ P ∈ U, |α P| + |β P| + |γ' P| ≤ M) :
    ∀ (R₀ T₀ : K[X]), R₀.Monic → Squarefree R₀ → T₀.Monic → Squarefree T₀ →
      IsCoprime R₀ T₀ → (∀ P ∈ U, ¬ P ∣ R₀ ∧ ¬ P ∣ T₀) →
      (∀ (SA SB : Finset K[X]), SA ⊆ U → SB ⊆ U → Disjoint SA SB →
        |genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
            if (R₀ * CP20.Divisor.block SA) ∣ L ∧ (T₀ * CP20.Divisor.block SB) ∣ Q then (1 : ℝ) else 0) -
          sqfDensityCoprime K S ((R₀ * CP20.Divisor.block SA) * (T₀ * CP20.Divisor.block SB))| ≤ err) →
      |genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) *
            ∏ P ∈ U, (α P * (if P ∣ L then (1 : ℝ) else 0) +
              β P * (if P ∣ Q then (1 : ℝ) else 0) + γ' P)) -
        sqfDensityCoprime K S (R₀ * T₀) *
          ∏ P ∈ U, ((α P + β P) / ((Fintype.card K : ℝ) ^ P.natDegree + 1) + γ' P)| ≤
      M ^ U.card * err := by
  induction U using Finset.induction_on with
  | empty =>
    intro R₀ T₀ _ _ _ _ _ _ hmom
    have h0 := hmom ∅ ∅ (Finset.empty_subset _) (Finset.empty_subset _) (Finset.disjoint_empty_left _)
    simp only [CP20.Divisor.block, Finset.prod_empty, mul_one, Finset.card_empty, pow_zero, one_mul] at h0 ⊢
    exact h0
  | @insert P U' hPnot ih =>
    intro R₀ T₀ hR₀m hR₀sq hT₀m hT₀sq hcop₀ hdisj₀ hmom
    have hU' : ∀ Q ∈ U', Q.Monic ∧ Irreducible Q := fun Q hQ => hU Q (Finset.mem_insert_of_mem hQ)
    have hcoef' : ∀ Q ∈ U', |α Q| + |β Q| + |γ' Q| ≤ M := fun Q hQ => hcoef Q (Finset.mem_insert_of_mem hQ)
    have hPm := (hU P (Finset.mem_insert_self P U')).1
    have hPi := (hU P (Finset.mem_insert_self P U')).2
    have hPndR := (hdisj₀ P (Finset.mem_insert_self P U')).1
    have hPndT := (hdisj₀ P (Finset.mem_insert_self P U')).2
    have hcopPR₀ : IsCoprime P R₀ := hPi.coprime_iff_not_dvd.mpr hPndR
    have hcopPT₀ : IsCoprime P T₀ := hPi.coprime_iff_not_dvd.mpr hPndT
    have hPnot_in_U' : ∀ Q ∈ U', ¬ Q ∣ P := by
      intro Q hQU' hQP
      exact hPnot (gen_eq_of_monic_irred_dvd (hU' Q hQU').1 (hU' Q hQU').2 hPm hPi hQP ▸ hQU')
    have hsplit_M :
        genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) *
            ∏ R ∈ insert P U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
              β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R)) =
        α P * genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          (if (R₀ * P) ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) *
            ∏ R ∈ U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
              β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R)) +
        β P * genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          (if R₀ ∣ L ∧ (T₀ * P) ∣ Q then (1 : ℝ) else 0) *
            ∏ R ∈ U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
              β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R)) +
        γ' P * genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) *
            ∏ R ∈ U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
              β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R)) := by
      rw [← genMeasureM_const_mul, ← genMeasureM_const_mul, ← genMeasureM_const_mul,
        ← genMeasureM_add, ← genMeasureM_add]
      refine genMeasureM_congr fun F _ L _ => ?_
      rw [Finset.prod_insert hPnot]
      have hRP : (R₀ * P) ∣ L ↔ R₀ ∣ L ∧ P ∣ L :=
        ⟨fun h => ⟨dvd_trans (dvd_mul_right R₀ P) h, dvd_trans (dvd_mul_left P R₀) h⟩,
         fun ⟨h1, h2⟩ => hcopPR₀.symm.mul_dvd h1 h2⟩
      have hTP : (T₀ * P) ∣ (monicGenY A₀ B₀ γ F / L) ↔ T₀ ∣ (monicGenY A₀ B₀ γ F / L) ∧ P ∣ (monicGenY A₀ B₀ γ F / L) :=
        ⟨fun h => ⟨dvd_trans (dvd_mul_right T₀ P) h, dvd_trans (dvd_mul_left P T₀) h⟩,
         fun ⟨h1, h2⟩ => hcopPT₀.symm.mul_dvd h1 h2⟩
      rw [hRP, hTP]
      by_cases h1 : R₀ ∣ L <;> by_cases h2 : T₀ ∣ (monicGenY A₀ B₀ γ F / L) <;>
      by_cases h3 : P ∣ L <;> by_cases h4 : P ∣ (monicGenY A₀ B₀ γ F / L) <;>
      simp [h1, h2, h3, h4] <;> ring
    have hPndRT : ¬ P ∣ R₀ * T₀ := fun h =>
      ((irreducible_iff_prime.mp hPi).dvd_or_dvd h).elim hPndR hPndT
    have hRTm : (R₀ * T₀).Monic := hR₀m.mul hT₀m
    have hRTsq : Squarefree (R₀ * T₀) := gen_squarefree_mul_of_coprime hR₀sq hT₀sq hcop₀
    have hdens_RP : sqfDensityCoprime K S ((R₀ * P) * T₀) =
        sqfDensityCoprime K S (R₀ * T₀) * (1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) := by
      rw [show (R₀ * P) * T₀ = (R₀ * T₀) * P by ring]
      exact sqfDensityCoprime_mul_prime hRTm hPm hPi hPndRT
    have hdens_TP : sqfDensityCoprime K S (R₀ * (T₀ * P)) =
        sqfDensityCoprime K S (R₀ * T₀) * (1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) := by
      rw [show R₀ * (T₀ * P) = (R₀ * T₀) * P by ring]
      exact sqfDensityCoprime_mul_prime hRTm hPm hPi hPndRT
    have hsplit_D :
        sqfDensityCoprime K S (R₀ * T₀) *
          ∏ R ∈ insert P U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R) =
        α P * (sqfDensityCoprime K S ((R₀ * P) * T₀) *
          ∏ R ∈ U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R)) +
        β P * (sqfDensityCoprime K S (R₀ * (T₀ * P)) *
          ∏ R ∈ U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R)) +
        γ' P * (sqfDensityCoprime K S (R₀ * T₀) *
          ∏ R ∈ U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R)) := by
      rw [Finset.prod_insert hPnot, hdens_RP, hdens_TP]; ring
    have hih1 := ih hU' hcoef' (R₀ * P) T₀ (hR₀m.mul hPm)
      (gen_squarefree_mul_of_coprime hR₀sq hPi.squarefree hcopPR₀.symm) hT₀m hT₀sq
      (hcop₀.mul_left hcopPT₀)
      (fun Q hQU' => ⟨fun hQ => ((irreducible_iff_prime.mp (hU' Q hQU').2).dvd_or_dvd hQ).elim
        (hdisj₀ Q (Finset.mem_insert_of_mem hQU')).1 (hPnot_in_U' Q hQU'),
        (hdisj₀ Q (Finset.mem_insert_of_mem hQU')).2⟩)
      (fun SA SB hSA hSB hdisj => by
        have hPnotSA : P ∉ SA := fun h => hPnot (hSA h)
        have hPnotSB : P ∉ SB := fun h => hPnot (hSB h)
        have hblk : CP20.Divisor.block (insert P SA) = P * CP20.Divisor.block SA := by
          unfold CP20.Divisor.block; exact Finset.prod_insert hPnotSA
        have h1 := hmom (insert P SA) SB (Finset.insert_subset_insert P hSA)
          (hSB.trans (Finset.subset_insert P U')) (Finset.disjoint_insert_left.mpr ⟨hPnotSB, hdisj⟩)
        rw [hblk, ← mul_assoc] at h1; exact h1)
    have hih2 := ih hU' hcoef' R₀ (T₀ * P) hR₀m hR₀sq (hT₀m.mul hPm)
      (gen_squarefree_mul_of_coprime hT₀sq hPi.squarefree hcopPT₀.symm)
      (hcop₀.mul_right hcopPR₀.symm)
      (fun Q hQU' => ⟨(hdisj₀ Q (Finset.mem_insert_of_mem hQU')).1,
        fun hQ => ((irreducible_iff_prime.mp (hU' Q hQU').2).dvd_or_dvd hQ).elim
          (hdisj₀ Q (Finset.mem_insert_of_mem hQU')).2 (hPnot_in_U' Q hQU')⟩)
      (fun SA SB hSA hSB hdisj => by
        have hPnotSA : P ∉ SA := fun h => hPnot (hSA h)
        have hPnotSB : P ∉ SB := fun h => hPnot (hSB h)
        have hblk : CP20.Divisor.block (insert P SB) = P * CP20.Divisor.block SB := by
          unfold CP20.Divisor.block; exact Finset.prod_insert hPnotSB
        have h1 := hmom SA (insert P SB) (hSA.trans (Finset.subset_insert P U'))
          (Finset.insert_subset_insert P hSB) (Finset.disjoint_insert_right.mpr ⟨hPnotSA, hdisj⟩)
        rw [hblk, ← mul_assoc] at h1; exact h1)
    have hih3 := ih hU' hcoef' R₀ T₀ hR₀m hR₀sq hT₀m hT₀sq hcop₀
      (fun Q hQU' => hdisj₀ Q (Finset.mem_insert_of_mem hQU'))
      (fun SA SB hSA hSB hdisj => hmom SA SB (hSA.trans (Finset.subset_insert P U'))
        (hSB.trans (Finset.subset_insert P U')) hdisj)
    rw [hsplit_M, hsplit_D, Finset.card_insert_of_notMem hPnot, pow_succ']
    set E₁ := genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          (if (R₀ * P) ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) *
            ∏ R ∈ U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
              β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R)) -
        sqfDensityCoprime K S ((R₀ * P) * T₀) *
          ∏ R ∈ U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R)
    set E₂ := genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          (if R₀ ∣ L ∧ (T₀ * P) ∣ Q then (1 : ℝ) else 0) *
            ∏ R ∈ U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
              β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R)) -
        sqfDensityCoprime K S (R₀ * (T₀ * P)) *
          ∏ R ∈ U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R)
    set E₃ := genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) *
            ∏ R ∈ U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
              β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R)) -
        sqfDensityCoprime K S (R₀ * T₀) *
          ∏ R ∈ U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R)
    have hdiff_eq :
        (α P * genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
            (if (R₀ * P) ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) *
              ∏ R ∈ U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
                β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R)) +
          β P * genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
            (if R₀ ∣ L ∧ (T₀ * P) ∣ Q then (1 : ℝ) else 0) *
              ∏ R ∈ U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
                β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R)) +
          γ' P * genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
            (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) *
              ∏ R ∈ U', (α R * (if R ∣ L then (1 : ℝ) else 0) +
                β R * (if R ∣ Q then (1 : ℝ) else 0) + γ' R))) -
        (α P * (sqfDensityCoprime K S ((R₀ * P) * T₀) *
            ∏ R ∈ U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R)) +
          β P * (sqfDensityCoprime K S (R₀ * (T₀ * P)) *
            ∏ R ∈ U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R)) +
          γ' P * (sqfDensityCoprime K S (R₀ * T₀) *
            ∏ R ∈ U', ((α R + β R) / ((Fintype.card K : ℝ) ^ R.natDegree + 1) + γ' R))) =
        α P * E₁ + β P * E₂ + γ' P * E₃ := by dsimp only [E₁, E₂, E₃]; ring
    rw [hdiff_eq]
    have htri1 := abs_add_le (α P * E₁ + β P * E₂) (γ' P * E₃)
    have htri2 := abs_add_le (α P * E₁) (β P * E₂)
    rw [abs_mul] at htri1
    rw [abs_mul, abs_mul] at htri2
    have hb1 := mul_le_mul_of_nonneg_left hih1 (abs_nonneg (α P))
    have hb2 := mul_le_mul_of_nonneg_left hih2 (abs_nonneg (β P))
    have hb3 := mul_le_mul_of_nonneg_left hih3 (abs_nonneg (γ' P))
    have hcP := hcoef P (Finset.mem_insert_self P U')
    have hsum_le : (|α P| + |β P| + |γ' P|) * (M ^ U'.card * err) ≤ M * (M ^ U'.card * err) :=
      mul_le_mul_of_nonneg_right hcP (mul_nonneg (pow_nonneg hM _) herr)
    linarith

/-- Fixed-atom two-colour upper sieve for `genMeasureM` (analog of `two_color_sieve_fixed_atom`). -/
theorem gen_two_color_sieve_fixed_atom {A₀ B₀ S f₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0) (hSmon : S.Monic)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    {γ : K} (hγ : γ ≠ 0) {n m d Z : ℕ}
    (hdegB : B₀.natDegree < 2 * n + A₀.natDegree) (hSm : S.natDegree + m ≤ n)
    (hf₀ : f₀ ∈ polyBox K γ n) (hadm : IsCoprime (A₀ * f₀ ^ 2 + B₀) S)
    (I_low' I_up : Finset K[X])
    (hI_low : ∀ P ∈ I_low', P.Monic ∧ Irreducible P)
    (hI_up : ∀ P ∈ I_up, P.Monic ∧ Irreducible P)
    (R₀ T₀ : K[X]) (hR₀m : R₀.Monic) (hR₀sq : Squarefree R₀)
    (hT₀m : T₀.Monic) (hT₀sq : Squarefree T₀) (hcop₀ : IsCoprime R₀ T₀)
    (hdisj₀ : ∀ P ∈ I_low' ∪ I_up, ¬ P ∣ R₀ ∧ ¬ P ∣ T₀)
    {err : ℝ} (herr : 0 ≤ err)
    (hmom : ∀ (SA SB : Finset K[X]), SA ⊆ I_low' ∪ I_up → SB ⊆ I_low' ∪ I_up →
      Disjoint SA SB → CP20.Divisor.weight SA + CP20.Divisor.weight SB ≤ 2 * Z →
      |genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          if (R₀ * CP20.Divisor.block SA) ∣ L ∧ (T₀ * CP20.Divisor.block SB) ∣ Q then (1 : ℝ) else 0) -
        sqfDensityCoprime K S ((R₀ * CP20.Divisor.block SA) * (T₀ * CP20.Divisor.block SB))| ≤ err) :
    let I := I_low' ∪ I_up
    let X : K[X] → (K[X] × K[X]) → ℝ := fun P p =>
      if P ∈ I_low' then (if P ∣ p.1 then 1 else 0) + (if P ∣ p.2 then 1 else 0)
      else (if P ∣ p.1 then 1 else 0)
    let p : K[X] → ℝ := fun P =>
      if P ∈ I_low' then twoColorProb (Fintype.card K) P.natDegree
      else 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)
    let D : Finset (Finset K[X]) := I.powerset.filter (fun R => CP20.Divisor.weight R ≤ Z)
    genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
      (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) * (if ∀ P ∈ I, X P (L, Q) = 0 then (1 : ℝ) else 0)) ≤
      sqfDensityCoprime K S (R₀ * T₀) / sieveB0 p D +
        (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err := by
  intro I X p D
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hI_props : ∀ P ∈ I, P.Monic ∧ Irreducible P := fun P hP =>
    (Finset.mem_union.mp hP).elim (hI_low P) (hI_up P)
  have hI_deg1 : ∀ P ∈ I, 1 ≤ P.natDegree := fun P hP =>
    natDegree_pos_of_monic_irreducible (hI_props P hP).1 (hI_props P hP).2
  have hp_bounds : ∀ P ∈ I, 0 < p P ∧ p P ≤ 2 / 3 := by
    intro P hP
    have htc := (two_color_prob_bounds hq (hI_deg1 P hP)).1
    dsimp only [p]; split_ifs
    · exact htc
    · unfold twoColorProb at htc
      exact ⟨by positivity, le_trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)) htc.2⟩
  have hp_open : ∀ P ∈ I, 0 < p P ∧ p P < 1 := fun P hP =>
    ⟨(hp_bounds P hP).1, lt_of_le_of_lt (hp_bounds P hP).2 (by norm_num)⟩
  have hD_sub : D ⊆ I.powerset := Finset.filter_subset _ _
  have hD_empty : ∅ ∈ D := Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset I, by simp [CP20.Divisor.weight]⟩
  have hD_ne : D.Nonempty := ⟨∅, hD_empty⟩
  have hB0_ge1 : 1 ≤ sieveB0 p D := by
    unfold sieveB0
    have hsingle := Finset.single_le_sum
      (f := fun R => (sieveB p R) ^ 2 / sieveV p R)
      (fun R hR => div_nonneg (sq_nonneg _) (sieveV_pos (Finset.mem_powerset.mp (hD_sub hR)) hp_open).le)
      hD_empty
    simpa [sieveB, sieveV] using hsingle
  have hstep1 :
      genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
        (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) * (if ∀ P ∈ I, X P (L, Q) = 0 then (1 : ℝ) else 0)) ≤
      genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
        (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) * sieveWeight X p D (L, Q)) := by
    refine genMeasureM_mono fun F _ L _ => ?_
    refine mul_le_mul_of_nonneg_left (sieve_indicator_le_sq hD_sub hD_ne hp_open (L, monicGenY A₀ B₀ γ F / L)) ?_
    split_ifs <;> norm_num
  have hexpand :
      genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
        (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) * sieveWeight X p D (L, Q)) =
      (1 / (sieveB0 p D) ^ 2) *
        ∑ R₁ ∈ D, ∑ R₂ ∈ D,
          (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
            genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
              (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) *
                (sieveZ X p R₁ (L, Q) * sieveZ X p R₂ (L, Q))) := by
    unfold genMeasureM sieveWeight
    have hinner : ∀ F,
        ∑ L ∈ (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F),
          (if R₀ ∣ L ∧ T₀ ∣ (monicGenY A₀ B₀ γ F / L) then (1 : ℝ) else 0) *
            ((∑ R ∈ D, (sieveB p R / sieveV p R) * sieveZ X p R (L, monicGenY A₀ B₀ γ F / L)) / sieveB0 p D) ^ 2 =
        (1 / (sieveB0 p D) ^ 2) *
          ∑ R₁ ∈ D, ∑ R₂ ∈ D,
            (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
              ∑ L ∈ (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F),
                (if R₀ ∣ L ∧ T₀ ∣ (monicGenY A₀ B₀ γ F / L) then (1 : ℝ) else 0) *
                  (sieveZ X p R₁ (L, monicGenY A₀ B₀ γ F / L) * sieveZ X p R₂ (L, monicGenY A₀ B₀ γ F / L)) := by
      intro F
      have h1 : ∀ L,
          (if R₀ ∣ L ∧ T₀ ∣ (monicGenY A₀ B₀ γ F / L) then (1 : ℝ) else 0) *
            ((∑ R ∈ D, (sieveB p R / sieveV p R) * sieveZ X p R (L, monicGenY A₀ B₀ γ F / L)) / sieveB0 p D) ^ 2 =
          (1 / (sieveB0 p D) ^ 2) *
            ∑ R₁ ∈ D, ∑ R₂ ∈ D,
              (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
                ((if R₀ ∣ L ∧ T₀ ∣ (monicGenY A₀ B₀ γ F / L) then (1 : ℝ) else 0) *
                  (sieveZ X p R₁ (L, monicGenY A₀ B₀ γ F / L) * sieveZ X p R₂ (L, monicGenY A₀ B₀ γ F / L))) := by
        intro L
        rw [div_pow, sq (∑ R ∈ D, _), show ∀ a b c : ℝ, a * (b / c) = (1 / c) * (a * b) by intros; ring]
        congr 1
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun R₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun R₂ _ => by ring
      simp_rw [h1]
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun R₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun R₂ _ => ?_
      rw [← Finset.mul_sum]
    simp_rw [hinner]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h2 : ∑ R₁ ∈ D, ∑ F ∈ polyClass K S f₀ m,
        ∑ R₂ ∈ D, (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
          ∑ L ∈ (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F),
            (if R₀ ∣ L ∧ T₀ ∣ (monicGenY A₀ B₀ γ F / L) then (1 : ℝ) else 0) *
              (sieveZ X p R₁ (L, monicGenY A₀ B₀ γ F / L) * sieveZ X p R₂ (L, monicGenY A₀ B₀ γ F / L)) =
        ∑ R₁ ∈ D, ∑ R₂ ∈ D, (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
          ∑ F ∈ polyClass K S f₀ m,
            ∑ L ∈ (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F),
              (if R₀ ∣ L ∧ T₀ ∣ (monicGenY A₀ B₀ γ F / L) then (1 : ℝ) else 0) *
                (sieveZ X p R₁ (L, monicGenY A₀ B₀ γ F / L) * sieveZ X p R₂ (L, monicGenY A₀ B₀ γ F / L)) := by
      refine Finset.sum_congr rfl fun R₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun R₂ _ => (Finset.mul_sum _ _ _).symm
    rw [h2, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun R₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R₂ _ => by ring
  -- Pairwise approximation via `gen_two_color_product_approx`!
  have hpair_approx : ∀ R₁ ∈ D, ∀ R₂ ∈ D,
      |genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) * (sieveZ X p R₁ (L, Q) * sieveZ X p R₂ (L, Q))) -
        sqfDensityCoprime K S (R₀ * T₀) * (if R₁ = R₂ then sieveV p R₁ else 0)| ≤
      (3 : ℝ) ^ (2 * Z) * err := by
    intro R₁ hR₁ R₂ hR₂
    have hR₁sub : R₁ ⊆ I := Finset.mem_powerset.mp (hD_sub hR₁)
    have hR₂sub : R₂ ⊆ I := Finset.mem_powerset.mp (hD_sub hR₂)
    have hR₁wt : CP20.Divisor.weight R₁ ≤ Z := (Finset.mem_filter.mp hR₁).2
    have hR₂wt : CP20.Divisor.weight R₂ ≤ Z := (Finset.mem_filter.mp hR₂).2
    set U := R₁ ∪ R₂
    have hUsub : U ⊆ I := Finset.union_subset hR₁sub hR₂sub
    have hUprops : ∀ P ∈ U, P.Monic ∧ Irreducible P := fun P hP => hI_props P (hUsub hP)
    let α : K[X] → ℝ := fun P => if P ∈ R₁ ∩ R₂ then 1 - 2 * p P else 1
    let β : K[X] → ℝ := fun P => if P ∈ I_low' then (if P ∈ R₁ ∩ R₂ then 1 - 2 * p P else 1) else 0
    let γ' : K[X] → ℝ := fun P => if P ∈ R₁ ∩ R₂ then (p P) ^ 2 else -p P
    have hpt_eq : ∀ F ∈ polyClass K S f₀ m,
        ∀ L ∈ (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F),
          sieveZ X p R₁ (L, monicGenY A₀ B₀ γ F / L) * sieveZ X p R₂ (L, monicGenY A₀ B₀ γ F / L) =
          ∏ P ∈ U, (α P * (if P ∣ L then (1 : ℝ) else 0) +
            β P * (if P ∣ (monicGenY A₀ B₀ γ F / L) then (1 : ℝ) else 0) + γ' P) := by
      intro F hF L hL
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hF
      have hFbox := polyClass_subset_polyBox hSmon hf₀ hSm (Finset.mem_image.mpr ⟨T, hT, rfl⟩)
      have hcopY := isCoprime_quad_of_mem_polyClass (T := T) hadm
      obtain ⟨_, hYsq, _, _, _⟩ := monicGenY_props hA₀ hW₀ hS_bad hγ hdegB hFbox hcopY
      obtain ⟨hLmon, hLdvd⟩ := Finset.mem_filter.mp hL
      have hLm := (CP20.Divisor.mem_monics.mp hLmon).1
      have hmulLQ : L * (monicGenY A₀ B₀ γ (f₀ + S * T) / L) = monicGenY A₀ B₀ γ (f₀ + S * T) :=
        EuclideanDomain.mul_div_cancel' hLm.ne_zero hLdvd
      have hdisj_dvd : ∀ P ∈ U, ¬ (P ∣ L ∧ P ∣ (monicGenY A₀ B₀ γ (f₀ + S * T) / L)) := by
        intro P hPU ⟨hPL, hPQ⟩
        have hP2 : P * P ∣ monicGenY A₀ B₀ γ (f₀ + S * T) := by rw [← hmulLQ]; exact mul_dvd_mul hPL hPQ
        exact (hUprops P hPU).2.not_isUnit (hYsq P hP2)
      unfold sieveZ
      have hR₁_split : R₁ = (R₁ ∩ R₂) ∪ (R₁ \ R₂) := by ext P; simp; tauto
      have hR₂_split : R₂ = (R₁ ∩ R₂) ∪ (R₂ \ R₁) := by ext P; simp; tauto
      have hd1 : Disjoint (R₁ ∩ R₂) (R₁ \ R₂) := Finset.disjoint_left.mpr fun P h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      have hd2 : Disjoint (R₁ ∩ R₂) (R₂ \ R₁) := Finset.disjoint_left.mpr fun P h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
      have hd3 : Disjoint (R₁ \ R₂) (R₂ \ R₁) := Finset.disjoint_left.mpr fun P h1 h2 =>
        (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hU_split : U = (R₁ ∩ R₂) ∪ ((R₁ \ R₂) ∪ (R₂ \ R₁)) := by
        ext P; simp only [U, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hd_all : Disjoint (R₁ ∩ R₂) ((R₁ \ R₂) ∪ (R₂ \ R₁)) :=
        Finset.disjoint_union_right.mpr ⟨hd1, hd2⟩
      let gP : K[X] → ℝ := fun P => X P (L, monicGenY A₀ B₀ γ (f₀ + S * T) / L) - p P
      have hP1 : ∏ P ∈ R₁, gP P = (∏ P ∈ R₁ ∩ R₂, gP P) * (∏ P ∈ R₁ \ R₂, gP P) := by
        conv_lhs => rw [hR₁_split]
        exact Finset.prod_union hd1
      have hP2 : ∏ P ∈ R₂, gP P = (∏ P ∈ R₁ ∩ R₂, gP P) * (∏ P ∈ R₂ \ R₁, gP P) := by
        conv_lhs => rw [hR₂_split]
        exact Finset.prod_union hd2
      have hprod_sq : (∏ P ∈ R₁ ∩ R₂, gP P) * (∏ P ∈ R₁ ∩ R₂, gP P) = ∏ P ∈ R₁ ∩ R₂, (gP P) ^ 2 := by
        rw [← sq, ← Finset.prod_pow]
      change (∏ P ∈ R₁, gP P) * (∏ P ∈ R₂, gP P) = _
      rw [hP1, hP2]
      rw [show ((∏ P ∈ R₁ ∩ R₂, gP P) * (∏ P ∈ R₁ \ R₂, gP P)) *
          ((∏ P ∈ R₁ ∩ R₂, gP P) * (∏ P ∈ R₂ \ R₁, gP P)) =
        (∏ P ∈ R₁ ∩ R₂, (gP P) ^ 2) *
        ((∏ P ∈ R₁ \ R₂, gP P) * (∏ P ∈ R₂ \ R₁, gP P)) by rw [← hprod_sq]; ring]
      rw [hU_split, Finset.prod_union hd_all, Finset.prod_union hd3]
      congr 1
      · refine Finset.prod_congr rfl fun P hP => ?_
        have hPU : P ∈ U := Finset.mem_union_left _ (Finset.mem_inter.mp hP).1
        have hnd := hdisj_dvd P hPU
        dsimp only [gP, α, β, γ', X]
        by_cases hlow : P ∈ I_low' <;> by_cases hPL : P ∣ L <;>
        by_cases hPQ : P ∣ (monicGenY A₀ B₀ γ (f₀ + S * T) / L)
        · exfalso; exact hnd ⟨hPL, hPQ⟩
        · simp [hP, hlow, hPL, hPQ]; try ring
        · simp [hP, hlow, hPL, hPQ]; try ring
        · simp [hP, hlow, hPL, hPQ]; try ring
        · exfalso; exact hnd ⟨hPL, hPQ⟩
        · simp [hP, hlow, hPL, hPQ]; try ring
        · simp [hP, hlow, hPL, hPQ]; try ring
        · simp [hP, hlow, hPL, hPQ]; try ring
      · congr 1
        · refine Finset.prod_congr rfl fun P hP => ?_
          have hnot : P ∉ R₁ ∩ R₂ := fun h => (Finset.mem_sdiff.mp hP).2 (Finset.mem_inter.mp h).2
          dsimp only [gP, α, β, γ', X]
          by_cases hlow : P ∈ I_low' <;> simp [hnot, hlow] <;> ring
        · refine Finset.prod_congr rfl fun P hP => ?_
          have hnot : P ∉ R₁ ∩ R₂ := fun h => (Finset.mem_sdiff.mp hP).2 (Finset.mem_inter.mp h).1
          dsimp only [gP, α, β, γ', X]
          by_cases hlow : P ∈ I_low' <;> simp [hnot, hlow] <;> ring
    have hmodel_eq :
        ∏ P ∈ U, ((α P + β P) / ((Fintype.card K : ℝ) ^ P.natDegree + 1) + γ' P) =
        if R₁ = R₂ then sieveV p R₁ else 0 := by
      have hterm : ∀ P ∈ U,
          (α P + β P) / ((Fintype.card K : ℝ) ^ P.natDegree + 1) + γ' P =
          if P ∈ R₁ ∩ R₂ then p P * (1 - p P) else 0 := by
        intro P _
        dsimp only [α, β, γ', p]
        by_cases hmem : P ∈ R₁ ∩ R₂ <;> by_cases hlow : P ∈ I_low'
        · simp only [hmem, hlow, ↓reduceIte, twoColorProb]; ring
        · simp only [hmem, hlow, ↓reduceIte]; ring
        · simp only [hmem, hlow, ↓reduceIte, twoColorProb]; ring
        · simp only [hmem, hlow, ↓reduceIte]; ring
      rw [Finset.prod_congr rfl hterm]
      by_cases hEq : R₁ = R₂
      · subst hEq
        rw [ite_eq_left rfl]
        unfold sieveV
        have hUeq : U = R₁ := Finset.union_idempotent R₁
        rw [hUeq]
        refine Finset.prod_congr rfl fun P hP => ?_
        simp [hP]
      · rw [ite_eq_right hEq]
        have hex : ∃ P ∈ U, P ∉ R₁ ∩ R₂ := by
          by_contra hall; push Not at hall
          apply hEq; ext P
          constructor
          · intro h; exact (Finset.mem_inter.mp (hall P (Finset.mem_union_left _ h))).2
          · intro h; exact (Finset.mem_inter.mp (hall P (Finset.mem_union_right _ h))).1
        obtain ⟨P₀, hP₀U, hP₀not⟩ := hex
        exact Finset.prod_eq_zero hP₀U (by simp [hP₀not])
    have hcoef_le3 : ∀ P ∈ U, |α P| + |β P| + |γ' P| ≤ 3 := by
      intro P hPU
      obtain ⟨hp0, hp23⟩ := hp_bounds P (hUsub hPU)
      dsimp only [α, β, γ']
      by_cases hmem : P ∈ R₁ ∩ R₂ <;> by_cases hlow : P ∈ I_low'
      · simp only [hmem, hlow, ↓reduceIte]
        have h1 : |1 - 2 * p P| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have h2 : |(p P) ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
        linarith
      · simp only [hmem, hlow, ↓reduceIte, abs_zero]
        have h1 : |1 - 2 * p P| ≤ 1 := by rw [abs_le]; constructor <;> linarith
        have h2 : |(p P) ^ 2| ≤ 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
        linarith
      · simp only [hmem, hlow, ↓reduceIte, abs_one, abs_neg, abs_of_pos hp0]; linarith
      · simp only [hmem, hlow, ↓reduceIte, abs_one, abs_zero, abs_neg, abs_of_pos hp0]; linarith
    have hUwt : CP20.Divisor.weight U ≤ 2 * Z := by
      dsimp only [U]
      unfold CP20.Divisor.weight at hR₁wt hR₂wt ⊢
      have hunion := Finset.sum_union_inter (s₁ := R₁) (s₂ := R₂) (f := Polynomial.natDegree)
      omega
    have hUcard : U.card ≤ 2 * Z := by
      have h1 : U.card ≤ CP20.Divisor.weight U := by
        calc
          U.card = ∑ _P ∈ U, 1 := by simp
          _ ≤ ∑ P ∈ U, P.natDegree := Finset.sum_le_sum fun P hP => hI_deg1 P (hUsub hP)
      exact le_trans h1 hUwt
    have happrox := gen_two_color_product_approx (A₀ := A₀) (B₀ := B₀) (S := S) (f₀ := f₀) (γ := γ) (m := m) (d := d)
      U hUprops α β γ' (by norm_num : (0 : ℝ) ≤ 3) herr hcoef_le3
      R₀ T₀ hR₀m hR₀sq hT₀m hT₀sq hcop₀ (fun P hP => hdisj₀ P (hUsub hP))
      (fun SA SB hSA hSB hdisj => by
        refine hmom SA SB (hSA.trans hUsub) (hSB.trans hUsub) hdisj ?_
        have hwt_u : CP20.Divisor.weight SA + CP20.Divisor.weight SB ≤ CP20.Divisor.weight U := by
          unfold CP20.Divisor.weight
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_sum_of_subset (Finset.union_subset hSA hSB)
        exact le_trans hwt_u hUwt)
    have hM_congr :
        genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) * (sieveZ X p R₁ (L, Q) * sieveZ X p R₂ (L, Q))) =
        genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) *
            ∏ P ∈ U, (α P * (if P ∣ L then (1 : ℝ) else 0) +
              β P * (if P ∣ Q then (1 : ℝ) else 0) + γ' P)) :=
      genMeasureM_congr fun F hF L hL => by rw [hpt_eq F hF L hL]
    rw [hM_congr, ← hmodel_eq]
    exact happrox.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hUcard) herr)
  have hmain_collapse :
      (1 / (sieveB0 p D) ^ 2) *
        ∑ R₁ ∈ D, ∑ R₂ ∈ D,
          (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
            (sqfDensityCoprime K S (R₀ * T₀) * (if R₁ = R₂ then sieveV p R₁ else 0)) =
      sqfDensityCoprime K S (R₀ * T₀) / sieveB0 p D := by
    have hinner : ∀ R₁ ∈ D,
        ∑ R₂ ∈ D, (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
          (sqfDensityCoprime K S (R₀ * T₀) * (if R₁ = R₂ then sieveV p R₁ else 0)) =
        sqfDensityCoprime K S (R₀ * T₀) * ((sieveB p R₁) ^ 2 / sieveV p R₁) := by
      intro R₁ hR₁
      have hVpos := sieveV_pos (Finset.mem_powerset.mp (hD_sub hR₁)) hp_open
      have hpt : ∀ R₂ ∈ D,
          (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
            (sqfDensityCoprime K S (R₀ * T₀) * (if R₁ = R₂ then sieveV p R₁ else 0)) =
          if R₂ = R₁ then sqfDensityCoprime K S (R₀ * T₀) * ((sieveB p R₁) ^ 2 / sieveV p R₁) else 0 := by
        intro R₂ _
        by_cases hEq : R₂ = R₁
        · subst hEq; simp only [↓reduceIte]; field_simp [hVpos.ne']
        · have hne : R₁ ≠ R₂ := Ne.symm hEq; simp [hEq, hne]
      rw [Finset.sum_congr rfl hpt, Finset.sum_ite_eq' D R₁, ite_eq_left hR₁]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    change (1 / (sieveB0 p D) ^ 2) * (sqfDensityCoprime K S (R₀ * T₀) * sieveB0 p D) = _
    have hB0_ne : sieveB0 p D ≠ 0 := by linarith
    field_simp [hB0_ne]
  have hbv_le : ∀ R ∈ D, |sieveB p R / sieveV p R| ≤ (3 : ℝ) ^ Z := by
    intro R hR
    have hRsub : R ⊆ I := Finset.mem_powerset.mp (hD_sub hR)
    have hRwt : CP20.Divisor.weight R ≤ Z := (Finset.mem_filter.mp hR).2
    have hratio : |sieveB p R / sieveV p R| = ∏ P ∈ R, (1 - p P)⁻¹ := by
      unfold sieveB sieveV
      have hprod_ne : ∏ P ∈ R, p P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P hP => (hp_open P (hRsub hP)).1.ne'
      have h1m_pos : ∀ P ∈ R, 0 < 1 - p P := fun P hP => sub_pos.mpr (hp_open P (hRsub hP)).2
      have hV_eq : ∏ P ∈ R, p P * (1 - p P) = (∏ P ∈ R, p P) * ∏ P ∈ R, (1 - p P) := Finset.prod_mul_distrib
      rw [hV_eq, Finset.prod_neg, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Finset.prod_pos fun P hP => (hp_open P (hRsub hP)).1),
        abs_of_pos (mul_pos (Finset.prod_pos fun P hP => (hp_open P (hRsub hP)).1)
          (Finset.prod_pos h1m_pos)),
        div_mul_eq_div_div, div_self hprod_ne, one_div, Finset.prod_inv_distrib]
    rw [hratio]
    calc
      ∏ P ∈ R, (1 - p P)⁻¹ ≤ ∏ P ∈ R, (3 : ℝ) ^ P.natDegree := by
            refine Finset.prod_le_prod₀ (fun P hP => inv_nonneg.mpr (sub_pos.mpr (hp_open P (hRsub hP)).2).le)
              fun P hP => ?_
            have h1 : (1 - p P)⁻¹ ≤ 3 := by
              rw [inv_le_comm₀ (sub_pos.mpr (hp_open P (hRsub hP)).2) (by norm_num)]
              linarith [(hp_bounds P (hRsub hP)).2]
            exact h1.trans (le_self_pow₀ (by norm_num) (by have := hI_deg1 P (hRsub hP); omega))
      _ = (3 : ℝ) ^ CP20.Divisor.weight R := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ (3 : ℝ) ^ Z := pow_le_pow_right₀ (by norm_num) hRwt
  have hD_card : (D.card : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ Z := by
    have hinj : Set.InjOn CP20.Divisor.block (D : Set (Finset K[X])) := by
      intro R₁ hR₁ R₂ hR₂ hEq
      have hnf : ∀ R ∈ D, normalizedFactors (CP20.Divisor.block R) = R.val := fun R hR => by
        have hRI : R ⊆ I := Finset.mem_powerset.mp (hD_sub hR)
        have hb : CP20.Divisor.block R = R.val.prod := by rw [CP20.Divisor.block, Finset.prod_val]; rfl
        rw [hb, normalizedFactors_prod_eq R.val (fun P hP => (hI_props P (hRI hP)).2)]
        exact (Multiset.map_congr rfl (g := id) (fun P hP => (hI_props P (hRI hP)).1.normalize_eq_self)).trans
          (Multiset.map_id _)
      have h1 : R₁.val = R₂.val := by rw [← hnf R₁ hR₁, ← hnf R₂ hR₂, hEq]
      exact Finset.val_injective h1
    have hsub : D.image CP20.Divisor.block ⊆ (Finset.range (Z + 1)).biUnion (CP20.Divisor.monics K) := by
      intro M hM
      obtain ⟨R, hRD, rfl⟩ := Finset.mem_image.mp hM
      have hRI : R ⊆ I := Finset.mem_powerset.mp (hD_sub hRD)
      have hRwt : CP20.Divisor.weight R ≤ Z := (Finset.mem_filter.mp hRD).2
      have hRm : (CP20.Divisor.block R).Monic := monic_prod_of_monic R id (fun P hP => (hI_props P (hRI hP)).1)
      have hRd : (CP20.Divisor.block R).natDegree = CP20.Divisor.weight R :=
        natDegree_prod_of_monic R id (fun P hP => (hI_props P (hRI hP)).1)
      exact Finset.mem_biUnion.mpr ⟨CP20.Divisor.weight R, Finset.mem_range.mpr (by omega),
        CP20.Divisor.mem_monics.mpr ⟨hRm, hRd⟩⟩
    have hnat : D.card ≤ 2 * Fintype.card K ^ Z := by
      calc
        D.card = (D.image CP20.Divisor.block).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.range (Z + 1)).biUnion (CP20.Divisor.monics K)).card := Finset.card_le_card hsub
        _ ≤ ∑ t ∈ Finset.range (Z + 1), (CP20.Divisor.monics K t).card := Finset.card_biUnion_le
        _ = ∑ t ∈ Finset.range (Z + 1), Fintype.card K ^ t :=
              Finset.sum_congr rfl fun t _ => CP20.Divisor.card_monics K t
        _ ≤ 2 * Fintype.card K ^ Z := sum_pow_range_le_two_mul hq Z
    exact_mod_cast hnat
  have hdiff_bound :
      genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
        (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) * sieveWeight X p D (L, Q)) -
      sqfDensityCoprime K S (R₀ * T₀) / sieveB0 p D ≤
      (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err := by
    rw [hexpand, ← hmain_collapse, ← mul_sub]
    have hinv_le1 : 1 / (sieveB0 p D) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    have hsub_sum :
        (∑ R₁ ∈ D, ∑ R₂ ∈ D,
          (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
            genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
              (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) * (sieveZ X p R₁ (L, Q) * sieveZ X p R₂ (L, Q)))) -
        (∑ R₁ ∈ D, ∑ R₂ ∈ D,
          (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
            (sqfDensityCoprime K S (R₀ * T₀) * (if R₁ = R₂ then sieveV p R₁ else 0))) ≤
        (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err := by
      rw [← Finset.sum_sub_distrib]
      calc
        ∑ R₁ ∈ D, _
            = ∑ R₁ ∈ D, ∑ R₂ ∈ D,
                (sieveB p R₁ / sieveV p R₁) * (sieveB p R₂ / sieveV p R₂) *
                  (genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
                    (if R₀ ∣ L ∧ T₀ ∣ Q then (1 : ℝ) else 0) *
                      (sieveZ X p R₁ (L, Q) * sieveZ X p R₂ (L, Q))) -
                    sqfDensityCoprime K S (R₀ * T₀) * (if R₁ = R₂ then sieveV p R₁ else 0)) := by
              refine Finset.sum_congr rfl fun R₁ _ => ?_
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun R₂ _ => by ring
        _ ≤ ∑ R₁ ∈ D, ∑ R₂ ∈ D, ((3 : ℝ) ^ (4 * Z) * err) := by
              refine Finset.sum_le_sum fun R₁ hR₁ => Finset.sum_le_sum fun R₂ hR₂ => ?_
              refine (le_abs_self _).trans ?_
              rw [abs_mul, abs_mul]
              have h12 := mul_le_mul (hbv_le R₁ hR₁) (hbv_le R₂ hR₂) (abs_nonneg _) (by positivity)
              have h123 := mul_le_mul h12 (hpair_approx R₁ hR₁ R₂ hR₂) (abs_nonneg _) (by positivity)
              have hpow : (3 : ℝ) ^ Z * (3 : ℝ) ^ Z * ((3 : ℝ) ^ (2 * Z) * err) =
                  (3 : ℝ) ^ (4 * Z) * err := by
                rw [← mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
              linarith
        _ = (D.card : ℝ) ^ 2 * ((3 : ℝ) ^ (4 * Z) * err) := by
              simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
        _ ≤ (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * ((3 : ℝ) ^ (4 * Z) * err) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hD_card 2) (by positivity)
        _ = (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err := by ring
    calc
      (1 / (sieveB0 p D) ^ 2) * _
          ≤ (1 / (sieveB0 p D) ^ 2) * ((2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err) :=
            mul_le_mul_of_nonneg_left hsub_sum (by positivity)
      _ ≤ 1 * ((2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err) :=
            mul_le_mul_of_nonneg_right hinv_le1 (by positivity)
      _ = (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err := one_mul _
  linarith

omit [Fintype K] [CharP K 2] in
/-- Removing a finite set `Pset` of primes from a product of factors `≥ 1/3` increases it
by at most `3 ^ Pset.card`. -/
lemma prod_sdiff_le_three_pow_mul_prod {U Pset : Finset K[X]} {f : K[X] → ℝ}
    (hf : ∀ P ∈ U, (1 : ℝ) / 3 ≤ f P) :
    ∏ P ∈ U \ Pset, f P ≤ (3 : ℝ) ^ Pset.card * ∏ P ∈ U, f P := by
  have hsplit : ∏ P ∈ U, f P = (∏ P ∈ U \ Pset, f P) * (∏ P ∈ U ∩ Pset, f P) := by
    have hdisj : Disjoint (U \ Pset) (U ∩ Pset) :=
      Finset.disjoint_left.mpr fun P h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
    rw [← Finset.prod_union hdisj, Finset.sdiff_union_inter]
  have hinter_ge : ((1 : ℝ) / 3) ^ Pset.card ≤ ∏ P ∈ U ∩ Pset, f P := by
    calc
      ((1 : ℝ) / 3) ^ Pset.card
          ≤ ((1 : ℝ) / 3) ^ (U ∩ Pset).card :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (Finset.card_le_card Finset.inter_subset_right)
      _ = ∏ _P ∈ U ∩ Pset, ((1 : ℝ) / 3) := by rw [Finset.prod_const]
      _ ≤ ∏ P ∈ U ∩ Pset, f P :=
            Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun P hP => hf P (Finset.mem_inter.mp hP).1)
  have hsdiff_nn : 0 ≤ ∏ P ∈ U \ Pset, f P :=
    Finset.prod_nonneg fun P hP => by linarith [hf P (Finset.mem_sdiff.mp hP).1]
  have h1 : (∏ P ∈ U \ Pset, f P) * ((1 : ℝ) / 3) ^ Pset.card ≤ ∏ P ∈ U, f P := by
    rw [hsplit]; exact mul_le_mul_of_nonneg_left hinter_ge hsdiff_nn
  have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) Pset.card)
  have hcancel : (3 : ℝ) ^ Pset.card * ((1 : ℝ) / 3) ^ Pset.card = 1 := by
    rw [← mul_pow]; norm_num
  have hrew : (3 : ℝ) ^ Pset.card * ((∏ P ∈ U \ Pset, f P) * ((1 : ℝ) / 3) ^ Pset.card) =
      ∏ P ∈ U \ Pset, f P := by
    calc
      (3 : ℝ) ^ Pset.card * ((∏ P ∈ U \ Pset, f P) * ((1 : ℝ) / 3) ^ Pset.card)
          = (∏ P ∈ U \ Pset, f P) * ((3 : ℝ) ^ Pset.card * ((1 : ℝ) / 3) ^ Pset.card) := by ring
      _ = ∏ P ∈ U \ Pset, f P := by rw [hcancel, mul_one]
  linarith

omit [CharP K 2] in
private lemma gen_sieve_transfer_err_le {C₈ : ℝ} (hC₈ : 0 < C₈) {m n W D_max Z dS j : ℕ}
    (hn1 : 1 ≤ n) (hW1 : 1 ≤ W) (hjZ : j ≤ Z) (hjn : j + 1 ≤ m)
    (hm_half : n ≤ 2 * m) (hm1 : 1 ≤ m) (hZ_def : Z = m / 10 ^ 7)
    (hD3Z : D_max + 3 * Z ≤ m / 10 ^ 6)
    (hpow12 : (m : ℝ) ^ (12 : ℕ) ≤ (Fintype.card K : ℝ) ^ ((m : ℝ) / 500))
    {cardLow : ℕ} (hcard_le_nat : cardLow ≤ (irreduciblesUpTo K j).card) :
    let err19 : ℝ := C₈ * (Fintype.card K : ℝ) ^ ((D_max : ℝ) - (m : ℝ) / 100) +
      (6 : ℝ) ^ dS * (3 : ℝ) ^ (3 * Z) * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 2)
    let err_atom : ℝ := (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err19
    (1 + 2 * (cardLow : ℝ)) * err_atom ≤
      40 * (C₈ + (6 : ℝ) ^ dS) * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 := by
  intro err19 err_atom
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have herr19_nn : 0 ≤ err19 := by positivity
  have hcard_le : (cardLow : ℝ) ≤ 2 * (Fintype.card K : ℝ) ^ j := by
    exact_mod_cast (le_trans hcard_le_nat (card_irreduciblesUpTo_le (K := K) j))
  have hq_j_le : (Fintype.card K : ℝ) ^ j ≤ (Fintype.card K : ℝ) ^ Z :=
    pow_le_pow_right₀ (by linarith) hjZ
  have h12_le : 1 + 2 * (cardLow : ℝ) ≤ 5 * (Fintype.card K : ℝ) ^ Z := by
    have h1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) ^ Z := one_le_pow₀ (by linarith)
    linarith
  have h3_le_q2 : (3 : ℝ) ≤ (Fintype.card K : ℝ) ^ (2 : ℕ) := by nlinarith
  have h3_4Z : (3 : ℝ) ^ (4 * Z) ≤ (Fintype.card K : ℝ) ^ (8 * Z) := by
    calc
      (3 : ℝ) ^ (4 * Z) ≤ ((Fintype.card K : ℝ) ^ (2 : ℕ)) ^ (4 * Z) :=
        pow_le_pow_left₀ (by norm_num) h3_le_q2 _
      _ = (Fintype.card K : ℝ) ^ (8 * Z) := by rw [← pow_mul]; congr 1; omega
  have h3_3Z : (3 : ℝ) ^ (3 * Z) ≤ (Fintype.card K : ℝ) ^ (6 * Z) := by
    calc
      (3 : ℝ) ^ (3 * Z) ≤ ((Fintype.card K : ℝ) ^ (2 : ℕ)) ^ (3 * Z) :=
        pow_le_pow_left₀ (by norm_num) h3_le_q2 _
      _ = (Fintype.card K : ℝ) ^ (6 * Z) := by rw [← pow_mul]; congr 1; omega
  have herr19_le : err19 ≤ (C₈ + (6 : ℝ) ^ dS) * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 200) := by
    dsimp only [err19]
    have hD_le : (D_max : ℝ) ≤ (m : ℝ) / 1000 := by
      have : D_max ≤ m / 1000 := by omega
      have h1 : (D_max : ℝ) ≤ ((m / 1000 : ℕ) : ℝ) := by exact_mod_cast this
      have h2 : ((m / 1000 : ℕ) : ℝ) ≤ (m : ℝ) / 1000 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self m 1000
      linarith
    have h1 : (Fintype.card K : ℝ) ^ ((D_max : ℝ) - (m : ℝ) / 100) ≤
        (Fintype.card K : ℝ) ^ (-(m : ℝ) / 200) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h6Z_le : (6 * Z : ℝ) ≤ (m : ℝ) / 1000 := by
      have : 6 * Z ≤ m / 1000 := by omega
      have h1' : ((6 * Z : ℕ) : ℝ) ≤ ((m / 1000 : ℕ) : ℝ) := by exact_mod_cast this
      have h2' : ((m / 1000 : ℕ) : ℝ) ≤ (m : ℝ) / 1000 := by
        rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self m 1000
      push_cast at h1'; linarith
    have h2 : (3 : ℝ) ^ (3 * Z) * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 2) ≤
        (Fintype.card K : ℝ) ^ (-(m : ℝ) / 200) := by
      calc
        (3 : ℝ) ^ (3 * Z) * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 2)
            ≤ (Fintype.card K : ℝ) ^ (6 * Z) * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right h3_3Z (by positivity)
        _ = (Fintype.card K : ℝ) ^ (((6 * Z : ℕ) : ℝ) + (-(m : ℝ) / 2)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hq_pos]
        _ ≤ (Fintype.card K : ℝ) ^ (-(m : ℝ) / 200) := by
              apply Real.rpow_le_rpow_of_exponent_le (by linarith); push_cast; linarith
    have h1' := mul_le_mul_of_nonneg_left h1 hC₈.le
    have h2' := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (6 : ℝ) ^ dS)
    linarith
  have hZ11_le : (11 * Z : ℝ) ≤ (m : ℝ) / 1000 := by
    have : 11 * Z ≤ m / 1000 := by omega
    have h1' : ((11 * Z : ℕ) : ℝ) ≤ ((m / 1000 : ℕ) : ℝ) := by exact_mod_cast this
    have h2' : ((m / 1000 : ℕ) : ℝ) ≤ (m : ℝ) / 1000 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self m 1000
    push_cast at h1'; linarith
  have htot_exp :
      (1 + 2 * (cardLow : ℝ)) * err_atom ≤ 20 * (C₈ + (6 : ℝ) ^ dS) * ((m : ℝ) ^ (12 : ℕ))⁻¹ := by
    dsimp only [err_atom]
    have hpre : (1 + 2 * (cardLow : ℝ)) * ((2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z)) ≤
        20 * (Fintype.card K : ℝ) ^ (11 * Z) := by
      have hsq : (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 = 4 * (Fintype.card K : ℝ) ^ (2 * Z) := by
        rw [mul_pow, ← pow_mul, mul_comm Z 2]; norm_num
      rw [hsq]
      calc
        (1 + 2 * (cardLow : ℝ)) * (4 * (Fintype.card K : ℝ) ^ (2 * Z) * (3 : ℝ) ^ (4 * Z))
            ≤ (5 * (Fintype.card K : ℝ) ^ Z) * (4 * (Fintype.card K : ℝ) ^ (2 * Z) * (Fintype.card K : ℝ) ^ (8 * Z)) :=
              mul_le_mul h12_le (mul_le_mul_of_nonneg_left h3_4Z (by positivity)) (by positivity) (by positivity)
        _ = 20 * ((Fintype.card K : ℝ) ^ Z * (Fintype.card K : ℝ) ^ (2 * Z) * (Fintype.card K : ℝ) ^ (8 * Z)) := by ring
        _ = 20 * (Fintype.card K : ℝ) ^ (11 * Z) := by rw [← pow_add, ← pow_add]; congr 2; omega
    have hq_comb : (Fintype.card K : ℝ) ^ (11 * Z) * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 200) ≤
        ((m : ℝ) ^ (12 : ℕ))⁻¹ := by
      calc
        (Fintype.card K : ℝ) ^ (11 * Z) * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 200)
            = (Fintype.card K : ℝ) ^ (((11 * Z : ℕ) : ℝ) + (-(m : ℝ) / 200)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_add hq_pos]
        _ ≤ (Fintype.card K : ℝ) ^ (-(m : ℝ) / 500) := by
              apply Real.rpow_le_rpow_of_exponent_le (by linarith); push_cast; linarith
        _ = ((Fintype.card K : ℝ) ^ ((m : ℝ) / 500))⁻¹ := by
              rw [← Real.rpow_neg hq_pos.le]; congr 1; ring
        _ ≤ ((m : ℝ) ^ (12 : ℕ))⁻¹ := inv_anti₀ (by positivity) hpow12
    calc
      (1 + 2 * (cardLow : ℝ)) * ((2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err19)
          = ((1 + 2 * (cardLow : ℝ)) * ((2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z))) * err19 := by ring
      _ ≤ (20 * (Fintype.card K : ℝ) ^ (11 * Z)) *
            ((C₈ + (6 : ℝ) ^ dS) * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 200)) :=
            mul_le_mul hpre herr19_le herr19_nn (by positivity)
      _ = 20 * (C₈ + (6 : ℝ) ^ dS) *
            ((Fintype.card K : ℝ) ^ (11 * Z) * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 200)) := by ring
      _ ≤ 20 * (C₈ + (6 : ℝ) ^ dS) * ((m : ℝ) ^ (12 : ℕ))⁻¹ :=
            mul_le_mul_of_nonneg_left hq_comb (by positivity)
  have hinv_le : ((m : ℝ) ^ (12 : ℕ))⁻¹ ≤
      2 * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 := by
    have hj1_le_m : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hjn
    have hlogj_nn : 0 ≤ Real.log ((j : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hW_ge1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
    have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hn_le_2m : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm_half
    have h1 : ((m : ℝ) ^ (12 : ℕ))⁻¹ ≤ 1 / ((m : ℝ) ^ (3 : ℕ)) := by
      rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hm_ge1 (by decide))
    have h2 : 1 / ((m : ℝ) ^ (3 : ℕ)) ≤ 2 * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : ((j : ℝ) + 1) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hj1_le_m 2
      have hstep2 : (1 : ℝ) ≤ 2 * ((W : ℝ) / (n : ℝ)) * (m : ℝ) := by
        rw [show 2 * ((W : ℝ) / (n : ℝ)) * (m : ℝ) = (W : ℝ) * (2 * (m : ℝ)) / (n : ℝ) by ring,
          le_div_iff₀ hn_pos, one_mul]
        calc (n : ℝ) ≤ 2 * (m : ℝ) := hn_le_2m
          _ = 1 * (2 * (m : ℝ)) := (one_mul _).symm
          _ ≤ (W : ℝ) * (2 * (m : ℝ)) := mul_le_mul_of_nonneg_right hW_ge1 (by positivity)
      have hm3 : 2 * ((W : ℝ) / (n : ℝ)) * (m : ℝ) ^ (3 : ℕ) =
          (2 * ((W : ℝ) / (n : ℝ)) * (m : ℝ)) * (m : ℝ) ^ 2 := by ring
      rw [hm3]
      calc
        1 * ((j : ℝ) + 1) ^ 2 ≤ 1 * (m : ℝ) ^ 2 := by linarith
        _ ≤ (2 * ((W : ℝ) / (n : ℝ)) * (m : ℝ)) * (m : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hstep2 (sq_nonneg _)
    have h3 : 2 * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2 ≤
        2 * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    exact (h1.trans h2).trans h3
  calc
    (1 + 2 * (cardLow : ℝ)) * err_atom
        ≤ 20 * (C₈ + (6 : ℝ) ^ dS) * ((m : ℝ) ^ (12 : ℕ))⁻¹ := htot_exp
    _ ≤ 20 * (C₈ + (6 : ℝ) ^ dS) *
          (2 * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = 40 * (C₈ + (6 : ℝ) ^ dS) * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 := by ring

set_option maxHeartbeats 400000 in
/-- **Step D (`gen_two_color_sieve_bound_eq20`)**:
For all sufficiently large `n`, every `γ ≠ 0`, every admissible `f₀ ∈ polyBox K γ n`,
every `1 ≤ d ≤ D_max`, and every `0 ≤ j ≤ W`,
`genMeasureM ... (no upper-band event and at most one low event of degree ≤ j) ≤
  C₂₀ * (W / n) * (1 + log(j + 1)) / (j + 1)^2`. -/
theorem gen_two_color_sieve_bound_eq20 {A₀ B₀ S : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0) (hSmon : S.Monic)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    (hCorr : GeneralCorrelationHyp K A₀ B₀ S) (J : ℕ) :
    let c_ceil : ℕ := S.natDegree + J + (A₀.natDegree + 1) / 2
    ∃ C₂₀ : ℝ, 0 < C₂₀ ∧ ∃ N₂₀ : ℕ, ∀ n : ℕ, N₂₀ ≤ n →
      ∀ γ : K, γ ≠ 0 → ∀ f₀ ∈ polyBox K γ n, IsCoprime (A₀ * f₀ ^ 2 + B₀) S →
      let m := n - S.natDegree - J
      let W := genW n
      let D_max := 2 * W + c_ceil
      let R0 := innerR0 m
      ∀ d : ℕ, 1 ≤ d → d ≤ D_max → ∀ j : ℕ, j ≤ W →
        genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          if (∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L) ∧
              ((irreduciblesUpTo K j).filter (fun P => P ∣ L ∨ P ∣ Q)).card ≤ 1
          then (1 : ℝ) else 0) ≤
          C₂₀ * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 := by
  intro c_ceil
  obtain ⟨C₈, hC₈, N₈, hunif8⟩ := hCorr.unif_eq8 J
  obtain ⟨N₀, hparams⟩ := genParams_eventually K A₀ B₀ S J
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by linarith
  set cS_fac : ℝ := (3 : ℝ) ^ (2 * (CP20.Divisor.primes S).card)
  set C_main : ℝ := 2 * cS_fac * (74 * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)))
  set C_err : ℝ := 40 * (C₈ + (6 : ℝ) ^ S.natDegree)
  set C₂₀ : ℝ := C_main + C_err
  have hC₂₀_pos : 0 < C₂₀ := by dsimp only [C₂₀, C_main, C_err, cS_fac]; positivity
  refine ⟨C₂₀, hC₂₀_pos, max N₈ N₀, fun n hn γ hγ f₀ hf₀ hadm d hd1 hdD j hjW => ?_⟩
  have hn8 : N₈ ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨_, _, hm2, hm_half, hSJ_n, hdegB, _, hW1, _, hcW, _, _, _, _, hZ1, _, h4WR0Z, _,
    hD3Z, h3Z1000, h3WR0, _, hDm, hR0_real, hpow12, _⟩ := hparams n hn0
  set m := n - S.natDegree - J
  set W := genW n
  set D_max := 2 * W + c_ceil
  set Z := innerZ m
  set R0 := innerR0 m
  set Pset := CP20.Divisor.primes S
  set I_low := (irreduciblesUpTo K j) \ Pset
  set I_up := (upperBandPrimes K W R0) \ Pset
  have hSm : S.natDegree + m ≤ n := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hdisj_bands : Disjoint I_low I_up := by
    rw [Finset.disjoint_left]
    intro P hPl hPu
    have h1 := (mem_irreduciblesUpTo.mp (Finset.mem_sdiff.mp hPl).1).2.2.2
    have h2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hPu).1).2
    omega
  have hI_low_props : ∀ P ∈ I_low, P.Monic ∧ Irreducible P ∧ IsCoprime P S := by
    intro P hP
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hP
    obtain ⟨hPm, hPi, _, _⟩ := mem_irreduciblesUpTo.mp h1
    refine ⟨hPm, hPi, (isCoprime_iff_forall_primes_not_dvd hSmon.ne_zero).mpr fun Q hQS hQP => ?_⟩
    have hQ := (CP20.Divisor.mem_primes hSmon.ne_zero).mp hQS
    exact h2 (gen_eq_of_monic_irred_dvd hQ.2.1 hQ.1 hPm hPi hQP ▸ hQS)
  have hI_up_props : ∀ P ∈ I_up, P.Monic ∧ Irreducible P ∧ IsCoprime P S := by
    intro P hP
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hP
    obtain ⟨hPm, hPi, _, _⟩ := mem_irreduciblesUpTo.mp (Finset.mem_filter.mp h1).1
    refine ⟨hPm, hPi, (isCoprime_iff_forall_primes_not_dvd hSmon.ne_zero).mpr fun Q hQS hQP => ?_⟩
    have hQ := (CP20.Divisor.mem_primes hSmon.ne_zero).mp hQS
    exact h2 (gen_eq_of_monic_irred_dvd hQ.2.1 hQ.1 hPm hPi hQP ▸ hQS)
  -- On every `F ∈ polyClass K S f₀ m`, `monicGenY F` is coprime to `S`, so primes in `Pset` never divide `L` or `Q`!
  have hcongr_coprime :
      genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
        if (∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L) ∧
            ((irreduciblesUpTo K j).filter (fun P => P ∣ L ∨ P ∣ Q)).card ≤ 1
        then (1 : ℝ) else 0) =
      genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
        if (∀ P ∈ I_up, ¬ P ∣ L) ∧ (I_low.filter (fun P => P ∣ L ∨ P ∣ Q)).card ≤ 1
        then (1 : ℝ) else 0) := by
    refine genMeasureM_congr fun F hF L hL => ?_
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hF
    have hFbox := polyClass_subset_polyBox hSmon hf₀ hSm (Finset.mem_image.mpr ⟨T, hT, rfl⟩)
    have hcopY := isCoprime_quad_of_mem_polyClass (T := T) hadm
    obtain ⟨_, _, _, _, hcopM⟩ := monicGenY_props hA₀ hW₀ hS_bad hγ hdegB hFbox hcopY
    obtain ⟨hLm, hLdvd⟩ := Finset.mem_filter.mp hL
    have hmulLQ := EuclideanDomain.mul_div_cancel' (CP20.Divisor.mem_monics.mp hLm).1.ne_zero hLdvd
    have hnoS : ∀ P ∈ Pset, ¬ P ∣ L ∧ ¬ P ∣ (monicGenY A₀ B₀ γ (f₀ + S * T) / L) := by
      intro P hPS
      have hPnotM := (isCoprime_iff_forall_primes_not_dvd hSmon.ne_zero).mp hcopM P hPS
      exact ⟨fun h => hPnotM (h.trans hLdvd),
        fun h => hPnotM (by rw [← hmulLQ]; exact dvd_mul_of_dvd_right h L)⟩
    have hup_iff : (∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L) ↔ (∀ P ∈ I_up, ¬ P ∣ L) := by
      constructor
      · intro h P hP; exact h P (Finset.mem_sdiff.mp hP).1
      · intro h P hP
        by_cases hPS : P ∈ Pset
        · exact (hnoS P hPS).1
        · exact h P (Finset.mem_sdiff.mpr ⟨hP, hPS⟩)
    have hlow_eq : (irreduciblesUpTo K j).filter (fun P => P ∣ L ∨ P ∣ (monicGenY A₀ B₀ γ (f₀ + S * T) / L)) =
        I_low.filter (fun P => P ∣ L ∨ P ∣ (monicGenY A₀ B₀ γ (f₀ + S * T) / L)) := by
      ext P; simp only [I_low, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, fun hPS => ?_⟩, h2⟩
        rcases h2 with hPL | hPQ
        · exact (hnoS P hPS).1 hPL
        · exact (hnoS P hPS).2 hPQ
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    rw [hlow_eq]
    split_ifs with h1 h2 h3
    · rfl
    · exfalso; exact h2 ⟨hup_iff.mp h1.1, h1.2⟩
    · exfalso; exact h1 ⟨hup_iff.mpr h3.1, h3.2⟩
    · rfl
  rw [hcongr_coprime]
  let err19 : ℝ := C₈ * (Fintype.card K : ℝ) ^ ((D_max : ℝ) - (m : ℝ) / 100) +
    (6 : ℝ) ^ S.natDegree * (3 : ℝ) ^ (3 * Z) * (Fintype.card K : ℝ) ^ (-(m : ℝ) / 2)
  have herr19_nn : 0 ≤ err19 := by positivity
  -- Verify `hmom` for any `(R₀, T₀)` coprime to `S` with `deg R₀ + deg T₀ ≤ Z`
  have hmom_gen : ∀ (R₀ T₀ : K[X]), R₀.Monic → Squarefree R₀ → IsCoprime R₀ S →
      T₀.Monic → Squarefree T₀ → IsCoprime T₀ S →
      IsCoprime R₀ T₀ → R₀.natDegree + T₀.natDegree ≤ Z →
      ∀ (I_low' : Finset K[X]), I_low' ⊆ I_low →
      (∀ P ∈ I_low' ∪ I_up, ¬ P ∣ R₀ ∧ ¬ P ∣ T₀) →
      ∀ (SA SB : Finset K[X]), SA ⊆ I_low' ∪ I_up → SB ⊆ I_low' ∪ I_up →
      Disjoint SA SB → CP20.Divisor.weight SA + CP20.Divisor.weight SB ≤ 2 * Z →
      |genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          if (R₀ * CP20.Divisor.block SA) ∣ L ∧ (T₀ * CP20.Divisor.block SB) ∣ Q then (1 : ℝ) else 0) -
        sqfDensityCoprime K S ((R₀ * CP20.Divisor.block SA) * (T₀ * CP20.Divisor.block SB))| ≤ err19 := by
    intro R₀ T₀ hR₀m hR₀sq hR₀copS hT₀m hT₀sq hT₀copS hcop₀ hdeg₀ I_low' hI_low'_sub hdisj₀
      SA SB hSA hSB hdisjAB hwtAB
    have hI'_props : ∀ P ∈ I_low' ∪ I_up, P.Monic ∧ Irreducible P ∧ IsCoprime P S := fun P hP =>
      (Finset.mem_union.mp hP).elim (fun h => hI_low_props P (hI_low'_sub h)) (hI_up_props P)
    have hSAm : (CP20.Divisor.block SA).Monic := monic_prod_of_monic SA id (fun P hP => (hI'_props P (hSA hP)).1)
    have hSBm : (CP20.Divisor.block SB).Monic := monic_prod_of_monic SB id (fun P hP => (hI'_props P (hSB hP)).1)
    have hSAd : (CP20.Divisor.block SA).natDegree = CP20.Divisor.weight SA :=
      natDegree_prod_of_monic SA id (fun P hP => (hI'_props P (hSA hP)).1)
    have hSBd : (CP20.Divisor.block SB).natDegree = CP20.Divisor.weight SB :=
      natDegree_prod_of_monic SB id (fun P hP => (hI'_props P (hSB hP)).1)
    have hblk_sq : ∀ Bset : Finset K[X], (∀ P ∈ Bset, P.Monic ∧ Irreducible P) →
        Squarefree (CP20.Divisor.block Bset) := by
      intro Bset hB
      have hBm : (CP20.Divisor.block Bset).Monic := monic_prod_of_monic Bset id (fun P hP => (hB P hP).1)
      have hb : CP20.Divisor.block Bset = Bset.val.prod := by rw [CP20.Divisor.block, Finset.prod_val]; rfl
      have hnf : normalizedFactors (CP20.Divisor.block Bset) = Bset.val := by
        rw [hb, normalizedFactors_prod_eq Bset.val (fun P hP => (hB P hP).2)]
        exact (Multiset.map_congr rfl (g := id) (fun P hP => (hB P hP).1.normalize_eq_self)).trans
          (Multiset.map_id _)
      exact (squarefree_iff_nodup_normalizedFactors hBm.ne_zero).mpr (hnf.symm ▸ Bset.nodup)
    have hSAsq := hblk_sq SA (fun P hP => ⟨(hI'_props P (hSA hP)).1, (hI'_props P (hSA hP)).2.1⟩)
    have hSBsq := hblk_sq SB (fun P hP => ⟨(hI'_props P (hSB hP)).1, (hI'_props P (hSB hP)).2.1⟩)
    have hSAcopS : IsCoprime (CP20.Divisor.block SA) S :=
      IsCoprime.prod_left fun P hP => (hI'_props P (hSA hP)).2.2
    have hSBcopS : IsCoprime (CP20.Divisor.block SB) S :=
      IsCoprime.prod_left fun P hP => (hI'_props P (hSB hP)).2.2
    have hcop_block : ∀ (R : K[X]) (Bset : Finset K[X]), (∀ P ∈ Bset, Irreducible P ∧ ¬ P ∣ R) →
        IsCoprime R (CP20.Divisor.block Bset) := fun R Bset hRB =>
      IsCoprime.prod_right fun P hP => ((hRB P hP).1.coprime_iff_not_dvd.mpr (hRB P hP).2).symm
    have hcopR₀SA := hcop_block R₀ SA (fun P hP => ⟨(hI'_props P (hSA hP)).2.1, (hdisj₀ P (hSA hP)).1⟩)
    have hcopR₀SB := hcop_block R₀ SB (fun P hP => ⟨(hI'_props P (hSB hP)).2.1, (hdisj₀ P (hSB hP)).1⟩)
    have hcopT₀SA := hcop_block T₀ SA (fun P hP => ⟨(hI'_props P (hSA hP)).2.1, (hdisj₀ P (hSA hP)).2⟩)
    have hcopT₀SB := hcop_block T₀ SB (fun P hP => ⟨(hI'_props P (hSB hP)).2.1, (hdisj₀ P (hSB hP)).2⟩)
    have hcopSASB : IsCoprime (CP20.Divisor.block SA) (CP20.Divisor.block SB) := by
      unfold CP20.Divisor.block
      refine IsCoprime.prod_left fun P hPA => IsCoprime.prod_right fun Q hQB => ?_
      refine (hI'_props P (hSA hPA)).2.1.coprime_iff_not_dvd.mpr fun hPQ => ?_
      exact Finset.disjoint_left.mp hdisjAB hPA
        (gen_eq_of_monic_irred_dvd (hI'_props P (hSA hPA)).1 (hI'_props P (hSA hPA)).2.1
          (hI'_props Q (hSB hQB)).1 (hI'_props Q (hSB hQB)).2.1 hPQ ▸ hQB)
    set A := R₀ * CP20.Divisor.block SA
    set B := T₀ * CP20.Divisor.block SB
    have hAm : A.Monic := hR₀m.mul hSAm
    have hBm : B.Monic := hT₀m.mul hSBm
    have hAsq : Squarefree A := gen_squarefree_mul_of_coprime hR₀sq hSAsq hcopR₀SA
    have hBsq : Squarefree B := gen_squarefree_mul_of_coprime hT₀sq hSBsq hcopT₀SB
    have hAcopS : IsCoprime A S := hR₀copS.mul_left hSAcopS
    have hBcopS : IsCoprime B S := hT₀copS.mul_left hSBcopS
    have hcopAB : IsCoprime A B := (hcop₀.mul_right hcopR₀SB).mul_left (hcopT₀SA.symm.mul_right hcopSASB)
    have hdegA : A.natDegree = R₀.natDegree + CP20.Divisor.weight SA := by
      rw [natDegree_mul hR₀m.ne_zero hSAm.ne_zero, hSAd]
    have hdegB' : B.natDegree = T₀.natDegree + CP20.Divisor.weight SB := by
      rw [natDegree_mul hT₀m.ne_zero hSBm.ne_zero, hSBd]
    have hdegAB : A.natDegree + B.natDegree ≤ 3 * Z := by omega
    have hAB_deg : (A * B).natDegree ≤ m / 1000 := by
      rw [natDegree_mul hAm.ne_zero hBm.ne_zero]; omega
    exact gen_two_color_moment_eq19 hA₀ hW₀ hSmon hS_bad hC₈ hγ hd1 hdD hdegB hSm hf₀ hadm
      hAm hAsq hAcopS hBm hBsq hBcopS hcopAB hdegAB
      (hunif8 n (d + B.natDegree) hn8 (by omega) (by omega) γ hγ f₀ hf₀ hadm (A * B)
        (hAm.mul hBm) (gen_squarefree_mul_of_coprime hAsq hBsq hcopAB) (hAcopS.mul_left hBcopS) hAB_deg)
  -- Pointwise decomposition into 0 low events + ∑_{P₀ ∈ I_low} (1 low event at P₀)
  let evAll : K[X] → K[X] → ℝ := fun L Q =>
    if (∀ P ∈ I_up, ¬ P ∣ L) ∧ (I_low.filter (fun P => P ∣ L ∨ P ∣ Q)).card ≤ 1 then 1 else 0
  let ev0 : K[X] → K[X] → ℝ := fun L Q =>
    (if (1 : K[X]) ∣ L ∧ (1 : K[X]) ∣ Q then (1 : ℝ) else 0) *
      (if ∀ P ∈ I_low ∪ I_up,
        (if P ∈ I_low then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
         else (if P ∣ L then 1 else 0)) = 0 then (1 : ℝ) else 0)
  let ev1L : K[X] → K[X] → K[X] → ℝ := fun P₀ L Q =>
    (if P₀ ∣ L ∧ (1 : K[X]) ∣ Q then (1 : ℝ) else 0) *
      (if ∀ P ∈ I_low.erase P₀ ∪ I_up,
        (if P ∈ I_low.erase P₀ then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
         else (if P ∣ L then 1 else 0)) = 0 then (1 : ℝ) else 0)
  let ev1Q : K[X] → K[X] → K[X] → ℝ := fun P₀ L Q =>
    (if (1 : K[X]) ∣ L ∧ P₀ ∣ Q then (1 : ℝ) else 0) *
      (if ∀ P ∈ I_low.erase P₀ ∪ I_up,
        (if P ∈ I_low.erase P₀ then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
         else (if P ∣ L then 1 else 0)) = 0 then (1 : ℝ) else 0)
  have hpt_decomp : ∀ L Q : K[X],
      evAll L Q ≤ ev0 L Q + ∑ P₀ ∈ I_low, (ev1L P₀ L Q + ev1Q P₀ L Q) := by
    intro L Q
    have hnn0 : 0 ≤ ev0 L Q := by dsimp only [ev0]; split_ifs <;> norm_num
    have hnn1 : ∀ P₀, 0 ≤ ev1L P₀ L Q + ev1Q P₀ L Q := fun P₀ => by
      dsimp only [ev1L, ev1Q]; split_ifs <;> norm_num
    dsimp only [evAll]
    split_ifs with hall
    · rcases hall with ⟨hno_up, hcard_le1⟩
      by_cases h0 : (I_low.filter (fun P => P ∣ L ∨ P ∣ Q)).card = 0
      · have hemp : ∀ P ∈ I_low, ¬ P ∣ L ∧ ¬ P ∣ Q := by
          intro P hP
          have hnot : P ∉ I_low.filter (fun P => P ∣ L ∨ P ∣ Q) := by
            rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty P
          simp only [Finset.mem_filter, hP, true_and, not_or] at hnot
          exact hnot
        have hev0_1 : ev0 L Q = 1 := by
          dsimp only [ev0]; simp only [one_dvd, and_self, ↓reduceIte, one_mul]
          rw [ite_eq_left]
          intro P hP
          rcases Finset.mem_union.mp hP with hPl | hPu
          · have ⟨h1, h2⟩ := hemp P hPl; simp [hPl, h1, h2]
          · have hnot : P ∉ I_low := Finset.disjoint_right.mp hdisj_bands hPu
            simp [hnot, hno_up P hPu]
        have hsum_nn : 0 ≤ ∑ P₀ ∈ I_low, (ev1L P₀ L Q + ev1Q P₀ L Q) :=
          Finset.sum_nonneg fun P₀ _ => hnn1 P₀
        linarith
      · have hcard1 : (I_low.filter (fun P => P ∣ L ∨ P ∣ Q)).card = 1 := by omega
        obtain ⟨P₀, hP₀_eq⟩ := Finset.card_eq_one.mp hcard1
        have hP₀_mem : P₀ ∈ I_low.filter (fun P => P ∣ L ∨ P ∣ Q) := by rw [hP₀_eq]; simp
        obtain ⟨hP₀_low, hP₀_dvd⟩ := Finset.mem_filter.mp hP₀_mem
        have hother : ∀ P ∈ I_low.erase P₀ ∪ I_up,
            (if P ∈ I_low.erase P₀ then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
             else (if P ∣ L then 1 else 0)) = 0 := by
          intro P hP
          rcases Finset.mem_union.mp hP with hPl | hPu
          · obtain ⟨hne, hPl'⟩ := Finset.mem_erase.mp hPl
            have hnot : P ∉ I_low.filter (fun P => P ∣ L ∨ P ∣ Q) := by
              rw [hP₀_eq, Finset.mem_singleton]; exact hne
            simp only [Finset.mem_filter, hPl', true_and, not_or] at hnot
            simp [hPl, hnot.1, hnot.2]
          · have hnot : P ∉ I_low.erase P₀ := fun h =>
              Finset.disjoint_right.mp hdisj_bands hPu (Finset.mem_of_mem_erase h)
            simp [hnot, hno_up P hPu]
        have hP₀_ge1 : 1 ≤ ev1L P₀ L Q + ev1Q P₀ L Q := by
          dsimp only [ev1L, ev1Q]
          rcases hP₀_dvd with hPL | hPQ
          · have h1 : (if P₀ ∣ L ∧ (1 : K[X]) ∣ Q then (1 : ℝ) else 0) *
                (if ∀ P ∈ I_low.erase P₀ ∪ I_up,
                  (if P ∈ I_low.erase P₀ then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
                   else (if P ∣ L then 1 else 0)) = 0 then (1 : ℝ) else 0) = 1 := by
              rw [ite_eq_left ⟨hPL, one_dvd Q⟩, ite_eq_left hother, one_mul]
            have h2 : 0 ≤ (if (1 : K[X]) ∣ L ∧ P₀ ∣ Q then (1 : ℝ) else 0) *
                (if ∀ P ∈ I_low.erase P₀ ∪ I_up,
                  (if P ∈ I_low.erase P₀ then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
                   else (if P ∣ L then 1 else 0)) = 0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            linarith
          · have h2 : (if (1 : K[X]) ∣ L ∧ P₀ ∣ Q then (1 : ℝ) else 0) *
                (if ∀ P ∈ I_low.erase P₀ ∪ I_up,
                  (if P ∈ I_low.erase P₀ then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
                   else (if P ∣ L then 1 else 0)) = 0 then (1 : ℝ) else 0) = 1 := by
              rw [ite_eq_left ⟨one_dvd L, hPQ⟩, ite_eq_left hother, one_mul]
            have h1 : 0 ≤ (if P₀ ∣ L ∧ (1 : K[X]) ∣ Q then (1 : ℝ) else 0) *
                (if ∀ P ∈ I_low.erase P₀ ∪ I_up,
                  (if P ∈ I_low.erase P₀ then (if P ∣ L then (1 : ℝ) else 0) + (if P ∣ Q then 1 else 0)
                   else (if P ∣ L then 1 else 0)) = 0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
            linarith
        have hle := Finset.single_le_sum (f := fun P => ev1L P L Q + ev1Q P L Q)
          (fun P _ => hnn1 P) hP₀_low
        linarith
    · linarith [Finset.sum_nonneg (s := I_low) (fun P₀ _ => hnn1 P₀)]
  -- Helper: Markov truncation + Euler product bound for any `I_low' ⊆ I_low`!
  have hinv_B0_bound : ∀ (I_low' : Finset K[X]), I_low' ⊆ I_low →
      let I := I_low' ∪ I_up
      let p : K[X] → ℝ := fun P =>
        if P ∈ I_low' then twoColorProb (Fintype.card K) P.natDegree
        else 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)
      let D : Finset (Finset K[X]) := I.powerset.filter (fun R => CP20.Divisor.weight R ≤ Z)
      1 / sieveB0 p D ≤
        2 * (∏ P ∈ I_low', (1 - twoColorProb (Fintype.card K) P.natDegree)) *
          ((3 : ℝ) ^ Pset.card * (Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1)))) := by
    intro I_low' hI_low'_sub I p D
    have hdisj' : Disjoint I_low' I_up := Disjoint.mono_left hI_low'_sub hdisj_bands
    have hI_props' : ∀ P ∈ I, P.Monic ∧ Irreducible P := fun P hP =>
      (Finset.mem_union.mp hP).elim (fun h => ⟨(hI_low_props P (hI_low'_sub h)).1, (hI_low_props P (hI_low'_sub h)).2.1⟩)
        (fun h => ⟨(hI_up_props P h).1, (hI_up_props P h).2.1⟩)
    have hI_deg1' : ∀ P ∈ I, 1 ≤ P.natDegree := fun P hP =>
      natDegree_pos_of_monic_irreducible (hI_props' P hP).1 (hI_props' P hP).2
    have hp_open' : ∀ P ∈ I, 0 < p P ∧ p P < 1 := by
      intro P hP
      have htc := (two_color_prob_bounds hq (hI_deg1' P hP)).1
      dsimp only [p]; split_ifs
      · exact ⟨htc.1, lt_of_le_of_lt htc.2 (by norm_num)⟩
      · unfold twoColorProb at htc
        exact ⟨by positivity, lt_of_le_of_lt
          (le_trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)) htc.2) (by norm_num)⟩
    have hexp_deg : ∑ P ∈ I, (P.natDegree : ℝ) * p P < (Z : ℝ) / 2 := by
      rw [Finset.sum_union hdisj']
      have hsum1 : ∑ P ∈ I_low', (P.natDegree : ℝ) * p P ≤ 2 * (j : ℝ) := by
        calc
          ∑ P ∈ I_low', (P.natDegree : ℝ) * p P
              = ∑ P ∈ I_low', (P.natDegree : ℝ) * twoColorProb (Fintype.card K) P.natDegree :=
                Finset.sum_congr rfl fun P hP => by simp [p, hP]
          _ ≤ ∑ P ∈ irreduciblesUpTo K j, (P.natDegree : ℝ) * twoColorProb (Fintype.card K) P.natDegree :=
                Finset.sum_le_sum_of_subset_of_nonneg (hI_low'_sub.trans Finset.sdiff_subset)
                  (fun P _ _ => by unfold twoColorProb; positivity)
          _ = ∑ h ∈ Finset.Icc 1 j, (h : ℝ) * (primePolyCount K h : ℝ) * twoColorProb (Fintype.card K) h := by
                rw [sum_irreduciblesUpTo_by_deg K j (fun h => (h : ℝ) * twoColorProb (Fintype.card K) h)]
                refine Finset.sum_congr rfl fun h _ => by ring
          _ ≤ 2 * (j : ℝ) := expected_degree_two_color_le K j
      have hsum2 : ∑ P ∈ I_up, (P.natDegree : ℝ) * p P ≤ (R0 : ℝ) := by
        calc
          ∑ P ∈ I_up, (P.natDegree : ℝ) * p P
              = ∑ P ∈ I_up, (P.natDegree : ℝ) * (1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) := by
                refine Finset.sum_congr rfl fun P hP => ?_
                have hnot : P ∉ I_low' := Finset.disjoint_right.mp hdisj' hP
                simp [p, hnot]
          _ ≤ ∑ P ∈ irreduciblesUpTo K R0, (P.natDegree : ℝ) * (1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
                  (fun P _ _ => by positivity)
          _ = (1 / 2) * ∑ h ∈ Finset.Icc 1 R0,
                (h : ℝ) * (primePolyCount K h : ℝ) * twoColorProb (Fintype.card K) h := by
                rw [sum_irreduciblesUpTo_by_deg K R0 (fun h => (h : ℝ) * (1 / ((Fintype.card K : ℝ) ^ h + 1))),
                  Finset.mul_sum]
                refine Finset.sum_congr rfl fun h _ => by unfold twoColorProb; ring
          _ ≤ (1 / 2) * (2 * (R0 : ℝ)) :=
                mul_le_mul_of_nonneg_left (expected_degree_two_color_le K R0) (by norm_num)
          _ = (R0 : ℝ) := by ring
      have hZ_r : 4 * (j : ℝ) + 2 * (R0 : ℝ) < (Z : ℝ) := by
        have : 4 * j + 2 * R0 < Z := by omega
        exact_mod_cast this
      linarith
    have hD_eq : D = I.powerset.filter (fun R => ∑ P ∈ R, (P.natDegree : ℝ) ≤ (Z : ℝ)) := by
      ext R
      change R ∈ I.powerset.filter (fun R => CP20.Divisor.weight R ≤ Z) ↔
        R ∈ I.powerset.filter (fun R => ∑ P ∈ R, (P.natDegree : ℝ) ≤ (Z : ℝ))
      rw [Finset.mem_filter, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      unfold CP20.Divisor.weight
      rw [← Nat.cast_sum]
      exact_mod_cast Iff.rfl
    have hmark := (sieveB0_markov_truncation_half (I := I) (p := p)
      (deg := fun P => (P.natDegree : ℝ)) (Z := (Z : ℝ)) hp_open'
      (fun _ _ => Nat.cast_nonneg _) hexp_deg).2
    rw [← hD_eq] at hmark
    have hprod_split : ∏ P ∈ I, (1 - p P) =
        (∏ P ∈ I_low', (1 - twoColorProb (Fintype.card K) P.natDegree)) *
        (∏ P ∈ I_up, (1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1))) := by
      rw [Finset.prod_union hdisj']
      congr 1
      · exact Finset.prod_congr rfl fun P hP => by simp [p, hP]
      · exact Finset.prod_congr rfl fun P hP => by
          have hnot : P ∉ I_low' := Finset.disjoint_right.mp hdisj' hP
          simp [p, hnot]
    have hlow_nn : 0 ≤ ∏ P ∈ I_low', (1 - twoColorProb (Fintype.card K) P.natDegree) :=
      Finset.prod_nonneg fun P hP => by
        have := (two_color_prob_bounds hq (mem_irreduciblesUpTo.mp (Finset.mem_sdiff.mp (hI_low'_sub hP)).1).2.2.1).1.2
        linarith
    have hup_sdiff :
        ∏ P ∈ I_up, (1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) ≤
        (3 : ℝ) ^ Pset.card *
          ∏ P ∈ upperBandPrimes K W R0, (1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) := by
      apply prod_sdiff_le_three_pow_mul_prod
      intro P hP
      have hdeg := (mem_irreduciblesUpTo.mp (Finset.mem_filter.mp hP).1).2.2.1
      have htc := (two_color_prob_bounds hq hdeg).1.2
      unfold twoColorProb at htc
      have h1 : 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1) ≤ 2 / ((Fintype.card K : ℝ) ^ P.natDegree + 1) :=
        div_le_div_of_nonneg_right (by norm_num) (by positivity)
      linarith
    have hup_bd := (euler_prod_two_color_bands (K := K) (j := j) (W := W) (R0 := R0) h3WR0).2
    have hup_tot :
        ∏ P ∈ I_up, (1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1)) ≤
        (3 : ℝ) ^ Pset.card * (Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1))) :=
      hup_sdiff.trans (mul_le_mul_of_nonneg_left hup_bd (by positivity))
    calc
      1 / sieveB0 p D ≤ 2 * ∏ P ∈ I, (1 - p P) := hmark
      _ = 2 * (∏ P ∈ I_low', (1 - twoColorProb (Fintype.card K) P.natDegree)) *
            (∏ P ∈ I_up, (1 - 1 / ((Fintype.card K : ℝ) ^ P.natDegree + 1))) := by
            rw [hprod_split]; ring
      _ ≤ 2 * (∏ P ∈ I_low', (1 - twoColorProb (Fintype.card K) P.natDegree)) *
            ((3 : ℝ) ^ Pset.card * (Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left hup_tot (by positivity)
  -- Apply `gen_two_color_sieve_fixed_atom` to `ev0` and each `(ev1L P₀, ev1Q P₀)`!
  let err_atom : ℝ := (2 * (Fintype.card K : ℝ) ^ Z) ^ 2 * (3 : ℝ) ^ (4 * Z) * err19
  have hev0_bd :
      genMeasureM K A₀ B₀ S f₀ γ m d ev0 ≤
        sqfDensityCoprime K S 1 *
          (2 * (∏ P ∈ I_low, (1 - twoColorProb (Fintype.card K) P.natDegree)) *
            ((3 : ℝ) ^ Pset.card * (Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1))))) + err_atom := by
    have hs := gen_two_color_sieve_fixed_atom hA₀ hW₀ hSmon hS_bad hγ hdegB hSm hf₀ hadm
      I_low I_up
      (fun P hP => ⟨(hI_low_props P hP).1, (hI_low_props P hP).2.1⟩)
      (fun P hP => ⟨(hI_up_props P hP).1, (hI_up_props P hP).2.1⟩)
      1 1 monic_one squarefree_one monic_one squarefree_one isCoprime_one_left
      (fun P hP => by
        have hPi : Irreducible P := (Finset.mem_union.mp hP).elim (fun h => (hI_low_props P h).2.1)
          (fun h => (hI_up_props P h).2.1)
        exact ⟨fun h => hPi.not_isUnit (isUnit_of_dvd_one h), fun h => hPi.not_isUnit (isUnit_of_dvd_one h)⟩)
      herr19_nn
      (fun SA SB hSA hSB hdisj hwt => hmom_gen 1 1 monic_one squarefree_one isCoprime_one_left
        monic_one squarefree_one isCoprime_one_left isCoprime_one_left (by simp) I_low subset_rfl
        (fun P hP => by
          have hPi : Irreducible P := (Finset.mem_union.mp hP).elim (fun h => (hI_low_props P h).2.1)
            (fun h => (hI_up_props P h).2.1)
          exact ⟨fun h => hPi.not_isUnit (isUnit_of_dvd_one h), fun h => hPi.not_isUnit (isUnit_of_dvd_one h)⟩)
        SA SB hSA hSB hdisj hwt)
    have hinv := hinv_B0_bound I_low subset_rfl
    have hdens_nn : 0 ≤ sqfDensityCoprime K S (1 * 1) := by
      unfold sqfDensityCoprime; exact mul_nonneg (sqfDensity_bounds K _).1
        (Finset.prod_nonneg fun P _ => by unfold polyNorm; positivity)
    rw [mul_one] at hs hdens_nn
    dsimp only [ev0, err_atom] at hs ⊢
    rw [div_eq_mul_one_div] at hs
    have h2 := mul_le_mul_of_nonneg_left hinv hdens_nn
    linarith
  have hev1_bd : ∀ P₀ ∈ I_low,
      genMeasureM K A₀ B₀ S f₀ γ m d (ev1L P₀) + genMeasureM K A₀ B₀ S f₀ γ m d (ev1Q P₀) ≤
        2 * sqfDensityCoprime K S P₀ *
          (2 * (∏ P ∈ I_low.erase P₀, (1 - twoColorProb (Fintype.card K) P.natDegree)) *
            ((3 : ℝ) ^ Pset.card * (Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1))))) + 2 * err_atom := by
    intro P₀ hP₀
    obtain ⟨hP₀m, hP₀i, hP₀copS⟩ := hI_low_props P₀ hP₀
    have hP₀deg : P₀.natDegree ≤ j := (mem_irreduciblesUpTo.mp (Finset.mem_sdiff.mp hP₀).1).2.2.2
    have hdisj_P₀ : ∀ P ∈ I_low.erase P₀ ∪ I_up, ¬ P ∣ P₀ ∧ ¬ P ∣ (1 : K[X]) := by
      intro P hP
      have hPpr : P.Monic ∧ Irreducible P := (Finset.mem_union.mp hP).elim
        (fun h => ⟨(hI_low_props P (Finset.mem_of_mem_erase h)).1, (hI_low_props P (Finset.mem_of_mem_erase h)).2.1⟩)
        (fun h => ⟨(hI_up_props P h).1, (hI_up_props P h).2.1⟩)
      refine ⟨fun hPP₀ => ?_, fun hP1 => hPpr.2.not_isUnit (isUnit_of_dvd_one hP1)⟩
      have hEq := gen_eq_of_monic_irred_dvd hPpr.1 hPpr.2 hP₀m hP₀i hPP₀
      rcases Finset.mem_union.mp hP with hPl | hPu
      · exact (Finset.mem_erase.mp hPl).1 hEq
      · exact Finset.disjoint_left.mp hdisj_bands hP₀ (hEq ▸ hPu)
    have hL := gen_two_color_sieve_fixed_atom hA₀ hW₀ hSmon hS_bad hγ hdegB hSm hf₀ hadm
      (I_low.erase P₀) I_up
      (fun P hP => ⟨(hI_low_props P (Finset.mem_of_mem_erase hP)).1, (hI_low_props P (Finset.mem_of_mem_erase hP)).2.1⟩)
      (fun P hP => ⟨(hI_up_props P hP).1, (hI_up_props P hP).2.1⟩)
      P₀ 1 hP₀m hP₀i.squarefree monic_one squarefree_one isCoprime_one_right hdisj_P₀ herr19_nn
      (fun SA SB hSA hSB hdisj hwt => hmom_gen P₀ 1 hP₀m hP₀i.squarefree hP₀copS
        monic_one squarefree_one isCoprime_one_left isCoprime_one_right (by simp; omega)
        (I_low.erase P₀) (Finset.erase_subset _ _) hdisj_P₀ SA SB hSA hSB hdisj hwt)
    have hQ := gen_two_color_sieve_fixed_atom hA₀ hW₀ hSmon hS_bad hγ hdegB hSm hf₀ hadm
      (I_low.erase P₀) I_up
      (fun P hP => ⟨(hI_low_props P (Finset.mem_of_mem_erase hP)).1, (hI_low_props P (Finset.mem_of_mem_erase hP)).2.1⟩)
      (fun P hP => ⟨(hI_up_props P hP).1, (hI_up_props P hP).2.1⟩)
      1 P₀ monic_one squarefree_one hP₀m hP₀i.squarefree isCoprime_one_left
      (fun P hP => ⟨(hdisj_P₀ P hP).2, (hdisj_P₀ P hP).1⟩) herr19_nn
      (fun SA SB hSA hSB hdisj hwt => hmom_gen 1 P₀ monic_one squarefree_one isCoprime_one_left
        hP₀m hP₀i.squarefree hP₀copS isCoprime_one_left (by simp; omega)
        (I_low.erase P₀) (Finset.erase_subset _ _) (fun P hP => ⟨(hdisj_P₀ P hP).2, (hdisj_P₀ P hP).1⟩)
        SA SB hSA hSB hdisj hwt)
    have hinv := hinv_B0_bound (I_low.erase P₀) (Finset.erase_subset _ _)
    have hdens_nn : 0 ≤ sqfDensityCoprime K S P₀ := by
      unfold sqfDensityCoprime; exact mul_nonneg (sqfDensity_bounds K _).1
        (Finset.prod_nonneg fun P _ => by unfold polyNorm; positivity)
    rw [mul_one] at hL; rw [one_mul] at hQ
    dsimp only [ev1L, ev1Q, err_atom] at hL hQ ⊢
    rw [div_eq_mul_one_div] at hL hQ
    have h2 := mul_le_mul_of_nonneg_left hinv hdens_nn
    linarith
  -- Sum over `ev0` and `P₀ ∈ I_low` using linearity of `genMeasureM`!
  have hM_sum :
      genMeasureM K A₀ B₀ S f₀ γ m d evAll ≤
        genMeasureM K A₀ B₀ S f₀ γ m d ev0 +
        ∑ P₀ ∈ I_low, (genMeasureM K A₀ B₀ S f₀ γ m d (ev1L P₀) + genMeasureM K A₀ B₀ S f₀ γ m d (ev1Q P₀)) := by
    have hmono : genMeasureM K A₀ B₀ S f₀ γ m d evAll ≤
        genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q => ev0 L Q + ∑ P₀ ∈ I_low, (ev1L P₀ L Q + ev1Q P₀ L Q)) :=
      genMeasureM_mono (fun _ _ _ _ => hpt_decomp _ _)
    refine hmono.trans (le_of_eq ?_)
    rw [genMeasureM_add, genMeasureM_sum]
    congr 1
    refine Finset.sum_congr rfl fun P₀ _ => genMeasureM_add A₀ B₀ S f₀ γ m d (ev1L P₀) (ev1Q P₀)
  -- Bound the main term using `sqfDensityCoprime ≤ sqfDensity`, `euler_prod_two_color_bands`,
  -- and `prod_sdiff_le_three_pow_mul_prod`!
  have hlow_sdiff :
      ∏ P ∈ I_low, (1 - twoColorProb (Fintype.card K) P.natDegree) ≤
      (3 : ℝ) ^ Pset.card * (Real.exp 12 / ((j : ℝ) + 1) ^ 2) := by
    have h1 : ∏ P ∈ I_low, (1 - twoColorProb (Fintype.card K) P.natDegree) ≤
        (3 : ℝ) ^ Pset.card * ∏ P ∈ irreduciblesUpTo K j, (1 - twoColorProb (Fintype.card K) P.natDegree) := by
      apply prod_sdiff_le_three_pow_mul_prod
      intro P hP
      have htc := (two_color_prob_bounds hq (mem_irreduciblesUpTo.mp hP).2.2.1).1.2
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (euler_prod_two_color_bands (K := K) h3WR0).1 (by positivity))
  have hdens_1 : sqfDensityCoprime K S 1 ≤ 1 :=
    (sqfDensityCoprime_le_sqfDensity S 1).trans (sqfDensity_bounds K 1).2
  have hdens_P : ∀ P₀ ∈ I_low,
      sqfDensityCoprime K S P₀ *
        (∏ P ∈ I_low.erase P₀, (1 - twoColorProb (Fintype.card K) P.natDegree)) ≤
      3 * (1 / ((Fintype.card K : ℝ) ^ P₀.natDegree + 1)) *
        ∏ P ∈ I_low, (1 - twoColorProb (Fintype.card K) P.natDegree) := by
    intro P₀ hP₀
    obtain ⟨hP₀m, hP₀i, _⟩ := hI_low_props P₀ hP₀
    have hP₀d1 := natDegree_pos_of_monic_irreducible hP₀m hP₀i
    have htc := (two_color_prob_bounds hq hP₀d1).1
    have h1mp_pos : (1 : ℝ) / 3 ≤ 1 - twoColorProb (Fintype.card K) P₀.natDegree := by linarith
    have hprod_eq : ∏ P ∈ I_low, (1 - twoColorProb (Fintype.card K) P.natDegree) =
        (1 - twoColorProb (Fintype.card K) P₀.natDegree) *
          ∏ P ∈ I_low.erase P₀, (1 - twoColorProb (Fintype.card K) P.natDegree) :=
      (Finset.mul_prod_erase I_low _ hP₀).symm
    have hdens_le : sqfDensityCoprime K S P₀ ≤ 1 / ((Fintype.card K : ℝ) ^ P₀.natDegree + 1) := by
      have h1 : sqfDensityCoprime K S P₀ ≤ sqfDensity K P₀ := sqfDensityCoprime_le_sqfDensity S P₀
      have h2 : sqfDensity K P₀ = sqfDensity K 1 * (1 / ((Fintype.card K : ℝ) ^ P₀.natDegree + 1)) := by
        have := sqfDensity_mul_prime (K := K) monic_one hP₀m hP₀i
          (fun h => hP₀i.not_isUnit (isUnit_of_dvd_one h))
        rwa [one_mul] at this
      have h3 : sqfDensity K 1 ≤ 1 := (sqfDensity_bounds K 1).2
      rw [h2] at h1
      exact h1.trans (mul_le_of_le_one_left (by positivity) h3)
    have her_nn : 0 ≤ ∏ P ∈ I_low.erase P₀, (1 - twoColorProb (Fintype.card K) P.natDegree) :=
      Finset.prod_nonneg fun P hP => by
        have := (two_color_prob_bounds hq (mem_irreduciblesUpTo.mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hP)).1).2.2.1).1.2
        linarith
    have h3_le : ∏ P ∈ I_low.erase P₀, (1 - twoColorProb (Fintype.card K) P.natDegree) ≤
        3 * ∏ P ∈ I_low, (1 - twoColorProb (Fintype.card K) P.natDegree) := by
      have hmul3 : (1 / 3 : ℝ) * ∏ P ∈ I_low.erase P₀, (1 - twoColorProb (Fintype.card K) P.natDegree) ≤
          ∏ P ∈ I_low, (1 - twoColorProb (Fintype.card K) P.natDegree) := by
        rw [hprod_eq]; exact mul_le_mul_of_nonneg_right h1mp_pos her_nn
      linarith
    have hmul := mul_le_mul hdens_le h3_le her_nn (by positivity)
    linarith
  have hsum_P₀ : ∑ P₀ ∈ I_low, (2 * (1 / ((Fintype.card K : ℝ) ^ P₀.natDegree + 1))) ≤
      2 * Real.log ((j : ℝ) + 1) + 12 := by
    have h1 : ∑ P₀ ∈ I_low, (2 * (1 / ((Fintype.card K : ℝ) ^ P₀.natDegree + 1))) ≤
        ∑ P₀ ∈ irreduciblesUpTo K j, twoColorProb (Fintype.card K) P₀.natDegree := by
      have hrew : ∑ P₀ ∈ I_low, (2 * (1 / ((Fintype.card K : ℝ) ^ P₀.natDegree + 1))) =
          ∑ P₀ ∈ I_low, twoColorProb (Fintype.card K) P₀.natDegree :=
        Finset.sum_congr rfl fun P _ => by unfold twoColorProb; ring
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _ => by unfold twoColorProb; positivity
    have h2 : ∑ P₀ ∈ irreduciblesUpTo K j, twoColorProb (Fintype.card K) P₀.natDegree =
        ∑ h ∈ Finset.Icc 1 j, (primePolyCount K h : ℝ) * twoColorProb (Fintype.card K) h :=
      sum_irreduciblesUpTo_by_deg K j (fun h => twoColorProb (Fintype.card K) h)
    have h3 := (abs_le.mp (mertens_two_color_log_bound K j)).2
    linarith
  have hmain_bound :
      sqfDensityCoprime K S 1 *
          (2 * (∏ P ∈ I_low, (1 - twoColorProb (Fintype.card K) P.natDegree)) *
            ((3 : ℝ) ^ Pset.card * (Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1))))) +
      ∑ P₀ ∈ I_low,
          (2 * sqfDensityCoprime K S P₀ *
            (2 * (∏ P ∈ I_low.erase P₀, (1 - twoColorProb (Fintype.card K) P.natDegree)) *
              ((3 : ℝ) ^ Pset.card * (Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1)))))) ≤
      C_main * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 := by
    set U_fac : ℝ := (3 : ℝ) ^ Pset.card * (Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1)))
    set L_prod : ℝ := ∏ P ∈ I_low, (1 - twoColorProb (Fintype.card K) P.natDegree)
    have hU_nn : 0 ≤ U_fac := by dsimp only [U_fac]; positivity
    have hL_nn : 0 ≤ L_prod := Finset.prod_nonneg fun P hP => by
      have := (two_color_prob_bounds hq (mem_irreduciblesUpTo.mp (Finset.mem_sdiff.mp hP).1).2.2.1).1.2; linarith
    have ht1 : sqfDensityCoprime K S 1 * (2 * L_prod * U_fac) ≤ 2 * L_prod * U_fac :=
      mul_le_of_le_one_left (by positivity) hdens_1
    have ht2 :
        ∑ P₀ ∈ I_low, 2 * sqfDensityCoprime K S P₀ *
          (2 * (∏ P ∈ I_low.erase P₀, (1 - twoColorProb (Fintype.card K) P.natDegree)) * U_fac) ≤
        (6 * (2 * Real.log ((j : ℝ) + 1) + 12)) * L_prod * U_fac := by
      calc
        ∑ P₀ ∈ I_low, 2 * sqfDensityCoprime K S P₀ *
            (2 * (∏ P ∈ I_low.erase P₀, (1 - twoColorProb (Fintype.card K) P.natDegree)) * U_fac)
            = ∑ P₀ ∈ I_low, 4 * U_fac * (sqfDensityCoprime K S P₀ *
                ∏ P ∈ I_low.erase P₀, (1 - twoColorProb (Fintype.card K) P.natDegree)) :=
              Finset.sum_congr rfl fun P₀ _ => by ring
        _ ≤ ∑ P₀ ∈ I_low, 4 * U_fac * (3 * (1 / ((Fintype.card K : ℝ) ^ P₀.natDegree + 1)) * L_prod) :=
              Finset.sum_le_sum fun P₀ hP₀ => mul_le_mul_of_nonneg_left (hdens_P P₀ hP₀) (by positivity)
        _ = (6 * ∑ P₀ ∈ I_low, (2 * (1 / ((Fintype.card K : ℝ) ^ P₀.natDegree + 1)))) * L_prod * U_fac := by
              rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun P₀ _ => by ring
        _ ≤ (6 * (2 * Real.log ((j : ℝ) + 1) + 12)) * L_prod * U_fac :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hsum_P₀ (by norm_num)) hL_nn) hU_nn
    have hlogj_nn : 0 ≤ Real.log ((j : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hcomb : 2 + 6 * (2 * Real.log ((j : ℝ) + 1) + 12) ≤ 74 * (1 + Real.log ((j : ℝ) + 1)) := by linarith
    -- Wait: check `74` vs `14`! In `C_main`, we used `14` — let's check `2 * 14 = 28 < 74`, so let's make `C_main` use `80`!
    -- Actually, look: `6 * 12 = 72`, `72 + 2 = 74`! Better: replace `14` with `80` in `C_main` (just a constant)!
    have hR0_ratio : (3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1) ≤ (4 * (3 * 10 ^ 8 : ℝ)) * (2 * ((W : ℝ) / (n : ℝ))) := by
      have h3W1 : 3 * (W : ℝ) + 1 ≤ 4 * (W : ℝ) := by
        have : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW1
        linarith
      have hm_ge_half_r : (n : ℝ) / 2 ≤ (m : ℝ) := by
        have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm_half
        linarith
      have hR0_n : (n : ℝ) / (2 * (3 * 10 ^ 8 : ℝ)) ≤ (R0 : ℝ) + 1 := by
        have : (n : ℝ) / (2 * (3 * 10 ^ 8 : ℝ)) ≤ (m : ℝ) / (3 * 10 ^ 8 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        exact this.trans hR0_real
      calc
        (3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1)
            ≤ (4 * (W : ℝ)) / ((n : ℝ) / (2 * (3 * 10 ^ 8 : ℝ))) :=
              div_le_div₀ (by positivity) h3W1 (by positivity) hR0_n
        _ = (4 * (3 * 10 ^ 8 : ℝ)) * (2 * ((W : ℝ) / (n : ℝ))) := by field_simp [hn_pos.ne']
    have hcS_eq : (3 : ℝ) ^ Pset.card * (3 : ℝ) ^ Pset.card = cS_fac := by
      dsimp only [cS_fac]; rw [← pow_add, two_mul]
    have hexp24 : Real.exp 12 * Real.exp 12 = Real.exp 24 := by rw [← Real.exp_add]; norm_num
    -- Combine `hlow_sdiff` and `hR0_ratio`!
    have hLU : L_prod * U_fac ≤
        cS_fac * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * 2 * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2 := by
      have h1 : L_prod * U_fac ≤
          ((3 : ℝ) ^ Pset.card * (Real.exp 12 / ((j : ℝ) + 1) ^ 2)) *
            ((3 : ℝ) ^ Pset.card * (Real.exp 12 * ((4 * (3 * 10 ^ 8 : ℝ)) * (2 * ((W : ℝ) / (n : ℝ)))))) := by
        refine mul_le_mul hlow_sdiff ?_ hU_nn (by positivity)
        dsimp only [U_fac]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR0_ratio (by positivity)) (by positivity)
      refine h1.trans (le_of_eq ?_)
      calc
        (3 : ℝ) ^ Pset.card * (Real.exp 12 / ((j : ℝ) + 1) ^ 2) *
            ((3 : ℝ) ^ Pset.card * (Real.exp 12 * (4 * (3 * 10 ^ 8 : ℝ) * (2 * ((W : ℝ) / (n : ℝ))))))
            = ((3 : ℝ) ^ Pset.card * (3 : ℝ) ^ Pset.card) * (Real.exp 12 * Real.exp 12) *
                (4 * (3 * 10 ^ 8 : ℝ)) * 2 * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2 := by ring
        _ = cS_fac * Real.exp 24 * (4 * (3 * 10 ^ 8 : ℝ)) * 2 * ((W : ℝ) / (n : ℝ)) / ((j : ℝ) + 1) ^ 2 := by
              rw [hcS_eq, hexp24]
    have hfinal_main :
        (74 * (1 + Real.log ((j : ℝ) + 1))) * (L_prod * U_fac) ≤
        C_main * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hLU (show (0 : ℝ) ≤ 74 * (1 + Real.log ((j : ℝ) + 1)) by linarith)
      refine h1.trans (le_of_eq ?_)
      dsimp only [C_main]; ring
    have hsum12 :
        sqfDensityCoprime K S 1 * (2 * L_prod * U_fac) +
          ∑ P₀ ∈ I_low, 2 * sqfDensityCoprime K S P₀ *
            (2 * (∏ P ∈ I_low.erase P₀, (1 - twoColorProb (Fintype.card K) P.natDegree)) * U_fac) ≤
        (2 + 6 * (2 * Real.log ((j : ℝ) + 1) + 12)) * (L_prod * U_fac) := by
      linarith [ht1, ht2]
    have hcomb_mul :
        (2 + 6 * (2 * Real.log ((j : ℝ) + 1) + 12)) * (L_prod * U_fac) ≤
        (74 * (1 + Real.log ((j : ℝ) + 1))) * (L_prod * U_fac) :=
      mul_le_mul_of_nonneg_right hcomb (mul_nonneg hL_nn hU_nn)
    exact (hsum12.trans hcomb_mul).trans hfinal_main
  have herr_bound :
      (1 + 2 * (I_low.card : ℝ)) * err_atom ≤
      C_err * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 :=
    gen_sieve_transfer_err_le hC₈ (by omega) hW1 (by omega) (by omega) hm_half (by omega) rfl hD3Z hpow12
      (Finset.card_le_card Finset.sdiff_subset)
  -- Combine `hM_sum`, `hev0_bd`, `hev1_bd`, `hmain_bound`, and `herr_bound`!
  have hsum_bd :
      genMeasureM K A₀ B₀ S f₀ γ m d ev0 +
        ∑ P₀ ∈ I_low, (genMeasureM K A₀ B₀ S f₀ γ m d (ev1L P₀) + genMeasureM K A₀ B₀ S f₀ γ m d (ev1Q P₀)) ≤
      (sqfDensityCoprime K S 1 *
          (2 * (∏ P ∈ I_low, (1 - twoColorProb (Fintype.card K) P.natDegree)) *
            ((3 : ℝ) ^ Pset.card * (Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1))))) +
        ∑ P₀ ∈ I_low,
          (2 * sqfDensityCoprime K S P₀ *
            (2 * (∏ P ∈ I_low.erase P₀, (1 - twoColorProb (Fintype.card K) P.natDegree)) *
              ((3 : ℝ) ^ Pset.card * (Real.exp 12 * ((3 * (W : ℝ) + 1) / ((R0 : ℝ) + 1))))))) +
      (1 + 2 * (I_low.card : ℝ)) * err_atom := by
    have hsum1 := Finset.sum_le_sum hev1_bd
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum1
    have hsumL : ∑ P₀ ∈ I_low, (genMeasureM K A₀ B₀ S f₀ γ m d (ev1L P₀) + genMeasureM K A₀ B₀ S f₀ γ m d (ev1Q P₀)) =
        (∑ P₀ ∈ I_low, genMeasureM K A₀ B₀ S f₀ γ m d (ev1L P₀)) +
        (∑ P₀ ∈ I_low, genMeasureM K A₀ B₀ S f₀ γ m d (ev1Q P₀)) := Finset.sum_add_distrib
    linarith [hev0_bd, hsum1, hsumL]
  have hC_split : C_main * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 +
      C_err * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 =
      C₂₀ * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2 := by
    dsimp only [C₂₀]; ring
  linarith [hM_sum, hsum_bd, hmain_bound, herr_bound, hC_split]

end GeneralStepD

/-! ### Section 5 (Step E): Uniform Term with `uCoeff` and Nonpositive Extension with `c_shift` (`CP20-Q4 §§8, 10`) -/

section GeneralStepE

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
/-- Any `Z`-rough polynomial is automatically coprime to any nonzero `S` with `S.natDegree ≤ Z`. -/
lemma isCoprime_of_rough_of_natDegree_le {S V : K[X]} {Z m : ℕ}
    (hS : S ≠ 0) (hSZ : S.natDegree ≤ Z) (hV : V ∈ roughSqfMonics K Z m) :
    IsCoprime V S := by
  rw [isCoprime_iff_forall_primes_not_dvd hS]
  intro P hPS hPV
  obtain ⟨hPi, hPm, hPdvdS⟩ := (CP20.Divisor.mem_primes hS).mp hPS
  have hPdeg : P.natDegree ≤ Z := le_trans (natDegree_le_of_dvd hPdvdS hS) hSZ
  exact (Finset.mem_filter.mp hV).2 P hPm hPi hPdeg hPV

omit [CharP K 2] in
/-- Exact convolution identity for the uniform term on `remSqfCoprime K S Z Kstar m d`:
when `S.Monic`, `S.natDegree ≤ Z`, `1 ≤ d`, `1 ≤ Kstar`, `d + Kstar ≤ Z`, and `d + Kstar ≤ m + d`,
`(1 / q^(m + d)) * ∑ L ∈ remSqfCoprime K S Z Kstar m d, μ(L) =
  ∑ s ∈ range (d + Kstar), uCoeff K S s * bRough K Z (m + d - s)`. -/
theorem gen_remSqfCoprime_uniform_single_d_eq {S : K[X]} {Z Kstar m d : ℕ}
    (hSmon : S.Monic) (hSZ : S.natDegree ≤ Z)
    (hT_le_Z : d + Kstar ≤ Z) (hT_le_md : d + Kstar ≤ m + d) :
    (1 / (Fintype.card K : ℝ) ^ (m + d)) *
      ∑ L ∈ remSqfCoprime K S Z Kstar m d, (CP20.mobius L : ℝ) =
      ∑ s ∈ Finset.range (d + Kstar), uCoeff K S s * bRough K Z (m + d - s) := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  set T := d + Kstar
  let tFam : ℕ → Finset (K[X] × K[X]) := fun s =>
    sqfMonicsCoprime K S s ×ˢ roughSqfMonics K Z (m + d - s)
  have hbij :
      ∑ L ∈ remSqfCoprime K S Z Kstar m d, (CP20.mobius L : ℝ) =
        ∑ s ∈ Finset.range T,
          (∑ U ∈ sqfMonicsCoprime K S s, (CP20.mobius U : ℝ)) *
          (∑ V ∈ roughSqfMonics K Z (m + d - s), (CP20.mobius V : ℝ)) := by
    have h1 :
        ∑ s ∈ Finset.range T,
          (∑ U ∈ sqfMonicsCoprime K S s, (CP20.mobius U : ℝ)) *
          (∑ V ∈ roughSqfMonics K Z (m + d - s), (CP20.mobius V : ℝ)) =
        ∑ t ∈ (Finset.range T).sigma tFam, (CP20.mobius (t.2.1 * t.2.2) : ℝ) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsZ : s < Z := lt_of_lt_of_le (Finset.mem_range.mp hs) hT_le_Z
      dsimp only [tFam]
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun V hV => ?_
      have hsq := (smooth_rough_coprime_decomp hsZ (Finset.mem_filter.mp hU).1 hV).2.1
      rw [CP20.mobius_mul hsq, Int.cast_mul]
    rw [h1]
    symm
    refine Finset.sum_bij (fun t _ => t.2.1 * t.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨s, ⟨U, V⟩⟩ ht
      rcases Finset.mem_sigma.mp ht with ⟨hs, hp⟩
      dsimp only [tFam] at hs hp
      rcases Finset.mem_product.mp hp with ⟨hU, hV⟩
      dsimp only at hU hV
      have hsT : s < T := Finset.mem_range.mp hs
      have hsZ : s < Z := lt_of_lt_of_le hsT hT_le_Z
      obtain ⟨hUsqf, hUcopS⟩ := Finset.mem_filter.mp hU
      have hVcopS := isCoprime_of_rough_of_natDegree_le hSmon.ne_zero hSZ hV
      obtain ⟨_, hsq, hsm, _⟩ := smooth_rough_coprime_decomp hsZ hUsqf hV
      obtain ⟨hUm, hUd, _⟩ := mem_sqfMonics.mp hUsqf
      obtain ⟨hVm, hVd, _⟩ := mem_sqfMonics.mp (Finset.mem_filter.mp hV).1
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨mem_sqfMonics.mpr ⟨hUm.mul hVm, ?_, hsq⟩, hUcopS.mul_left hVcopS⟩, ?_⟩
      · rw [natDegree_mul hUm.ne_zero hVm.ne_zero, hUd, hVd]; omega
      · rw [hsm, hUd]; exact hsT
    · rintro ⟨s₁, ⟨U₁, V₁⟩⟩ ht₁ ⟨s₂, ⟨U₂, V₂⟩⟩ ht₂ hEq
      dsimp only at hEq
      rcases Finset.mem_sigma.mp ht₁ with ⟨hs₁, hp₁⟩
      dsimp only [tFam] at hs₁ hp₁
      rcases Finset.mem_product.mp hp₁ with ⟨hU₁, hV₁⟩
      rcases Finset.mem_sigma.mp ht₂ with ⟨hs₂, hp₂⟩
      dsimp only [tFam] at hs₂ hp₂
      rcases Finset.mem_product.mp hp₂ with ⟨hU₂, hV₂⟩
      dsimp only at hU₁ hV₁ hU₂ hV₂
      have hs₁Z : s₁ < Z := lt_of_lt_of_le (Finset.mem_range.mp hs₁) hT_le_Z
      have hs₂Z : s₂ < Z := lt_of_lt_of_le (Finset.mem_range.mp hs₂) hT_le_Z
      obtain ⟨_, _, hsm₁, hlg₁⟩ := smooth_rough_coprime_decomp hs₁Z (Finset.mem_filter.mp hU₁).1 hV₁
      obtain ⟨_, _, hsm₂, hlg₂⟩ := smooth_rough_coprime_decomp hs₂Z (Finset.mem_filter.mp hU₂).1 hV₂
      have hUeq : U₁ = U₂ := by rw [← hsm₁, ← hsm₂, hEq]
      have hVeq : V₁ = V₂ := by rw [← hlg₁, ← hlg₂, hEq]
      have hseq : s₁ = s₂ := by
        rw [← (mem_sqfMonics.mp (Finset.mem_filter.mp hU₁).1).2.1,
            ← (mem_sqfMonics.mp (Finset.mem_filter.mp hU₂).1).2.1, hUeq]
      subst hseq; subst hUeq; subst hVeq; rfl
    · intro L hL
      obtain ⟨hLcop_sqf, hLlt⟩ := Finset.mem_filter.mp hL
      obtain ⟨hLsqf, hLcopS⟩ := Finset.mem_filter.mp hLcop_sqf
      obtain ⟨hLm, hLd, hLsq⟩ := mem_sqfMonics.mp hLsqf
      obtain ⟨hUm, hUsq, hVm, hVsq, _, _, hdeg_sum⟩ := smallPart_largePart_props (Z := Z) hLm hLsq
      set U := smallPart Z L
      set V := largePart Z L
      set s := U.natDegree
      have hmulUV : U * V = L := smallPart_mul_largePart hLm hLsq
      have hUcopS : IsCoprime U S := by rw [← hmulUV] at hLcopS; exact hLcopS.of_mul_left_left
      have hU_mem : U ∈ sqfMonicsCoprime K S s :=
        Finset.mem_filter.mpr ⟨mem_sqfMonics.mpr ⟨hUm, rfl, hUsq⟩, hUcopS⟩
      have hV_rough : V ∈ roughSqfMonics K Z (m + d - s) := by
        refine Finset.mem_filter.mpr ⟨mem_sqfMonics.mpr ⟨hVm, by omega, hVsq⟩, ?_⟩
        intro P hPm hPi hPdeg hPV
        have hPpr : P ∈ CP20.Divisor.primes V := (CP20.Divisor.mem_primes hVm.ne_zero).mpr ⟨hPi, hPm, hPV⟩
        have hVpr : CP20.Divisor.primes V = largePrimes Z L := by
          have hbp := CP20.Divisor.block_props hLm (Finset.filter_subset _ _ : largePrimes Z L ⊆ CP20.Divisor.primes L)
          change (normalizedFactors (CP20.Divisor.block (largePrimes Z L))).toFinset = largePrimes Z L
          unfold largePrimes; rw [hbp.2.2.1]; ext Q; simp
        rw [hVpr] at hPpr
        have hgt := (Finset.mem_filter.mp hPpr).2
        omega
      exact ⟨⟨s, (U, V)⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hLlt,
        Finset.mem_product.mpr ⟨hU_mem, hV_rough⟩⟩, hmulUV⟩
  rw [hbij, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsle : s ≤ m + d := le_trans (Finset.mem_range.mp hs).le hT_le_md
  unfold uCoeff bRough
  rw [sum_roughMonics_mobius_eq_roughSqfMonics]
  have hpow : (Fintype.card K : ℝ) ^ (m + d) =
      (Fintype.card K : ℝ) ^ s * (Fintype.card K : ℝ) ^ (m + d - s) := by
    rw [← pow_add, Nat.add_sub_of_le hsle]
  rw [hpow]
  have h1 : (Fintype.card K : ℝ) ^ s ≠ 0 := (pow_pos hq_pos _).ne'
  have h2 : (Fintype.card K : ℝ) ^ (m + d - s) ≠ 0 := (pow_pos hq_pos _).ne'
  field_simp [h1, h2]

omit [CharP K 2] in
/-- Elementary bound `(W : ℝ) * (3 / 4) ^ W ≤ 4` for all `W : ℕ`. -/
lemma mul_three_fourths_pow_le_four (W : ℕ) :
    (W : ℝ) * ((3 : ℝ) / 4) ^ W ≤ 4 := by
  have hbern : 1 + (W : ℝ) / 3 ≤ ((4 : ℝ) / 3) ^ W := by
    have h := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ (1 : ℝ) / 3) W
    have h43 : (1 : ℝ) + (1 : ℝ) / 3 = (4 : ℝ) / 3 := by norm_num
    rw [h43] at h
    linarith
  have hprod : ((4 : ℝ) / 3) ^ W * ((3 : ℝ) / 4) ^ W = 1 := by rw [← mul_pow]; norm_num
  have h1 : ((W : ℝ) / 3) * ((3 : ℝ) / 4) ^ W ≤ ((4 : ℝ) / 3) ^ W * ((3 : ℝ) / 4) ^ W :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [hprod] at h1
  linarith

omit [CharP K 2] in
/-- **Step E1 (`gen_uniform_term_bound`, `CP20-Q4 §10`, lines 364–367)**:
There exists a constant `C_unif > 0` (depending only on `K, S, c_ceil`) such that for all
`W, Z, Kstar, m` and `c_shift` satisfying `0 ≤ c_shift ≤ c_ceil`, `D_max = 2 * W + c_ceil`,
`S.natDegree ≤ Z`, `D_max + Kstar ≤ Z`, and `2 * Z ≤ m - Kstar`:
`|∑ d ∈ Icc 1 D_max, g W (c_shift - d) * (1 / q^(m + d)) * ∑ L ∈ remSqfCoprime, μ(L)|
  ≤ C_unif * (D_max + Kstar) / (Z + 1)`. -/
theorem gen_uniform_term_bound {S : K[X]} (hSmon : S.Monic) (c_ceil : ℕ) :
    ∃ C_unif : ℝ, 0 < C_unif ∧ ∀ {W Z Kstar m : ℕ} {c_shift : ℝ},
      1 ≤ W → 1 ≤ Kstar → S.natDegree ≤ Z →
      0 ≤ c_shift → c_shift ≤ (c_ceil : ℝ) →
      2 * W + c_ceil + Kstar ≤ Z → 2 * Z ≤ m - Kstar → Kstar ≤ m →
      let D_max := 2 * W + c_ceil
      |∑ d ∈ Finset.Icc 1 D_max, g (W : ℝ) (c_shift - (d : ℝ)) *
        ((1 / (Fintype.card K : ℝ) ^ (m + d)) *
          ∑ L ∈ remSqfCoprime K S Z Kstar m d, (CP20.mobius L : ℝ))| ≤
        C_unif * ((D_max + Kstar : ℕ) : ℝ) / ((Z : ℝ) + 1) := by
  obtain ⟨hu_bd, ⟨D_S, hD_S_pos, hD_S⟩, _⟩ := uCoeff_bounds (K := K) hSmon.ne_zero
  set C_S : ℝ := 2 * (3 : ℝ) ^ (CP20.Divisor.primes S).card
  have hC_S_pos : 0 < C_S := by positivity
  set M_wt : ℝ := 2 * C_S * (4 * (c_ceil : ℝ) + 16) + 8 * D_S
  set C_unif : ℝ := M_wt * (8 * Real.exp 4)
  refine ⟨C_unif, by positivity, fun {W Z Kstar m c_shift} hW1 hK1 hSZ hc0 hc_le hDKZ h2ZmK hKm => ?_⟩
  dsimp only
  set D_max := 2 * W + c_ceil
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hg0 : g (W : ℝ) 0 = 0 := g_eq_self hW_pos (by simp [hW_pos.le])
  -- Step 1: Apply `gen_remSqfCoprime_uniform_single_d_eq` to each `d ∈ Icc 1 D_max`
  have hrew1 :
      ∑ d ∈ Finset.Icc 1 D_max, g (W : ℝ) (c_shift - (d : ℝ)) *
        ((1 / (Fintype.card K : ℝ) ^ (m + d)) *
          ∑ L ∈ remSqfCoprime K S Z Kstar m d, (CP20.mobius L : ℝ)) =
      ∑ d ∈ Finset.Icc 1 D_max, ∑ s ∈ Finset.range (d + Kstar),
        g (W : ℝ) (c_shift - (d : ℝ)) * uCoeff K S s * bRough K Z (m + d - s) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
    rw [gen_remSqfCoprime_uniform_single_d_eq hSmon hSZ (by omega) (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  -- Step 2: Re-index the double sum by `k = m + d - s ∈ Ioc (m - Kstar) (m + D_max)`!
  -- For fixed `k`, `d = k + s - m`, so `s` ranges over `{s ∈ range (D_max + Kstar) | m < k + s ∧ k + s ≤ m + D_max}`!
  let sSet : ℕ → Finset ℕ := fun k =>
    (Finset.range (D_max + Kstar)).filter (fun s => m < k + s ∧ k + s ≤ m + D_max)
  have hswap :
      ∑ d ∈ Finset.Icc 1 D_max, ∑ s ∈ Finset.range (d + Kstar),
        g (W : ℝ) (c_shift - (d : ℝ)) * uCoeff K S s * bRough K Z (m + d - s) =
      ∑ k ∈ Finset.Ioc (m - Kstar) (m + D_max),
        bRough K Z k *
          ∑ s ∈ sSet k, g (W : ℝ) (c_shift - ((k + s - m : ℕ) : ℝ)) * uCoeff K S s := by
    let lhsSet : Finset (Σ d : ℕ, ℕ) := (Finset.Icc 1 D_max).sigma (fun d => Finset.range (d + Kstar))
    let rhsSet : Finset (Σ k : ℕ, ℕ) := (Finset.Ioc (m - Kstar) (m + D_max)).sigma sSet
    have hlhs_sig :
        ∑ d ∈ Finset.Icc 1 D_max, ∑ s ∈ Finset.range (d + Kstar),
          g (W : ℝ) (c_shift - (d : ℝ)) * uCoeff K S s * bRough K Z (m + d - s) =
        ∑ p ∈ lhsSet, g (W : ℝ) (c_shift - (p.1 : ℝ)) * uCoeff K S p.2 * bRough K Z (m + p.1 - p.2) :=
      (Finset.sum_sigma (Finset.Icc 1 D_max) (fun d => Finset.range (d + Kstar))
        (fun p => g (W : ℝ) (c_shift - (p.1 : ℝ)) * uCoeff K S p.2 * bRough K Z (m + p.1 - p.2))).symm
    have hrhs_sig :
        ∑ k ∈ Finset.Ioc (m - Kstar) (m + D_max),
          bRough K Z k * ∑ s ∈ sSet k, g (W : ℝ) (c_shift - ((k + s - m : ℕ) : ℝ)) * uCoeff K S s =
        ∑ p ∈ rhsSet, g (W : ℝ) (c_shift - ((p.1 + p.2 - m : ℕ) : ℝ)) * uCoeff K S p.2 * bRough K Z p.1 := by
      dsimp only [rhsSet]
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hlhs_sig, hrhs_sig]
    refine Finset.sum_bij (fun p _ => ⟨m + p.1 - p.2, p.2⟩) ?_ ?_ ?_ ?_
    · rintro ⟨d, s⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hd, hs⟩
      dsimp only at hd hs ⊢
      obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
      have hs_lt : s < d + Kstar := Finset.mem_range.mp hs
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · dsimp only; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      · dsimp only [sSet]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
    · rintro ⟨d₁, s₁⟩ hp₁ ⟨d₂, s₂⟩ hp₂ hEq
      rcases Finset.mem_sigma.mp hp₁ with ⟨hd₁, hs₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨hd₂, hs₂⟩
      dsimp only at hd₁ hs₁ hd₂ hs₂ hEq
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hd₁
      obtain ⟨_, _⟩ := Finset.mem_Icc.mp hd₂
      have := Finset.mem_range.mp hs₁; have := Finset.mem_range.mp hs₂
      injection hEq with h1 h2
      subst h2
      have : d₁ = d₂ := by omega
      subst this; rfl
    · rintro ⟨k, s⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hk, hs⟩
      dsimp only at hk hs
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
      dsimp only [sSet] at hs
      obtain ⟨hsr, hgt, hle⟩ := Finset.mem_filter.mp hs
      have hsr' : s < D_max + Kstar := Finset.mem_range.mp hsr
      refine ⟨⟨k + s - m, s⟩, ?_, ?_⟩
      · refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · dsimp only; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · dsimp only; exact Finset.mem_range.mpr (by omega)
      · apply Sigma.ext
        · dsimp only; omega
        · exact HEq.rfl
    · rintro ⟨d, s⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hd, hs⟩
      obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
      have hs_lt : s < d + Kstar := Finset.mem_range.mp hs
      dsimp only
      rw [show m + d - s + s - m = d by omega]
  rw [hrew1, hswap]
  -- Step 3: Bound the inner weight `|∑ s ∈ sSet k, g W (c_shift - (k + s - m)) * uCoeff K S s| ≤ M_wt`!
  have hwt_bd : ∀ k ∈ Finset.Ioc (m - Kstar) (m + D_max),
      |∑ s ∈ sSet k, g (W : ℝ) (c_shift - ((k + s - m : ℕ) : ℝ)) * uCoeff K S s| ≤ M_wt := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
    by_cases hkm : k ≤ m
    · -- Regime 1 (`m - Kstar < k ≤ m`): `k + s - m ≤ s`, so `|g W (c_shift - (k + s - m))| ≤ 2 * (c_ceil + s)`!
      calc
        |∑ s ∈ sSet k, g (W : ℝ) (c_shift - ((k + s - m : ℕ) : ℝ)) * uCoeff K S s|
            ≤ ∑ s ∈ sSet k, |g (W : ℝ) (c_shift - ((k + s - m : ℕ) : ℝ)) * uCoeff K S s| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s ∈ sSet k, (2 * ((c_ceil : ℝ) + (s : ℝ))) * (C_S * ((3 : ℝ) / 4) ^ s) := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [abs_mul]
              have hg_lip : |g (W : ℝ) (c_shift - ((k + s - m : ℕ) : ℝ))| ≤ 2 * ((c_ceil : ℝ) + (s : ℝ)) := by
                have hlip := g_lipschitz hW_pos (c_shift - ((k + s - m : ℕ) : ℝ)) 0
                rw [hg0, sub_zero, sub_zero] at hlip
                have habs : |c_shift - ((k + s - m : ℕ) : ℝ)| ≤ (c_ceil : ℝ) + (s : ℝ) := by
                  have hle_s : ((k + s - m : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show k + s - m ≤ s by omega)
                  have h1 := abs_sub c_shift ((k + s - m : ℕ) : ℝ)
                  have h2 : |((k + s - m : ℕ) : ℝ)| = ((k + s - m : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
                  rw [abs_of_nonneg hc0, h2] at h1
                  linarith
                linarith
              exact mul_le_mul hg_lip (hu_bd s) (abs_nonneg _) (by positivity)
        _ ≤ ∑ s ∈ Finset.range (D_max + Kstar), (2 * ((c_ceil : ℝ) + (s : ℝ))) * (C_S * ((3 : ℝ) / 4) ^ s) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = 2 * C_S * ((c_ceil : ℝ) * ∑ s ∈ Finset.range (D_max + Kstar), ((3 : ℝ) / 4) ^ s +
              ∑ s ∈ Finset.range (D_max + Kstar), (s : ℝ) * ((3 : ℝ) / 4) ^ s) := by
              rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ ≤ 2 * C_S * ((c_ceil : ℝ) * 4 + 16) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have h1 := mul_le_mul_of_nonneg_left (sum_three_fourths_pow_le (D_max + Kstar)) (Nat.cast_nonneg c_ceil)
              have h2 := sum_mul_three_fourths_pow_le (D_max + Kstar)
              linarith
        _ ≤ M_wt := by dsimp only [M_wt]; linarith [hD_S_pos]
    · -- Regime 2 (`m < k ≤ m + D_max`): extend `s` to `range (D_max + 1)` using `g = 0` for `e + s > D_max`,
      -- then subtract `g W (c_shift - e) * ∑_{s=0}^{D_max} uCoeff K S s`!
      set e := k - m
      have he1 : 1 ≤ e := by omega
      have heD : e ≤ D_max := by omega
      have hsSet_eq : sSet k = Finset.range (D_max - e + 1) := by
        ext s; simp only [sSet, Finset.mem_filter, Finset.mem_range]; omega
      have hextend :
          ∑ s ∈ sSet k, g (W : ℝ) (c_shift - ((k + s - m : ℕ) : ℝ)) * uCoeff K S s =
          ∑ s ∈ Finset.range (D_max + 1), g (W : ℝ) (c_shift - (e : ℝ) - (s : ℝ)) * uCoeff K S s := by
        rw [hsSet_eq]
        have hrew_arg : ∀ s ∈ Finset.range (D_max - e + 1),
            g (W : ℝ) (c_shift - ((k + s - m : ℕ) : ℝ)) * uCoeff K S s =
            g (W : ℝ) (c_shift - (e : ℝ) - (s : ℝ)) * uCoeff K S s := by
          intro s _
          have : ((k + s - m : ℕ) : ℝ) = (e : ℝ) + (s : ℝ) := by
            have : k + s - m = e + s := by omega
            rw [this, Nat.cast_add]
          rw [this, sub_add_eq_sub_sub]
        rw [Finset.sum_congr rfl hrew_arg]
        refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
        intro s hs hnot
        have hsgt : D_max - e < s := by
          simp only [Finset.mem_range] at hs hnot; omega
        have hge2W : 2 * (W : ℝ) ≤ |c_shift - (e : ℝ) - (s : ℝ)| := by
          have hes : (D_max : ℝ) ≤ (e : ℝ) + (s : ℝ) := by exact_mod_cast (show D_max ≤ e + s by omega)
          have hD_r : (D_max : ℝ) = 2 * (W : ℝ) + (c_ceil : ℝ) := by dsimp only [D_max]; push_cast; ring
          rw [abs_of_nonpos (by linarith)]
          linarith
        rw [g_eq_zero hW_pos hge2W, zero_mul]
      rw [hextend]
      have hdecomp :
          ∑ s ∈ Finset.range (D_max + 1), g (W : ℝ) (c_shift - (e : ℝ) - (s : ℝ)) * uCoeff K S s =
          (∑ s ∈ Finset.range (D_max + 1),
            (g (W : ℝ) (c_shift - (e : ℝ) - (s : ℝ)) - g (W : ℝ) (c_shift - (e : ℝ))) * uCoeff K S s) +
          g (W : ℝ) (c_shift - (e : ℝ)) * (∑ s ∈ Finset.range (D_max + 1), uCoeff K S s) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hdecomp]
      refine (abs_add_le _ _).trans ?_
      have hp1 :
          |∑ s ∈ Finset.range (D_max + 1),
            (g (W : ℝ) (c_shift - (e : ℝ) - (s : ℝ)) - g (W : ℝ) (c_shift - (e : ℝ))) * uCoeff K S s| ≤
          32 * C_S := by
        calc
          |∑ s ∈ Finset.range (D_max + 1), _|
              ≤ ∑ s ∈ Finset.range (D_max + 1), |_| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ Finset.range (D_max + 1), (2 * (s : ℝ)) * (C_S * ((3 : ℝ) / 4) ^ s) := by
                refine Finset.sum_le_sum fun s _ => ?_
                rw [abs_mul]
                have hlip := g_lipschitz hW_pos (c_shift - (e : ℝ) - (s : ℝ)) (c_shift - (e : ℝ))
                have hsub : |(c_shift - (e : ℝ) - (s : ℝ)) - (c_shift - (e : ℝ))| = (s : ℝ) := by
                  rw [show (c_shift - (e : ℝ) - (s : ℝ)) - (c_shift - (e : ℝ)) = -(s : ℝ) by ring,
                    abs_neg, abs_of_nonneg (Nat.cast_nonneg s)]
                rw [hsub] at hlip
                exact mul_le_mul hlip (hu_bd s) (abs_nonneg _) (by positivity)
          _ = 2 * C_S * ∑ s ∈ Finset.range (D_max + 1), (s : ℝ) * ((3 : ℝ) / 4) ^ s := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => by ring
          _ ≤ 2 * C_S * 16 := mul_le_mul_of_nonneg_left (sum_mul_three_fourths_pow_le _) (by positivity)
          _ = 32 * C_S := by ring
      have hp2 :
          |g (W : ℝ) (c_shift - (e : ℝ)) * (∑ s ∈ Finset.range (D_max + 1), uCoeff K S s)| ≤ 8 * D_S := by
        rw [abs_mul]
        have hg_le : |g (W : ℝ) (c_shift - (e : ℝ))| ≤ 2 * (W : ℝ) := abs_g_le hW_pos _
        have hsum_le : |∑ s ∈ Finset.range (D_max + 1), uCoeff K S s| ≤ D_S * ((3 : ℝ) / 4) ^ W := by
          refine (hD_S D_max).trans (mul_le_mul_of_nonneg_left ?_ hD_S_pos.le)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : W ≤ D_max)
        have hmul := mul_le_mul hg_le hsum_le (abs_nonneg _) (by positivity)
        have hW34 := mul_three_fourths_pow_le_four W
        have hrew_mul : 2 * (W : ℝ) * (D_S * ((3 : ℝ) / 4) ^ W) = 2 * D_S * ((W : ℝ) * ((3 : ℝ) / 4) ^ W) := by ring
        rw [hrew_mul] at hmul
        nlinarith [hD_S_pos]
      dsimp only [M_wt]
      have hnn : 0 ≤ 2 * C_S * (4 * (c_ceil : ℝ)) := by positivity
      linarith
  -- Step 4: Combine with `rough_mobius_mean_bound` over `k ∈ Ioc (m - Kstar) (m + D_max)`!
  calc
    |∑ k ∈ Finset.Ioc (m - Kstar) (m + D_max), _|
        ≤ ∑ k ∈ Finset.Ioc (m - Kstar) (m + D_max), |_| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Ioc (m - Kstar) (m + D_max), (8 * Real.exp 4 / ((Z : ℝ) + 1)) * M_wt := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [abs_mul]
          have hb : |bRough K Z k| ≤ 8 * Real.exp 4 / ((Z : ℝ) + 1) :=
            rough_mobius_mean_bound K (by have := (Finset.mem_Ioc.mp hk).1; omega)
          exact mul_le_mul hb (hwt_bd k hk) (abs_nonneg _) (by positivity)
    _ = ((Finset.Ioc (m - Kstar) (m + D_max)).card : ℝ) * ((8 * Real.exp 4 / ((Z : ℝ) + 1)) * M_wt) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = C_unif * ((D_max + Kstar : ℕ) : ℝ) / ((Z : ℝ) + 1) := by
          rw [Nat.card_Ioc, show m + D_max - (m - Kstar) = D_max + Kstar by omega]
          dsimp only [C_unif]; ring

/-- Nonpositive-degree absolute divisor sum on `Y₀ = monicGenY A₀ B₀ γ F` (`CP20-Q4 §§8, 10`). -/
def genNonposAbsSum (A₀ B₀ : K[X]) (γ : K) (Z Kstar W m : ℕ) (c_shift : ℝ) (F : K[X]) : ℝ :=
  ∑ V_set ∈ (largePrimes Z (monicGenY A₀ B₀ γ F)).powerset.filter (fun S => m - Kstar < CP20.Divisor.weight S),
    ∑ U_set ∈ (smallPrimes Z (monicGenY A₀ B₀ γ F)).powerset.filter
        (fun T => CP20.Divisor.weight V_set + CP20.Divisor.weight T ≤ m),
      |g (W : ℝ) (c_shift - (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (m : ℝ)))|

/-- **Step E2 (`gen_nonpos_extension_bound`)**:
The average of `genNonposAbsSum` over an admissible class `polyClass K S f₀ m` is
`≤ 16 * exp 4 * (c_ceil + Kstar) * Kstar^2 / (Z + 1)`. -/
theorem gen_nonpos_extension_bound {A₀ B₀ S f₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0) (hSmon : S.Monic)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    {γ : K} (hγ : γ ≠ 0) {n m W Z Kstar c_ceil : ℕ} {c_shift : ℝ}
    (hdegB : B₀.natDegree < 2 * n + A₀.natDegree) (hSm : S.natDegree + m ≤ n)
    (hf₀ : f₀ ∈ polyBox K γ n) (hadm : IsCoprime (A₀ * f₀ ^ 2 + B₀) S)
    (hW1 : 1 ≤ W) (hKm : Kstar ≤ m) (hSZ : S.natDegree ≤ Z)
    (h2Z : 2 * Z ≤ m - 2 * Kstar) (hKZ : Kstar ≤ Z)
    (hc0 : 0 ≤ c_shift) (hc_le : c_shift ≤ (c_ceil : ℝ)) :
    finAvg (polyClass K S f₀ m) (genNonposAbsSum A₀ B₀ γ Z Kstar W m c_shift) ≤
      16 * Real.exp 4 * ((c_ceil : ℝ) + (Kstar : ℝ)) * (Kstar : ℝ) ^ 2 / ((Z : ℝ) + 1) := by
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  let dom : Finset (ℕ × ℕ) := (Finset.Ioc (m - Kstar) m) ×ˢ (Finset.range Kstar)
  have hpt_le : ∀ F ∈ polyClass K S f₀ m,
      genNonposAbsSum A₀ B₀ γ Z Kstar W m c_shift F ≤
        ∑ ms ∈ dom, (2 * ((c_ceil : ℝ) + (Kstar : ℝ))) *
          ∑ U ∈ sqfMonicsCoprime K S ms.2,
            ∑ V ∈ roughSqfMonics K Z (ms.1 - ms.2),
              if (U * V) ∣ (A₀ * F ^ 2 + B₀) then (1 : ℝ) else 0 := by
    intro F hF
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hF
    have hFbox := polyClass_subset_polyBox hSmon hf₀ hSm (Finset.mem_image.mpr ⟨T, hT, rfl⟩)
    have hcopY := isCoprime_quad_of_mem_polyClass (T := T) hadm
    obtain ⟨hYm, hYsq, _, hassoc, hcopM⟩ := monicGenY_props hA₀ hW₀ hS_bad hγ hdegB hFbox hcopY
    unfold genNonposAbsSum
    have hstep1 :
        ∑ V_set ∈ (largePrimes Z (monicGenY A₀ B₀ γ (f₀ + S * T))).powerset.filter
            (fun S' => m - Kstar < CP20.Divisor.weight S'),
          ∑ U_set ∈ (smallPrimes Z (monicGenY A₀ B₀ γ (f₀ + S * T))).powerset.filter
              (fun T' => CP20.Divisor.weight V_set + CP20.Divisor.weight T' ≤ m),
            |g (W : ℝ) (c_shift - (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (m : ℝ)))| ≤
        ∑ V_set ∈ (largePrimes Z (monicGenY A₀ B₀ γ (f₀ + S * T))).powerset.filter
            (fun S' => m - Kstar < CP20.Divisor.weight S'),
          ∑ U_set ∈ (smallPrimes Z (monicGenY A₀ B₀ γ (f₀ + S * T))).powerset.filter
              (fun T' => CP20.Divisor.weight V_set + CP20.Divisor.weight T' ≤ m),
            (2 * ((c_ceil : ℝ) + (Kstar : ℝ))) := by
      refine Finset.sum_le_sum fun S' hS' => Finset.sum_le_sum fun T' hT' => ?_
      have hSgt : m - Kstar < CP20.Divisor.weight S' := (Finset.mem_filter.mp hS').2
      have hSTle : CP20.Divisor.weight S' + CP20.Divisor.weight T' ≤ m := (Finset.mem_filter.mp hT').2
      have hg0 : g (W : ℝ) 0 = 0 := g_eq_self hW_pos (by simp [hW_pos.le])
      have hlip := g_lipschitz hW_pos
        (c_shift - (((CP20.Divisor.weight S' + CP20.Divisor.weight T' : ℕ) : ℝ) - (m : ℝ))) 0
      rw [hg0, sub_zero, sub_zero] at hlip
      have habs : |c_shift - (((CP20.Divisor.weight S' + CP20.Divisor.weight T' : ℕ) : ℝ) - (m : ℝ))| ≤
          (c_ceil : ℝ) + (Kstar : ℝ) := by
        have h1 : (m : ℝ) - (Kstar : ℝ) ≤ ((CP20.Divisor.weight S' + CP20.Divisor.weight T' : ℕ) : ℝ) := by
          have : m - Kstar ≤ CP20.Divisor.weight S' + CP20.Divisor.weight T' := by omega
          have hcast : ((m - Kstar : ℕ) : ℝ) ≤ ((CP20.Divisor.weight S' + CP20.Divisor.weight T' : ℕ) : ℝ) := by
            exact_mod_cast this
          rw [Nat.cast_sub hKm] at hcast; exact hcast
        have h2 : ((CP20.Divisor.weight S' + CP20.Divisor.weight T' : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast hSTle
        rw [abs_le]; constructor <;> linarith
      linarith
    refine hstep1.trans ?_
    let lhsSet : Finset (Finset K[X] × Finset K[X]) :=
      ((largePrimes Z (monicGenY A₀ B₀ γ (f₀ + S * T))).powerset.filter (fun S' => m - Kstar < CP20.Divisor.weight S') ×ˢ
        (smallPrimes Z (monicGenY A₀ B₀ γ (f₀ + S * T))).powerset).filter
        (fun p => CP20.Divisor.weight p.1 + CP20.Divisor.weight p.2 ≤ m)
    let rhsFam : (ℕ × ℕ) → Finset (K[X] × K[X]) := fun ms =>
      (sqfMonicsCoprime K S ms.2 ×ˢ roughSqfMonics K Z (ms.1 - ms.2)).filter
        (fun uv => (uv.1 * uv.2) ∣ (A₀ * (f₀ + S * T) ^ 2 + B₀))
    let rhsSet : Finset (Σ ms : ℕ × ℕ, K[X] × K[X]) := dom.sigma rhsFam
    have hlhs_eq :
        ∑ V_set ∈ (largePrimes Z (monicGenY A₀ B₀ γ (f₀ + S * T))).powerset.filter
            (fun S' => m - Kstar < CP20.Divisor.weight S'),
          ∑ U_set ∈ (smallPrimes Z (monicGenY A₀ B₀ γ (f₀ + S * T))).powerset.filter
              (fun T' => CP20.Divisor.weight V_set + CP20.Divisor.weight T' ≤ m),
            (2 * ((c_ceil : ℝ) + (Kstar : ℝ))) =
        (lhsSet.card : ℝ) * (2 * ((c_ceil : ℝ) + (Kstar : ℝ))) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      symm; dsimp only [lhsSet]; rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun S' _ => (Finset.sum_filter _ _).symm
    have hrhs_eq :
        ∑ ms ∈ dom, (2 * ((c_ceil : ℝ) + (Kstar : ℝ))) *
          ∑ U ∈ sqfMonicsCoprime K S ms.2,
            ∑ V ∈ roughSqfMonics K Z (ms.1 - ms.2),
              (if (U * V) ∣ (A₀ * (f₀ + S * T) ^ 2 + B₀) then (1 : ℝ) else 0) =
        (rhsSet.card : ℝ) * (2 * ((c_ceil : ℝ) + (Kstar : ℝ))) := by
      have hcard : (rhsSet.card : ℝ) =
          ∑ ms ∈ dom, ∑ U ∈ sqfMonicsCoprime K S ms.2, ∑ V ∈ roughSqfMonics K Z (ms.1 - ms.2),
            if (U * V) ∣ (A₀ * (f₀ + S * T) ^ 2 + B₀) then (1 : ℝ) else 0 := by
        dsimp only [rhsSet, rhsFam]
        rw [Finset.card_sigma, Nat.cast_sum]
        refine Finset.sum_congr rfl fun ms _ => ?_
        rw [← Finset.sum_product', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ms _ => by ring
    rw [hlhs_eq, hrhs_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    suffices hcard_le : lhsSet.card ≤ rhsSet.card by exact_mod_cast hcard_le
    let φ : Finset K[X] × Finset K[X] → Σ ms : ℕ × ℕ, K[X] × K[X] := fun p =>
      ⟨(CP20.Divisor.weight p.1 + CP20.Divisor.weight p.2, CP20.Divisor.weight p.2),
        (CP20.Divisor.block p.2, CP20.Divisor.block p.1)⟩
    refine Finset.card_le_card_of_injOn φ ?_ ?_
    · rintro ⟨S', T'⟩ hp
      rw [Finset.mem_coe] at hp ⊢
      obtain ⟨hprod, hSTle⟩ := Finset.mem_filter.mp hp
      dsimp only at hprod hSTle
      obtain ⟨hS', hT'⟩ := Finset.mem_product.mp hprod
      dsimp only at hS' hT'
      obtain ⟨hSpow, hSgt⟩ := Finset.mem_filter.mp hS'
      have hSsub : S' ⊆ CP20.Divisor.primes (monicGenY A₀ B₀ γ (f₀ + S * T)) :=
        (Finset.mem_powerset.mp hSpow).trans (Finset.filter_subset _ _)
      have hTsub : T' ⊆ CP20.Divisor.primes (monicGenY A₀ B₀ γ (f₀ + S * T)) :=
        (Finset.mem_powerset.mp hT').trans (Finset.filter_subset _ _)
      have hSbp := CP20.Divisor.block_props hYm hSsub
      have hTbp := CP20.Divisor.block_props hYm hTsub
      have hSsq : Squarefree (CP20.Divisor.block S') := hYsq.squarefree_of_dvd hSbp.2.1
      have hTsq : Squarefree (CP20.Divisor.block T') := hYsq.squarefree_of_dvd hTbp.2.1
      have hTcopS : IsCoprime (CP20.Divisor.block T') S := by
        obtain ⟨Q, hQ⟩ := hTbp.2.1
        rw [hQ] at hcopM; exact hcopM.of_mul_left_left
      have hST_disj : Disjoint S' T' :=
        Disjoint.mono (Finset.mem_powerset.mp hSpow) (Finset.mem_powerset.mp hT')
          (smallPrimes_disjoint_largePrimes Z (monicGenY A₀ B₀ γ (f₀ + S * T))).symm
      have hprod_dvd : CP20.Divisor.block T' * CP20.Divisor.block S' ∣ (A₀ * (f₀ + S * T) ^ 2 + B₀) := by
        have hunion : CP20.Divisor.block T' * CP20.Divisor.block S' = CP20.Divisor.block (T' ∪ S') := by
          unfold CP20.Divisor.block; exact (Finset.prod_union hST_disj.symm).symm
        rw [hunion]
        exact hassoc.dvd_iff_dvd_right.mp (CP20.Divisor.block_props hYm (Finset.union_subset hTsub hSsub)).2.1
      have hS_rough : CP20.Divisor.block S' ∈ roughSqfMonics K Z (CP20.Divisor.weight S') := by
        refine Finset.mem_filter.mpr ⟨mem_sqfMonics.mpr ⟨hSbp.1, hSbp.2.2.2.1, hSsq⟩, ?_⟩
        intro P hPm hPi hPdeg hPS
        have hPpr : P ∈ CP20.Divisor.primes (CP20.Divisor.block S') :=
          (CP20.Divisor.mem_primes hSbp.1.ne_zero).mpr ⟨hPi, hPm, hPS⟩
        have hSpr : CP20.Divisor.primes (CP20.Divisor.block S') = S' := by
          unfold CP20.Divisor.primes; rw [hSbp.2.2.1]; ext Q; simp
        rw [hSpr] at hPpr
        have := (Finset.mem_filter.mp (Finset.mem_powerset.mp hSpow hPpr)).2
        omega
      refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
      · dsimp only [φ]
        exact Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hSTle⟩, Finset.mem_range.mpr (by omega)⟩
      · dsimp only [φ, rhsFam]
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨mem_sqfMonics.mpr ⟨hTbp.1, hTbp.2.2.2.1, hTsq⟩, hTcopS⟩, ?_⟩, hprod_dvd⟩
        rwa [Nat.add_sub_cancel]
    · rintro ⟨S₁, T₁⟩ hp₁ ⟨S₂, T₂⟩ hp₂ hEq
      rw [Finset.mem_coe] at hp₁ hp₂
      have hS₁sub : S₁ ⊆ CP20.Divisor.primes (monicGenY A₀ B₀ γ (f₀ + S * T)) :=
        (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1).trans
          (Finset.filter_subset _ _)
      have hT₁sub : T₁ ⊆ CP20.Divisor.primes (monicGenY A₀ B₀ γ (f₀ + S * T)) :=
        (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2).trans
          (Finset.filter_subset _ _)
      have hS₂sub : S₂ ⊆ CP20.Divisor.primes (monicGenY A₀ B₀ γ (f₀ + S * T)) :=
        (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1).1).trans
          (Finset.filter_subset _ _)
      have hT₂sub : T₂ ⊆ CP20.Divisor.primes (monicGenY A₀ B₀ γ (f₀ + S * T)) :=
        (Finset.mem_powerset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2).trans
          (Finset.filter_subset _ _)
      have hpair : (CP20.Divisor.block T₁, CP20.Divisor.block S₁) = (CP20.Divisor.block T₂, CP20.Divisor.block S₂) := by
        have := congrArg Sigma.snd hEq; simpa [φ] using this
      have hTeq_b : CP20.Divisor.block T₁ = CP20.Divisor.block T₂ := congrArg Prod.fst hpair
      have hSeq_b : CP20.Divisor.block S₁ = CP20.Divisor.block S₂ := congrArg Prod.snd hpair
      have hS₁p := (CP20.Divisor.block_props hYm hS₁sub).2.2.1
      have hS₂p := (CP20.Divisor.block_props hYm hS₂sub).2.2.1
      have hT₁p := (CP20.Divisor.block_props hYm hT₁sub).2.2.1
      have hT₂p := (CP20.Divisor.block_props hYm hT₂sub).2.2.1
      have hSeq : S₁ = S₂ := by
        have hval : S₁.val = S₂.val := by rw [← hS₁p, ← hS₂p, hSeq_b]
        exact Finset.val_injective hval
      have hTeq : T₁ = T₂ := by
        have hval : T₁.val = T₂.val := by rw [← hT₁p, ← hT₂p, hTeq_b]
        exact Finset.val_injective hval
      subst hSeq; subst hTeq; rfl
  -- Average over `polyClass K S f₀ m` using `card_polyClass_dvd_generalQuad` + `rough_sqfMonics_density_le`!
  have havg :
      finAvg (polyClass K S f₀ m) (genNonposAbsSum A₀ B₀ γ Z Kstar W m c_shift) ≤
      ∑ ms ∈ dom, (2 * ((c_ceil : ℝ) + (Kstar : ℝ))) *
        (((sqfMonicsCoprime K S ms.2).card : ℝ) / (Fintype.card K : ℝ) ^ ms.2) *
        (((roughSqfMonics K Z (ms.1 - ms.2)).card : ℝ) / (Fintype.card K : ℝ) ^ (ms.1 - ms.2)) := by
    unfold finAvg
    rw [card_polyClass hSmon.ne_zero m, Nat.cast_pow]
    have hsum_le := Finset.sum_le_sum hpt_le
    refine (div_le_div_of_nonneg_right hsum_le (by positivity)).trans (le_of_eq ?_)
    rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ms hms => ?_
    obtain ⟨hm_mem, hs_mem⟩ := Finset.mem_product.mp hms
    obtain ⟨hmlo, hmhi⟩ := Finset.mem_Ioc.mp hm_mem
    have hsK : ms.2 < Kstar := Finset.mem_range.mp hs_mem
    have hsZ : ms.2 < Z := lt_of_lt_of_le hsK hKZ
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner :
        ∑ U ∈ sqfMonicsCoprime K S ms.2,
          ∑ F ∈ polyClass K S f₀ m,
            ∑ V ∈ roughSqfMonics K Z (ms.1 - ms.2),
              (if (U * V) ∣ (A₀ * F ^ 2 + B₀) then (1 : ℝ) else 0) =
        ∑ U ∈ sqfMonicsCoprime K S ms.2,
          ∑ V ∈ roughSqfMonics K Z (ms.1 - ms.2), (Fintype.card K : ℝ) ^ (m - ms.1) := by
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun V hV => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      obtain ⟨hUsqf, hUcopS⟩ := Finset.mem_filter.mp hU
      have hVcopS := isCoprime_of_rough_of_natDegree_le hSmon.ne_zero hSZ hV
      obtain ⟨_, hUVsq, _, _⟩ := smooth_rough_coprime_decomp hsZ hUsqf hV
      obtain ⟨hUm, hUd, _⟩ := mem_sqfMonics.mp hUsqf
      obtain ⟨hVm, hVd, _⟩ := mem_sqfMonics.mp (Finset.mem_filter.mp hV).1
      have hUVm : (U * V).Monic := hUm.mul hVm
      have hUVcopS : IsCoprime (U * V) S := hUcopS.mul_left hVcopS
      have hUVcopA := isCoprime_A₀_of_isCoprime_S hA₀ hW₀ hS_bad hUVcopS
      have hUVd : (U * V).natDegree = ms.1 := by rw [natDegree_mul hUm.ne_zero hVm.ne_zero, hUd, hVd]; omega
      rw [card_polyClass_dvd_generalQuad hSmon.ne_zero hUVm hUVsq hUVcopA hUVcopS (hUVd ▸ hmhi), hUVd, Nat.cast_pow]
    rw [hinner]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hpow : (Fintype.card K : ℝ) ^ m =
        (Fintype.card K : ℝ) ^ (m - ms.1) * (Fintype.card K : ℝ) ^ ms.2 * (Fintype.card K : ℝ) ^ (ms.1 - ms.2) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hpow]
    have h1 : (Fintype.card K : ℝ) ^ (m - ms.1) ≠ 0 := (pow_pos hq_pos _).ne'
    have h2 : (Fintype.card K : ℝ) ^ ms.2 ≠ 0 := (pow_pos hq_pos _).ne'
    have h3 : (Fintype.card K : ℝ) ^ (ms.1 - ms.2) ≠ 0 := (pow_pos hq_pos _).ne'
    field_simp [h1, h2, h3]
  refine havg.trans ?_
  have hterm_le : ∀ ms ∈ dom,
      (2 * ((c_ceil : ℝ) + (Kstar : ℝ))) *
        (((sqfMonicsCoprime K S ms.2).card : ℝ) / (Fintype.card K : ℝ) ^ ms.2) *
        (((roughSqfMonics K Z (ms.1 - ms.2)).card : ℝ) / (Fintype.card K : ℝ) ^ (ms.1 - ms.2)) ≤
      (2 * ((c_ceil : ℝ) + (Kstar : ℝ))) * (8 * Real.exp 4 / ((Z : ℝ) + 1)) := by
    intro ms hms
    obtain ⟨hm_mem, hs_mem⟩ := Finset.mem_product.mp hms
    obtain ⟨hmlo, _⟩ := Finset.mem_Ioc.mp hm_mem
    have hsK : ms.2 < Kstar := Finset.mem_range.mp hs_mem
    have hU_le1 : ((sqfMonicsCoprime K S ms.2).card : ℝ) / (Fintype.card K : ℝ) ^ ms.2 ≤ 1 := by
      rw [div_le_one (pow_pos hq_pos _)]
      have h1 : (sqfMonicsCoprime K S ms.2).card ≤ Fintype.card K ^ ms.2 := by
        calc
          (sqfMonicsCoprime K S ms.2).card ≤ (sqfMonics K ms.2).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ ≤ (CP20.Divisor.monics K ms.2).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = Fintype.card K ^ ms.2 := CP20.Divisor.card_monics K ms.2
      exact_mod_cast h1
    have hV_le : ((roughSqfMonics K Z (ms.1 - ms.2)).card : ℝ) / (Fintype.card K : ℝ) ^ (ms.1 - ms.2) ≤
        8 * Real.exp 4 / ((Z : ℝ) + 1) :=
      rough_sqfMonics_density_le K (by omega : 2 * Z ≤ ms.1 - ms.2)
    have h1 := mul_le_of_le_one_right (by positivity : 0 ≤ 2 * ((c_ceil : ℝ) + (Kstar : ℝ))) hU_le1
    exact mul_le_mul h1 hV_le (by positivity) (by positivity)
  calc
    ∑ ms ∈ dom, _
        ≤ ∑ _ms ∈ dom, (2 * ((c_ceil : ℝ) + (Kstar : ℝ))) * (8 * Real.exp 4 / ((Z : ℝ) + 1)) :=
          Finset.sum_le_sum hterm_le
    _ = (dom.card : ℝ) * ((2 * ((c_ceil : ℝ) + (Kstar : ℝ))) * (8 * Real.exp 4 / ((Z : ℝ) + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = 16 * Real.exp 4 * ((c_ceil : ℝ) + (Kstar : ℝ)) * (Kstar : ℝ) ^ 2 / ((Z : ℝ) + 1) := by
          dsimp only [dom]
          rw [Finset.card_product, Nat.card_Ioc, Finset.card_range, Nat.sub_sub_self hKm,
            Nat.cast_mul]
          ring

/-- Extended physical divisor sum on `Y₀ = monicGenY A₀ B₀ γ F` (`CP20-Q4 §§8–10`):
sums `μ(V) * (-1)^|U_set| * g W (c_shift - (deg V + deg U - m))` over all `V_set ⊆ largePrimes Z Y₀`
with `weight V_set > m - Kstar` and ALL `U_set ⊆ smallPrimes Z Y₀`. -/
def genExtendedPhysSum (A₀ B₀ : K[X]) (γ : K) (Z Kstar W m : ℕ) (c_shift : ℝ) (F : K[X]) : ℝ :=
  ∑ V_set ∈ (largePrimes Z (monicGenY A₀ B₀ γ F)).powerset.filter (fun S => m - Kstar < CP20.Divisor.weight S),
    ∑ U_set ∈ (smallPrimes Z (monicGenY A₀ B₀ γ F)).powerset,
      (CP20.mobius (CP20.Divisor.block V_set) : ℝ) * ((-1 : ℝ) ^ U_set.card) *
        g (W : ℝ) (c_shift - (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (m : ℝ)))

/-- **Step E3 (`gen_remSqf_to_extendedPhysSum_diff`)**:
The difference between the positive-`d` physical sum on `remSqfCoprime` and the class average of
`genExtendedPhysSum` is bounded by `finAvg cls (genNonposAbsSum)`. -/
theorem gen_remSqf_to_extendedPhysSum_diff {A₀ B₀ S f₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0) (hSmon : S.Monic)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    {γ : K} (hγ : γ ≠ 0) {n m W Z Kstar c_ceil : ℕ} {c_shift : ℝ}
    (hdegB : B₀.natDegree < 2 * n + A₀.natDegree) (hSm : S.natDegree + m ≤ n)
    (hf₀ : f₀ ∈ polyBox K γ n) (hadm : IsCoprime (A₀ * f₀ ^ 2 + B₀) S)
    (hW1 : 1 ≤ W) (hKm : Kstar ≤ m) (_hDKZ : 2 * W + c_ceil + Kstar ≤ Z) (_hDm : 2 * W + c_ceil ≤ m)
    (_hc0 : 0 ≤ c_shift) (hc_le : c_shift ≤ (c_ceil : ℝ)) :
    let D_max := 2 * W + c_ceil
    |(∑ d ∈ Finset.Icc 1 D_max, g (W : ℝ) (c_shift - (d : ℝ)) *
        ((1 / (Fintype.card K : ℝ) ^ m) *
          ∑ L ∈ remSqfCoprime K S Z Kstar m d,
            (CP20.mobius L : ℝ) * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ))) -
      finAvg (polyClass K S f₀ m) (genExtendedPhysSum A₀ B₀ γ Z Kstar W m c_shift)| ≤
      finAvg (polyClass K S f₀ m) (genNonposAbsSum A₀ B₀ γ Z Kstar W m c_shift) := by
  intro D_max
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  -- Express the positive-`d` physical sum as `finAvg cls (posPhysSum)`
  let posPhysSum : K[X] → ℝ := fun F =>
    ∑ d ∈ Finset.Icc 1 D_max, g (W : ℝ) (c_shift - (d : ℝ)) *
      ∑ L ∈ (remSqfCoprime K S Z Kstar m d).filter (fun L => L ∣ (A₀ * F ^ 2 + B₀)),
        (CP20.mobius L : ℝ)
  have hpos_avg :
      (∑ d ∈ Finset.Icc 1 D_max, g (W : ℝ) (c_shift - (d : ℝ)) *
        ((1 / (Fintype.card K : ℝ) ^ m) *
          ∑ L ∈ remSqfCoprime K S Z Kstar m d,
            (CP20.mobius L : ℝ) * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ))) =
      finAvg (polyClass K S f₀ m) posPhysSum := by
    unfold finAvg posPhysSum
    symm
    rw [card_polyClass hSmon.ne_zero m, Nat.cast_pow, Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
    rw [← Finset.mul_sum, mul_assoc, ← div_eq_mul_inv, one_div_mul_eq_div]
    congr 1; congr 1
    have hswap_F :
        ∑ F ∈ polyClass K S f₀ m,
          ∑ L ∈ (remSqfCoprime K S Z Kstar m d).filter (fun L => L ∣ (A₀ * F ^ 2 + B₀)),
            (CP20.mobius L : ℝ) =
        ∑ L ∈ remSqfCoprime K S Z Kstar m d,
          (((polyClass K S f₀ m).filter (fun F => L ∣ (A₀ * F ^ 2 + B₀))).card : ℝ) * (CP20.mobius L : ℝ) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap_F]
    refine Finset.sum_congr rfl fun L hL => ?_
    obtain ⟨hLcop_sqf, _⟩ := Finset.mem_filter.mp hL
    obtain ⟨hLsqf, hLcopS⟩ := Finset.mem_filter.mp hLcop_sqf
    obtain ⟨hLm, hLd, hLsq⟩ := mem_sqfMonics.mp hLsqf
    have hLcopA := isCoprime_A₀_of_isCoprime_S hA₀ hW₀ hS_bad hLcopS
    have hcnt := card_polyClass_large_divisor_int (A₀ := A₀) (B₀ := B₀) (S := S) (f₀ := f₀)
      hSmon.ne_zero hd1 hLm hLsq hLcopA hLcopS hLd
    have hcnt_r : (((polyClass K S f₀ m).filter (fun F => L ∣ (A₀ * F ^ 2 + B₀))).card : ℝ) =
        (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) := by exact_mod_cast hcnt
    rw [hcnt_r, mul_comm]
  rw [hpos_avg]
  -- Pointwise comparison `|posPhysSum F - genExtendedPhysSum F| ≤ genNonposAbsSum F`!
  have hpt : ∀ F ∈ polyClass K S f₀ m,
      |posPhysSum F - genExtendedPhysSum A₀ B₀ γ Z Kstar W m c_shift F| ≤
        genNonposAbsSum A₀ B₀ γ Z Kstar W m c_shift F := by
    intro F hF
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hF
    have hFbox := polyClass_subset_polyBox hSmon hf₀ hSm (Finset.mem_image.mpr ⟨T, hT, rfl⟩)
    have hcopY := isCoprime_quad_of_mem_polyClass (T := T) hadm
    obtain ⟨hYm, hYsq, _, hassoc, hcopM⟩ := monicGenY_props hA₀ hW₀ hS_bad hγ hdegB hFbox hcopY
    set Y₀ := monicGenY A₀ B₀ γ (f₀ + S * T)
    -- Match `posPhysSum` with the `m < weight V_set + weight U_set ≤ m + D_max` part of `genExtendedPhysSum`!
    have hpos_eq :
        posPhysSum (f₀ + S * T) =
        ∑ V_set ∈ (largePrimes Z Y₀).powerset.filter (fun S' => m - Kstar < CP20.Divisor.weight S'),
          ∑ U_set ∈ (smallPrimes Z Y₀).powerset.filter (fun T' => m < CP20.Divisor.weight V_set + CP20.Divisor.weight T'),
            (CP20.mobius (CP20.Divisor.block V_set) : ℝ) * ((-1 : ℝ) ^ U_set.card) *
              g (W : ℝ) (c_shift - (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (m : ℝ))) := by
      -- First truncate RHS to `weight V_set + weight U_set ≤ m + D_max` since `g W (c_shift - d) = 0` for `d > D_max`!
      have htrunc :
          ∑ V_set ∈ (largePrimes Z Y₀).powerset.filter (fun S' => m - Kstar < CP20.Divisor.weight S'),
            ∑ U_set ∈ (smallPrimes Z Y₀).powerset.filter (fun T' => m < CP20.Divisor.weight V_set + CP20.Divisor.weight T'),
              (CP20.mobius (CP20.Divisor.block V_set) : ℝ) * ((-1 : ℝ) ^ U_set.card) *
                g (W : ℝ) (c_shift - (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (m : ℝ))) =
          ∑ V_set ∈ (largePrimes Z Y₀).powerset.filter (fun S' => m - Kstar < CP20.Divisor.weight S'),
            ∑ U_set ∈ (smallPrimes Z Y₀).powerset.filter
                (fun T' => m < CP20.Divisor.weight V_set + CP20.Divisor.weight T' ∧
                  CP20.Divisor.weight V_set + CP20.Divisor.weight T' ≤ m + D_max),
              (CP20.mobius (CP20.Divisor.block V_set) : ℝ) * ((-1 : ℝ) ^ U_set.card) *
                g (W : ℝ) (c_shift - (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (m : ℝ))) := by
        refine Finset.sum_congr rfl fun V_set _ => ?_
        symm
        refine Finset.sum_subset (fun U_set hU => by
          obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hU; exact Finset.mem_filter.mpr ⟨h1, h2⟩) ?_
        intro U_set hU hnot
        obtain ⟨hUpow, hgt⟩ := Finset.mem_filter.mp hU
        have hgtD : m + D_max < CP20.Divisor.weight V_set + CP20.Divisor.weight U_set := by
          simp only [Finset.mem_filter, hUpow, hgt, true_and] at hnot; omega
        have hge2W : 2 * (W : ℝ) ≤
            |c_shift - (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (m : ℝ))| := by
          have h1 : (m : ℝ) + (D_max : ℝ) ≤ ((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) := by
            exact_mod_cast (show m + D_max ≤ CP20.Divisor.weight V_set + CP20.Divisor.weight U_set by omega)
          have hD_r : (D_max : ℝ) = 2 * (W : ℝ) + (c_ceil : ℝ) := by dsimp only [D_max]; push_cast; ring
          rw [abs_of_nonpos (by linarith)]
          linarith
        rw [g_eq_zero hW_pos hge2W, mul_zero]
      rw [htrunc]
      -- Bijection `(d, L) ↔ (V_set, U_set)`!
      let lhsFam : ℕ → Finset K[X] := fun d =>
        (remSqfCoprime K S Z Kstar m d).filter (fun L => L ∣ (A₀ * (f₀ + S * T) ^ 2 + B₀))
      let lhsSig : Finset (Σ d : ℕ, K[X]) := (Finset.Icc 1 D_max).sigma lhsFam
      let rhsFam : Finset K[X] → Finset (Finset K[X]) := fun V_set =>
        (smallPrimes Z Y₀).powerset.filter
          (fun U_set => m < CP20.Divisor.weight V_set + CP20.Divisor.weight U_set ∧
            CP20.Divisor.weight V_set + CP20.Divisor.weight U_set ≤ m + D_max)
      let rhsSig : Finset (Σ _ : Finset K[X], Finset K[X]) :=
        ((largePrimes Z Y₀).powerset.filter (fun S' => m - Kstar < CP20.Divisor.weight S')).sigma rhsFam
      have hlhs_s : posPhysSum (f₀ + S * T) =
          ∑ p ∈ lhsSig, g (W : ℝ) (c_shift - (p.1 : ℝ)) * (CP20.mobius p.2 : ℝ) := by
        dsimp only [posPhysSum, lhsSig, lhsFam]
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun d _ => Finset.mul_sum _ _ _
      have hrhs_s :
          ∑ V_set ∈ (largePrimes Z Y₀).powerset.filter (fun S' => m - Kstar < CP20.Divisor.weight S'),
            ∑ U_set ∈ rhsFam V_set,
              (CP20.mobius (CP20.Divisor.block V_set) : ℝ) * ((-1 : ℝ) ^ U_set.card) *
                g (W : ℝ) (c_shift - (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (m : ℝ))) =
          ∑ q ∈ rhsSig,
            (CP20.mobius (CP20.Divisor.block q.1) : ℝ) * ((-1 : ℝ) ^ q.2.card) *
              g (W : ℝ) (c_shift - (((CP20.Divisor.weight q.1 + CP20.Divisor.weight q.2 : ℕ) : ℝ) - (m : ℝ))) :=
        (Finset.sum_sigma ((largePrimes Z Y₀).powerset.filter (fun S' => m - Kstar < CP20.Divisor.weight S'))
          rhsFam (fun q => (CP20.mobius (CP20.Divisor.block q.1) : ℝ) * ((-1 : ℝ) ^ q.2.card) *
            g (W : ℝ) (c_shift - (((CP20.Divisor.weight q.1 + CP20.Divisor.weight q.2 : ℕ) : ℝ) - (m : ℝ))))).symm
      rw [hlhs_s, hrhs_s]
      symm
      refine Finset.sum_bij (fun q _ => (⟨CP20.Divisor.weight q.1 + CP20.Divisor.weight q.2 - m,
        CP20.Divisor.block q.1 * CP20.Divisor.block q.2⟩ : Σ _ : ℕ, K[X])) ?_ ?_ ?_ ?_
      · rintro ⟨V_set, U_set⟩ hq
        rcases Finset.mem_sigma.mp hq with ⟨hV, hU⟩
        dsimp only at hV hU
        obtain ⟨hVpow, hVgt⟩ := Finset.mem_filter.mp hV
        dsimp only [rhsFam] at hU
        obtain ⟨hUpow, hgt, hle⟩ := Finset.mem_filter.mp hU
        have hVsub_L : V_set ⊆ largePrimes Z Y₀ := Finset.mem_powerset.mp hVpow
        have hUsub_S : U_set ⊆ smallPrimes Z Y₀ := Finset.mem_powerset.mp hUpow
        have hVsub : V_set ⊆ CP20.Divisor.primes Y₀ := hVsub_L.trans (Finset.filter_subset _ _)
        have hUsub : U_set ⊆ CP20.Divisor.primes Y₀ := hUsub_S.trans (Finset.filter_subset _ _)
        have hdisj : Disjoint V_set U_set :=
          Disjoint.mono hVsub_L hUsub_S (smallPrimes_disjoint_largePrimes Z Y₀).symm
        have hunion : CP20.Divisor.block V_set * CP20.Divisor.block U_set = CP20.Divisor.block (V_set ∪ U_set) := by
          unfold CP20.Divisor.block; exact (Finset.prod_union hdisj).symm
        have hbp := CP20.Divisor.block_props hYm (Finset.union_subset hVsub hUsub)
        set d := CP20.Divisor.weight V_set + CP20.Divisor.weight U_set - m
        have hwtU : CP20.Divisor.weight (V_set ∪ U_set) = CP20.Divisor.weight V_set + CP20.Divisor.weight U_set :=
          Finset.sum_union hdisj
        have hLdeg : (CP20.Divisor.block (V_set ∪ U_set)).natDegree = m + d := by
          rw [hbp.2.2.2.1, hwtU]; omega
        have hLsq : Squarefree (CP20.Divisor.block (V_set ∪ U_set)) := hYsq.squarefree_of_dvd hbp.2.1
        have hLcopS : IsCoprime (CP20.Divisor.block (V_set ∪ U_set)) S := by
          obtain ⟨Q, hQ⟩ := hbp.2.1; rw [hQ] at hcopM; exact hcopM.of_mul_left_left
        have hpr_L : CP20.Divisor.primes (CP20.Divisor.block (V_set ∪ U_set)) = V_set ∪ U_set := by
          unfold CP20.Divisor.primes; rw [hbp.2.2.1]; ext P; simp
        have hsm_L : smallPrimes Z (CP20.Divisor.block (V_set ∪ U_set)) = U_set := by
          ext P; simp only [smallPrimes, Finset.mem_filter, hpr_L, Finset.mem_union]
          constructor
          · rintro ⟨hPV | hPU, hdeg⟩
            · have := (Finset.mem_filter.mp (hVsub_L hPV)).2; omega
            · exact hPU
          · intro hPU; exact ⟨Or.inr hPU, (Finset.mem_filter.mp (hUsub_S hPU)).2⟩
        have hsm_deg : (smallPart Z (CP20.Divisor.block (V_set ∪ U_set))).natDegree = CP20.Divisor.weight U_set := by
          unfold smallPart; rw [hsm_L]
          exact (CP20.Divisor.block_props hYm hUsub).2.2.2.1
        rw [hunion]
        refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
        · dsimp only; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · dsimp only [lhsFam]
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨mem_sqfMonics.mpr ⟨hbp.1, hLdeg, hLsq⟩, hLcopS⟩, by rw [hsm_deg]; omega⟩,
            hassoc.dvd_iff_dvd_right.mp hbp.2.1⟩
      · rintro ⟨V₁, U₁⟩ hq₁ ⟨V₂, U₂⟩ hq₂ hEq
        rcases Finset.mem_sigma.mp hq₁ with ⟨hV₁, hU₁⟩
        rcases Finset.mem_sigma.mp hq₂ with ⟨hV₂, hU₂⟩
        have hV₁sub_L : V₁ ⊆ largePrimes Z Y₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hV₁).1
        have hU₁sub_S : U₁ ⊆ smallPrimes Z Y₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁).1
        have hV₂sub_L : V₂ ⊆ largePrimes Z Y₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hV₂).1
        have hU₂sub_S : U₂ ⊆ smallPrimes Z Y₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hU₂).1
        have hdisj₁ : Disjoint V₁ U₁ := Disjoint.mono hV₁sub_L hU₁sub_S (smallPrimes_disjoint_largePrimes Z Y₀).symm
        have hdisj₂ : Disjoint V₂ U₂ := Disjoint.mono hV₂sub_L hU₂sub_S (smallPrimes_disjoint_largePrimes Z Y₀).symm
        have hbEq : CP20.Divisor.block (V₁ ∪ U₁) = CP20.Divisor.block (V₂ ∪ U₂) := by
          have h2 : CP20.Divisor.block V₁ * CP20.Divisor.block U₁ = CP20.Divisor.block V₂ * CP20.Divisor.block U₂ := by
            have := congrArg Sigma.snd hEq; simpa using this
          unfold CP20.Divisor.block at h2 ⊢
          rw [Finset.prod_union hdisj₁, Finset.prod_union hdisj₂]; exact h2
        have hbp₁ := CP20.Divisor.block_props hYm (Finset.union_subset (hV₁sub_L.trans (Finset.filter_subset _ _))
          (hU₁sub_S.trans (Finset.filter_subset _ _)))
        have hbp₂ := CP20.Divisor.block_props hYm (Finset.union_subset (hV₂sub_L.trans (Finset.filter_subset _ _))
          (hU₂sub_S.trans (Finset.filter_subset _ _)))
        have hUeq_union : V₁ ∪ U₁ = V₂ ∪ U₂ := Finset.val_injective (by rw [← hbp₁.2.2.1, ← hbp₂.2.2.1, hbEq])
        have hVeq : V₁ = V₂ := by
          ext P; constructor
          · intro hP
            have hmem : P ∈ V₂ ∪ U₂ := hUeq_union ▸ Finset.mem_union_left U₁ hP
            rcases Finset.mem_union.mp hmem with h | h
            · exact h
            · exfalso
              have := (Finset.mem_filter.mp (hV₁sub_L hP)).2
              have := (Finset.mem_filter.mp (hU₂sub_S h)).2; omega
          · intro hP
            have hmem : P ∈ V₁ ∪ U₁ := hUeq_union.symm ▸ Finset.mem_union_left U₂ hP
            rcases Finset.mem_union.mp hmem with h | h
            · exact h
            · exfalso
              have := (Finset.mem_filter.mp (hV₂sub_L hP)).2
              have := (Finset.mem_filter.mp (hU₁sub_S h)).2; omega
        have hUeq : U₁ = U₂ := by
          have h1 := Finset.union_sdiff_cancel_left hdisj₁
          have h2 := Finset.union_sdiff_cancel_left hdisj₂
          rw [← h1, ← h2, hUeq_union, hVeq]
        subst hVeq; subst hUeq; rfl
      · rintro ⟨d, L⟩ hp
        rcases Finset.mem_sigma.mp hp with ⟨hd, hL⟩
        dsimp only at hd hL
        obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
        dsimp only [lhsFam] at hL
        obtain ⟨hLrem, hLdvd⟩ := Finset.mem_filter.mp hL
        obtain ⟨hLcop_sqf, hLsm_lt⟩ := Finset.mem_filter.mp hLrem
        obtain ⟨hLsqf, _⟩ := Finset.mem_filter.mp hLcop_sqf
        obtain ⟨hLm, hLd, hLsq⟩ := mem_sqfMonics.mp hLsqf
        have hLdvdY : L ∣ Y₀ := hassoc.dvd_iff_dvd_right.mpr hLdvd
        have hpr_sub : CP20.Divisor.primes L ⊆ CP20.Divisor.primes Y₀ := by
          intro P hP
          obtain ⟨hPi, hPm, hPL⟩ := (CP20.Divisor.mem_primes hLm.ne_zero).mp hP
          exact (CP20.Divisor.mem_primes hYm.ne_zero).mpr ⟨hPi, hPm, hPL.trans hLdvdY⟩
        set V_set := largePrimes Z L
        set U_set := smallPrimes Z L
        have hVsub : V_set ⊆ largePrimes Z Y₀ := fun P hP =>
          let ⟨h1, h2⟩ := Finset.mem_filter.mp hP; Finset.mem_filter.mpr ⟨hpr_sub h1, h2⟩
        have hUsub : U_set ⊆ smallPrimes Z Y₀ := fun P hP =>
          let ⟨h1, h2⟩ := Finset.mem_filter.mp hP; Finset.mem_filter.mpr ⟨hpr_sub h1, h2⟩
        obtain ⟨_, _, _, _, hsm_w, hlg_w, hdeg_sum⟩ := smallPart_largePart_props (Z := Z) hLm hLsq
        have hmul : CP20.Divisor.block V_set * CP20.Divisor.block U_set = L := by
          rw [mul_comm]; exact smallPart_mul_largePart hLm hLsq
        refine ⟨⟨V_set, U_set⟩, ?_, ?_⟩
        · refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
          · dsimp only [V_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hVsub, by omega⟩
          · dsimp only [rhsFam, V_set, U_set]
            exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUsub, by omega, by omega⟩
        · apply Sigma.ext
          · dsimp only [V_set, U_set]; omega
          · dsimp only; exact heq_of_eq hmul
      · rintro ⟨V_set, U_set⟩ hq
        rcases Finset.mem_sigma.mp hq with ⟨hV, hU⟩
        obtain ⟨hVpow, _⟩ := Finset.mem_filter.mp hV
        dsimp only [rhsFam] at hU
        obtain ⟨hUpow, hgt, _⟩ := Finset.mem_filter.mp hU
        have hVsub_L : V_set ⊆ largePrimes Z Y₀ := Finset.mem_powerset.mp hVpow
        have hUsub_S : U_set ⊆ smallPrimes Z Y₀ := Finset.mem_powerset.mp hUpow
        have hdisj : Disjoint V_set U_set :=
          Disjoint.mono hVsub_L hUsub_S (smallPrimes_disjoint_largePrimes Z Y₀).symm
        have hVsub : V_set ⊆ CP20.Divisor.primes Y₀ := hVsub_L.trans (Finset.filter_subset _ _)
        have hUsub : U_set ⊆ CP20.Divisor.primes Y₀ := hUsub_S.trans (Finset.filter_subset _ _)
        have hunion : CP20.Divisor.block V_set * CP20.Divisor.block U_set = CP20.Divisor.block (V_set ∪ U_set) := by
          unfold CP20.Divisor.block; exact (Finset.prod_union hdisj).symm
        have hbp := CP20.Divisor.block_props hYm (Finset.union_subset hVsub hUsub)
        have hsqVU : Squarefree (CP20.Divisor.block V_set * CP20.Divisor.block U_set) :=
          hunion.symm ▸ hYsq.squarefree_of_dvd hbp.2.1
        have hbpU := CP20.Divisor.block_props hYm hUsub
        have hmobU : (CP20.mobius (CP20.Divisor.block U_set) : ℝ) = (-1 : ℝ) ^ U_set.card := by
          exact_mod_cast hbpU.2.2.2.2
        rw [CP20.mobius_mul hsqVU, Int.cast_mul, hmobU]
        have hsub_cast : ((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set - m : ℕ) : ℝ) =
            ((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (m : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        dsimp only
        rw [hsub_cast]; ring
    rw [hpos_eq]
    -- Subtract from `genExtendedPhysSum`: only `weight V_set + weight U_set ≤ m` remains!
    unfold genExtendedPhysSum genNonposAbsSum
    have hdiff :
        (∑ V_set ∈ (largePrimes Z Y₀).powerset.filter (fun S' => m - Kstar < CP20.Divisor.weight S'),
          ∑ U_set ∈ (smallPrimes Z Y₀).powerset.filter (fun T' => m < CP20.Divisor.weight V_set + CP20.Divisor.weight T'),
            (CP20.mobius (CP20.Divisor.block V_set) : ℝ) * ((-1 : ℝ) ^ U_set.card) *
              g (W : ℝ) (c_shift - (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (m : ℝ)))) -
        (∑ V_set ∈ (largePrimes Z Y₀).powerset.filter (fun S' => m - Kstar < CP20.Divisor.weight S'),
          ∑ U_set ∈ (smallPrimes Z Y₀).powerset,
            (CP20.mobius (CP20.Divisor.block V_set) : ℝ) * ((-1 : ℝ) ^ U_set.card) *
              g (W : ℝ) (c_shift - (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (m : ℝ)))) =
        -(∑ V_set ∈ (largePrimes Z Y₀).powerset.filter (fun S' => m - Kstar < CP20.Divisor.weight S'),
          ∑ U_set ∈ (smallPrimes Z Y₀).powerset.filter (fun T' => CP20.Divisor.weight V_set + CP20.Divisor.weight T' ≤ m),
            (CP20.mobius (CP20.Divisor.block V_set) : ℝ) * ((-1 : ℝ) ^ U_set.card) *
              g (W : ℝ) (c_shift - (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (m : ℝ)))) := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun V_set _ => ?_
      have hsplit := Finset.sum_filter_add_sum_filter_not (smallPrimes Z Y₀).powerset
        (fun T' => m < CP20.Divisor.weight V_set + CP20.Divisor.weight T')
        (fun U_set => (CP20.mobius (CP20.Divisor.block V_set) : ℝ) * ((-1 : ℝ) ^ U_set.card) *
          g (W : ℝ) (c_shift - (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (m : ℝ))))
      have hnot_eq : (smallPrimes Z Y₀).powerset.filter (fun T' => ¬ m < CP20.Divisor.weight V_set + CP20.Divisor.weight T') =
          (smallPrimes Z Y₀).powerset.filter (fun T' => CP20.Divisor.weight V_set + CP20.Divisor.weight T' ≤ m) := by
        ext T'; simp only [Finset.mem_filter, not_lt]
      rw [hnot_eq] at hsplit
      linarith
    rw [hdiff, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun V_set _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun U_set _ => ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    have hmu_le : |(CP20.mobius (CP20.Divisor.block V_set) : ℝ)| ≤ 1 := by
      unfold CP20.mobius; split_ifs <;> simp
    exact mul_le_of_le_one_left (abs_nonneg _) hmu_le
  -- Average the pointwise bound over `polyClass K S f₀ m`!
  have hsub_avg :
      finAvg (polyClass K S f₀ m) posPhysSum -
        finAvg (polyClass K S f₀ m) (genExtendedPhysSum A₀ B₀ γ Z Kstar W m c_shift) =
      finAvg (polyClass K S f₀ m) (fun F => posPhysSum F - genExtendedPhysSum A₀ B₀ γ Z Kstar W m c_shift F) := by
    unfold finAvg; rw [← sub_div, ← Finset.sum_sub_distrib]
  rw [hsub_avg]
  refine (abs_finAvg_le_finAvg_abs _ _).trans ?_
  unfold finAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (Nat.cast_nonneg _)

end GeneralStepE

/-! ### Section 6 (Step F): Second-Difference Charging, Single-Class Asymptotic, Class Summation, and Bateman–Horn Theorem (`CP20-Q4 §§9–10`) -/

section GeneralStepF

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
private lemma gSum_powerset_extract_one {α : Type*} [DecidableEq α] {S : Finset α} {a : α}
    (ha : a ∈ S) (f : Finset α → ℝ) :
    ∑ T ∈ S.powerset, f T = ∑ R ∈ (S.erase a).powerset, (f R + f (insert a R)) := by
  have hins : insert a (S.erase a) = S := Finset.insert_erase ha
  have hnot : a ∉ S.erase a := Finset.notMem_erase a S
  rw [← hins, Finset.powerset_insert]
  have hdisj : Disjoint (S.erase a).powerset ((S.erase a).powerset.image (insert a)) := by
    rw [Finset.disjoint_left]
    intro T hT₁ hT₂
    obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hT₂
    exact hnot (Finset.mem_powerset.mp hT₁ (Finset.mem_insert_self a R))
  have hinj : Set.InjOn (insert a) ((S.erase a).powerset : Set (Finset α)) := by
    intro R₁ hR₁ R₂ hR₂ hEq
    have h1 : a ∉ R₁ := fun h => hnot (Finset.mem_powerset.mp hR₁ h)
    have h2 : a ∉ R₂ := fun h => hnot (Finset.mem_powerset.mp hR₂ h)
    have he1 : (insert a R₁).erase a = R₁ := Finset.erase_insert h1
    have he2 : (insert a R₂).erase a = R₂ := Finset.erase_insert h2
    rw [← he1, ← he2, hEq]
  rw [Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib, Finset.erase_insert hnot]

omit [Fintype K] [CharP K 2] in
private lemma gSum_powerset_extract_two {α : Type*} [DecidableEq α] {S : Finset α} {a b : α}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (f : Finset α → ℝ) :
    ∑ T ∈ S.powerset, f T =
      ∑ R ∈ ((S.erase a).erase b).powerset,
        (f R + f (insert a R) + f (insert b R) + f (insert a (insert b R))) := by
  rw [gSum_powerset_extract_one ha f]
  have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  rw [gSum_powerset_extract_one hb' (fun R => f R + f (insert a R))]
  refine Finset.sum_congr rfl fun R _ => by ring

/-- **Step F1 (`genExtendedPhysSum_pointwise_charge`, `CP20-Q4 §§9–10`)**:
Pointwise bound on `|genExtendedPhysSum A₀ B₀ γ Z Kstar W m c_shift F|` via four-term second
differences and injective charging to active positive-degree divisors without upper-band primes. -/
theorem genExtendedPhysSum_pointwise_charge {A₀ B₀ S f₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0) (hSmon : S.Monic)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    {γ : K} (hγ : γ ≠ 0) {n m W Z R0 Kstar c_ceil : ℕ} {c_shift : ℝ}
    (hdegB : B₀.natDegree < 2 * n + A₀.natDegree) (hSm : S.natDegree + m ≤ n)
    (hf₀ : f₀ ∈ polyBox K γ n) (hadm : IsCoprime (A₀ * f₀ ^ 2 + B₀) S)
    (hW1 : 1 ≤ W) (hR0Z : R0 ≤ Z) (hKCW : Kstar + c_ceil < W)
    (_hc0 : 0 ≤ c_shift) (hc_le : c_shift ≤ (c_ceil : ℝ))
    {F : K[X]} (hF : F ∈ polyClass K S f₀ m) :
    let D_max := 2 * W + c_ceil
    |genExtendedPhysSum A₀ B₀ γ Z Kstar W m c_shift F| ≤
      genNonposAbsSum A₀ B₀ γ Z Kstar W m c_shift F +
      (10 * ((min (secondSmallDeg K Z W (monicGenY A₀ B₀ γ F)) W : ℕ) : ℝ) ^ 2 / (W : ℝ)) *
        ∑ d ∈ Finset.Icc 1 D_max,
          (((CP20.Divisor.monics K (m + d)).filter
            (fun L => L ∣ monicGenY A₀ B₀ γ F ∧ ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L)).card : ℝ) := by
  intro D_max
  obtain ⟨T_cls, hT_cls, rfl⟩ := Finset.mem_image.mp hF
  have hFbox := polyClass_subset_polyBox hSmon hf₀ hSm (Finset.mem_image.mpr ⟨T_cls, hT_cls, rfl⟩)
  have hcopY := isCoprime_quad_of_mem_polyClass (T := T_cls) hadm
  obtain ⟨hYm, hYsq, _, _, _⟩ := monicGenY_props hA₀ hW₀ hS_bad hγ hdegB hFbox hcopY
  set Y₀ := monicGenY A₀ B₀ γ (f₀ + S * T_cls)
  set S_Y := smallPrimes Z Y₀
  set L_Y := largePrimes Z Y₀
  set V_dom := L_Y.powerset.filter (fun S' => m - Kstar < CP20.Divisor.weight S')
  set b := secondSmallDeg K Z W Y₀
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  let tFam : ℕ → Finset K[X] := fun d =>
    (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ Y₀ ∧ ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L)
  let target : Finset (Σ _ : ℕ, K[X]) := (Finset.Icc 1 D_max).sigma tFam
  have htarget_card : (target.card : ℝ) = ∑ d ∈ Finset.Icc 1 D_max, ((tFam d).card : ℝ) := by
    dsimp only [target]; rw [Finset.card_sigma, Nat.cast_sum]
  rw [← htarget_card]
  have hbuild_target : ∀ {S' T' : Finset K[X]}, S' ∈ V_dom → T' ⊆ S_Y →
      m < CP20.Divisor.weight S' + CP20.Divisor.weight T' →
      CP20.Divisor.weight S' + CP20.Divisor.weight T' ≤ m + D_max →
      (⟨CP20.Divisor.weight S' + CP20.Divisor.weight T' - m,
          CP20.Divisor.block S' * CP20.Divisor.block T'⟩ : Σ _ : ℕ, K[X]) ∈ target ∧
      largePrimes Z (CP20.Divisor.block S' * CP20.Divisor.block T') = S' ∧
      smallPrimes Z (CP20.Divisor.block S' * CP20.Divisor.block T') = T' := by
    intro S' T' hS' hT' hgt hle
    obtain ⟨hSpow, hSgt⟩ := Finset.mem_filter.mp hS'
    have hSsub_L : S' ⊆ L_Y := Finset.mem_powerset.mp hSpow
    have hSsub : S' ⊆ CP20.Divisor.primes Y₀ := hSsub_L.trans (Finset.filter_subset _ _)
    have hTsub : T' ⊆ CP20.Divisor.primes Y₀ := hT'.trans (Finset.filter_subset _ _)
    have hdisj : Disjoint S' T' := Disjoint.mono hSsub_L hT' (smallPrimes_disjoint_largePrimes Z Y₀).symm
    have hunion_blk : CP20.Divisor.block S' * CP20.Divisor.block T' = CP20.Divisor.block (S' ∪ T') := by
      unfold CP20.Divisor.block; exact (Finset.prod_union hdisj).symm
    have hbp := CP20.Divisor.block_props hYm (Finset.union_subset hSsub hTsub)
    set d := CP20.Divisor.weight S' + CP20.Divisor.weight T' - m
    have hdegL : (CP20.Divisor.block (S' ∪ T')).natDegree = m + d := by
      have hwtU : CP20.Divisor.weight (S' ∪ T') = CP20.Divisor.weight S' + CP20.Divisor.weight T' :=
        Finset.sum_union hdisj
      rw [hbp.2.2.2.1, hwtU]; omega
    have hpr_L : CP20.Divisor.primes (CP20.Divisor.block (S' ∪ T')) = S' ∪ T' := by
      unfold CP20.Divisor.primes; rw [hbp.2.2.1]; ext Q; simp
    have hlg_L : largePrimes Z (CP20.Divisor.block (S' ∪ T')) = S' := by
      ext Q; simp only [largePrimes, Finset.mem_filter, hpr_L, Finset.mem_union]
      constructor
      · rintro ⟨hQS | hQT, hdeg⟩
        · exact hQS
        · have := (Finset.mem_filter.mp (hT' hQT)).2; omega
      · intro hQS; exact ⟨Or.inl hQS, (Finset.mem_filter.mp (hSsub_L hQS)).2⟩
    have hsm_L : smallPrimes Z (CP20.Divisor.block (S' ∪ T')) = T' := by
      ext Q; simp only [smallPrimes, Finset.mem_filter, hpr_L, Finset.mem_union]
      constructor
      · rintro ⟨hQS | hQT, hdeg⟩
        · have := (Finset.mem_filter.mp (hSsub_L hQS)).2; omega
        · exact hQT
      · intro hQT; exact ⟨Or.inr hQT, (Finset.mem_filter.mp (hT' hQT)).2⟩
    have hno_up : ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ CP20.Divisor.block (S' ∪ T') := by
      intro P hPup hPdvd
      obtain ⟨hPirr, hPgt3W⟩ := Finset.mem_filter.mp hPup
      obtain ⟨hPm, hPi, _, hPleR0⟩ := mem_irreduciblesUpTo.mp hPirr
      have hPpr : P ∈ CP20.Divisor.primes (CP20.Divisor.block (S' ∪ T')) :=
        (CP20.Divisor.mem_primes hbp.1.ne_zero).mpr ⟨hPi, hPm, hPdvd⟩
      have hPsm : P ∈ smallPrimes Z (CP20.Divisor.block (S' ∪ T')) :=
        Finset.mem_filter.mpr ⟨hPpr, le_trans hPleR0 hR0Z⟩
      rw [hsm_L] at hPsm
      have hP_le_T : P.natDegree ≤ CP20.Divisor.weight T' :=
        Finset.single_le_sum (f := Polynomial.natDegree) (fun _ _ => Nat.zero_le _) hPsm
      omega
    rw [hunion_blk]
    refine ⟨?_, hlg_L, hsm_L⟩
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · dsimp only; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · dsimp only [tFam]; exact Finset.mem_filter.mpr ⟨CP20.Divisor.mem_monics.mpr ⟨hbp.1, hdegL⟩, hbp.2.1, hno_up⟩
  by_cases h2 : 2 ≤ S_Y.card
  · -- Case 2: At least two small primes `P₁ ≠ P₂` with `deg P₁ ≤ deg P₂ = b`.
    have h1 : S_Y.Nonempty := Finset.card_pos.mp (by omega)
    set P₁ := (Finset.exists_min_image S_Y Polynomial.natDegree h1).choose
    have hP₁_spec := (Finset.exists_min_image S_Y Polynomial.natDegree h1).choose_spec
    have h1' : (S_Y.erase P₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hP₁_spec.1]; omega
    set P₂ := (Finset.exists_min_image (S_Y.erase P₁) Polynomial.natDegree h1').choose
    have hP₂_spec := (Finset.exists_min_image (S_Y.erase P₁) Polynomial.natDegree h1').choose_spec
    have hP₁_mem : P₁ ∈ S_Y := hP₁_spec.1
    have hP₂_mem : P₂ ∈ S_Y := Finset.mem_of_mem_erase hP₂_spec.1
    have hP12_ne : P₁ ≠ P₂ := (Finset.mem_erase.mp hP₂_spec.1).1.symm
    have hdeg_le : P₁.natDegree ≤ P₂.natDegree := hP₁_spec.2 P₂ hP₂_mem
    have hb_eq : b = P₂.natDegree := by dsimp only [b, secondSmallDeg]; rw [dite_eq_left h2]
    set S_rest := (S_Y.erase P₁).erase P₂
    let grpVal : Finset K[X] → Finset K[X] → ℝ := fun S' R =>
      let fT : Finset K[X] → ℝ := fun T' =>
        (CP20.mobius (CP20.Divisor.block S') : ℝ) * ((-1 : ℝ) ^ T'.card) *
          g (W : ℝ) (c_shift - (((CP20.Divisor.weight S' + CP20.Divisor.weight T' : ℕ) : ℝ) - (m : ℝ)))
      fT R + fT (insert P₁ R) + fT (insert P₂ R) + fT (insert P₁ (insert P₂ R))
    have hphi_split : genExtendedPhysSum A₀ B₀ γ Z Kstar W m c_shift (f₀ + S * T_cls) =
        ∑ S' ∈ V_dom, ∑ R ∈ S_rest.powerset, grpVal S' R := by
      unfold genExtendedPhysSum
      refine Finset.sum_congr rfl fun S' _ => gSum_powerset_extract_two hP₁_mem hP₂_mem hP12_ne _
    have hgrp_bound : ∀ S' ∈ V_dom, ∀ R ∈ S_rest.powerset,
        |grpVal S' R| ≤ 10 * ((min b W : ℕ) : ℝ) ^ 2 / (W : ℝ) := by
      intro S' _ R hR
      have hRsub : R ⊆ S_rest := Finset.mem_powerset.mp hR
      have hP₁_notR : P₁ ∉ R := fun h => (Finset.notMem_erase P₁ S_Y) (Finset.mem_of_mem_erase (hRsub h))
      have hP₂_notR : P₂ ∉ R := fun h => (Finset.notMem_erase P₂ (S_Y.erase P₁)) (hRsub h)
      have hP₁_not_ins : P₁ ∉ insert P₂ R := by simp [hP12_ne, hP₁_notR]
      have hcard1 : (insert P₁ R).card = R.card + 1 := Finset.card_insert_of_notMem hP₁_notR
      have hcard2 : (insert P₂ R).card = R.card + 1 := Finset.card_insert_of_notMem hP₂_notR
      have hcard12 : (insert P₁ (insert P₂ R)).card = R.card + 2 := by
        rw [Finset.card_insert_of_notMem hP₁_not_ins, hcard2]
      have hwt1 : CP20.Divisor.weight (insert P₁ R) = CP20.Divisor.weight R + P₁.natDegree := by
        unfold CP20.Divisor.weight; rw [Finset.sum_insert hP₁_notR, add_comm]
      have hwt2 : CP20.Divisor.weight (insert P₂ R) = CP20.Divisor.weight R + P₂.natDegree := by
        unfold CP20.Divisor.weight; rw [Finset.sum_insert hP₂_notR, add_comm]
      have hwt12 : CP20.Divisor.weight (insert P₁ (insert P₂ R)) =
          CP20.Divisor.weight R + P₁.natDegree + P₂.natDegree := by
        unfold CP20.Divisor.weight; rw [Finset.sum_insert hP₁_not_ins, Finset.sum_insert hP₂_notR]; omega
      set x : ℝ := ((CP20.Divisor.weight S' + CP20.Divisor.weight R : ℕ) : ℝ) - (m : ℝ) - c_shift
      have hneg_g : ∀ t : ℝ, g (W : ℝ) (c_shift - (t - (m : ℝ))) = -g (W : ℝ) (t - (m : ℝ) - c_shift) := fun t => by
        rw [show c_shift - (t - (m : ℝ)) = -(t - (m : ℝ) - c_shift) by ring, g_neg]
      have hgrp_eq : grpVal S' R =
          -(CP20.mobius (CP20.Divisor.block S') : ℝ) * ((-1 : ℝ) ^ R.card) *
            (g (W : ℝ) x - g (W : ℝ) (x + (P₁.natDegree : ℝ)) -
              g (W : ℝ) (x + (P₂.natDegree : ℝ)) +
              g (W : ℝ) (x + (P₁.natDegree : ℝ) + (P₂.natDegree : ℝ))) := by
        dsimp only [grpVal]
        rw [hcard1, hcard2, hcard12, hwt1, hwt2, hwt12, hneg_g, hneg_g, hneg_g, hneg_g]
        have hx0 : ((CP20.Divisor.weight S' + CP20.Divisor.weight R : ℕ) : ℝ) - (m : ℝ) - c_shift = x := rfl
        have hx1 : ((CP20.Divisor.weight S' + (CP20.Divisor.weight R + P₁.natDegree) : ℕ) : ℝ) - (m : ℝ) - c_shift =
            x + (P₁.natDegree : ℝ) := by dsimp only [x]; push_cast; ring
        have hx2 : ((CP20.Divisor.weight S' + (CP20.Divisor.weight R + P₂.natDegree) : ℕ) : ℝ) - (m : ℝ) - c_shift =
            x + (P₂.natDegree : ℝ) := by dsimp only [x]; push_cast; ring
        have hx12 : ((CP20.Divisor.weight S' + (CP20.Divisor.weight R + P₁.natDegree + P₂.natDegree) : ℕ) : ℝ) - (m : ℝ) - c_shift =
            x + (P₁.natDegree : ℝ) + (P₂.natDegree : ℝ) := by dsimp only [x]; push_cast; ring
        rw [hx0, hx1, hx2, hx12, pow_succ, pow_add]; norm_num; ring
      rw [hgrp_eq, abs_mul, abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      have hmu_le : |(CP20.mobius (CP20.Divisor.block S') : ℝ)| ≤ 1 := by
        unfold CP20.mobius; split_ifs <;> simp
      refine (mul_le_of_le_one_left (abs_nonneg _) hmu_le).trans ?_
      have hsd := g_second_diff_sq_bound hW_pos x (P₁.natDegree : ℝ) (P₂.natDegree : ℝ)
        (Nat.cast_nonneg _) (by exact_mod_cast hdeg_le)
      rw [hb_eq, Nat.cast_min]
      exact hsd
    let grpList : Finset K[X] → List (Finset K[X]) := fun R =>
      [R, insert P₁ R, insert P₂ R, insert P₁ (insert P₂ R)]
    let isActive : Finset K[X] × Finset K[X] → Prop := fun sr =>
      ∃ T' ∈ grpList sr.2,
        m < CP20.Divisor.weight sr.1 + CP20.Divisor.weight T' ∧
        CP20.Divisor.weight sr.1 + CP20.Divisor.weight T' ≤ m + D_max
    have hsplit_act :
        |genExtendedPhysSum A₀ B₀ γ Z Kstar W m c_shift (f₀ + S * T_cls)| ≤
          (∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter (fun sr => ¬ isActive sr), |grpVal sr.1 sr.2|) +
          (∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter isActive, |grpVal sr.1 sr.2|) := by
      rw [hphi_split, ← Finset.sum_product']
      calc
        |∑ sr ∈ V_dom ×ˢ S_rest.powerset, grpVal sr.1 sr.2|
            ≤ ∑ sr ∈ V_dom ×ˢ S_rest.powerset, |grpVal sr.1 sr.2| := Finset.abs_sum_le_sum_abs _ _
        _ = (∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter isActive, |grpVal sr.1 sr.2|) +
            (∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter (fun sr => ¬ isActive sr), |grpVal sr.1 sr.2|) :=
              (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        _ = _ := add_comm _ _
    have hinact_le :
        ∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter (fun sr => ¬ isActive sr), |grpVal sr.1 sr.2| ≤
          genNonposAbsSum A₀ B₀ γ Z Kstar W m c_shift (f₀ + S * T_cls) := by
      let nonposT : Finset K[X] → Finset K[X] → ℝ := fun S' T' =>
        if CP20.Divisor.weight S' + CP20.Divisor.weight T' ≤ m then
          |g (W : ℝ) (c_shift - (((CP20.Divisor.weight S' + CP20.Divisor.weight T' : ℕ) : ℝ) - (m : ℝ)))|
        else 0
      have hterm_inact : ∀ sr ∈ (V_dom ×ˢ S_rest.powerset).filter (fun sr => ¬ isActive sr),
          |grpVal sr.1 sr.2| ≤
            nonposT sr.1 sr.2 + nonposT sr.1 (insert P₁ sr.2) +
            nonposT sr.1 (insert P₂ sr.2) + nonposT sr.1 (insert P₁ (insert P₂ sr.2)) := by
        intro sr hsr
        have hnot := (Finset.mem_filter.mp hsr).2
        have hsingle : ∀ T' ∈ grpList sr.2,
            |(CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * ((-1 : ℝ) ^ T'.card) *
              g (W : ℝ) (c_shift - (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight T' : ℕ) : ℝ) - (m : ℝ)))| ≤
            nonposT sr.1 T' := by
          intro T' hT'
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
          have hmu_le : |(CP20.mobius (CP20.Divisor.block sr.1) : ℝ)| ≤ 1 := by
            unfold CP20.mobius; split_ifs <;> simp
          refine (mul_le_of_le_one_left (abs_nonneg _) hmu_le).trans ?_
          dsimp only [nonposT]
          by_cases hle : CP20.Divisor.weight sr.1 + CP20.Divisor.weight T' ≤ m
          · simp [hle]
          · simp only [hle, ↓reduceIte]
            have hgtD : m + D_max < CP20.Divisor.weight sr.1 + CP20.Divisor.weight T' := by
              by_contra hleD; exact hnot ⟨T', hT', by omega, by omega⟩
            have hgz : g (W : ℝ) (c_shift - (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight T' : ℕ) : ℝ) - (m : ℝ))) = 0 := by
              apply g_eq_zero hW_pos
              have h1 : (m : ℝ) + (D_max : ℝ) ≤ ((CP20.Divisor.weight sr.1 + CP20.Divisor.weight T' : ℕ) : ℝ) := by
                exact_mod_cast (show m + D_max ≤ CP20.Divisor.weight sr.1 + CP20.Divisor.weight T' by omega)
              have hD_r : (D_max : ℝ) = 2 * (W : ℝ) + (c_ceil : ℝ) := by dsimp only [D_max]; push_cast; ring
              rw [abs_of_nonpos (by linarith)]
              linarith
            rw [hgz, abs_zero]
        dsimp only [grpVal]
        have h1 := hsingle sr.2 (by simp [grpList])
        have h2 := hsingle (insert P₁ sr.2) (by simp [grpList])
        have h3 := hsingle (insert P₂ sr.2) (by simp [grpList])
        have h4 := hsingle (insert P₁ (insert P₂ sr.2)) (by simp [grpList])
        have ht1 := abs_add_le
          ((CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ sr.2.card *
              g (W : ℝ) (c_shift - (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight sr.2 : ℕ) : ℝ) - (m : ℝ))) +
            (CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ (insert P₁ sr.2).card *
              g (W : ℝ) (c_shift - (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight (insert P₁ sr.2) : ℕ) : ℝ) - (m : ℝ))) +
            (CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ (insert P₂ sr.2).card *
              g (W : ℝ) (c_shift - (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight (insert P₂ sr.2) : ℕ) : ℝ) - (m : ℝ))))
          ((CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ (insert P₁ (insert P₂ sr.2)).card *
            g (W : ℝ) (c_shift - (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight (insert P₁ (insert P₂ sr.2)) : ℕ) : ℝ) - (m : ℝ))))
        have ht2 := abs_add_le
          ((CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ sr.2.card *
              g (W : ℝ) (c_shift - (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight sr.2 : ℕ) : ℝ) - (m : ℝ))) +
            (CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ (insert P₁ sr.2).card *
              g (W : ℝ) (c_shift - (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight (insert P₁ sr.2) : ℕ) : ℝ) - (m : ℝ))))
          ((CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ (insert P₂ sr.2).card *
            g (W : ℝ) (c_shift - (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight (insert P₂ sr.2) : ℕ) : ℝ) - (m : ℝ))))
        have ht3 := abs_add_le
          ((CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ sr.2.card *
              g (W : ℝ) (c_shift - (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight sr.2 : ℕ) : ℝ) - (m : ℝ))))
          ((CP20.mobius (CP20.Divisor.block sr.1) : ℝ) * (-1 : ℝ) ^ (insert P₁ sr.2).card *
            g (W : ℝ) (c_shift - (((CP20.Divisor.weight sr.1 + CP20.Divisor.weight (insert P₁ sr.2) : ℕ) : ℝ) - (m : ℝ))))
        linarith
      calc
        ∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter (fun sr => ¬ isActive sr), |grpVal sr.1 sr.2|
            ≤ ∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter (fun sr => ¬ isActive sr),
                (nonposT sr.1 sr.2 + nonposT sr.1 (insert P₁ sr.2) +
                 nonposT sr.1 (insert P₂ sr.2) + nonposT sr.1 (insert P₁ (insert P₂ sr.2))) :=
              Finset.sum_le_sum hterm_inact
        _ ≤ ∑ sr ∈ V_dom ×ˢ S_rest.powerset,
                (nonposT sr.1 sr.2 + nonposT sr.1 (insert P₁ sr.2) +
                 nonposT sr.1 (insert P₂ sr.2) + nonposT sr.1 (insert P₁ (insert P₂ sr.2))) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun sr _ _ => ?_
              have hnn : ∀ T', 0 ≤ nonposT sr.1 T' := fun T' => by dsimp only [nonposT]; split_ifs <;> positivity
              linarith [hnn sr.2, hnn (insert P₁ sr.2), hnn (insert P₂ sr.2), hnn (insert P₁ (insert P₂ sr.2))]
        _ = ∑ S' ∈ V_dom, ∑ T' ∈ S_Y.powerset, nonposT S' T' := by
              rw [Finset.sum_product]
              refine Finset.sum_congr rfl fun S' _ => (gSum_powerset_extract_two hP₁_mem hP₂_mem hP12_ne _).symm
        _ = genNonposAbsSum A₀ B₀ γ Z Kstar W m c_shift (f₀ + S * T_cls) := by
              unfold genNonposAbsSum
              refine Finset.sum_congr rfl fun S' _ => (Finset.sum_filter _ _).symm
    -- Active groups inject into `target`!
    have hact_card : ((V_dom ×ˢ S_rest.powerset).filter isActive).card ≤ target.card := by
      let actSet := (V_dom ×ˢ S_rest.powerset).filter isActive
      let pickT : Finset K[X] × Finset K[X] → Finset K[X] := fun sr =>
        if h : isActive sr then h.choose else sr.2
      let ψ : Finset K[X] × Finset K[X] → Σ _ : ℕ, K[X] := fun sr =>
        ⟨CP20.Divisor.weight sr.1 + CP20.Divisor.weight (pickT sr) - m,
          CP20.Divisor.block sr.1 * CP20.Divisor.block (pickT sr)⟩
      have hpick_props : ∀ sr ∈ actSet,
          pickT sr ⊆ S_Y ∧ ((pickT sr).erase P₁).erase P₂ = sr.2 ∧
          m < CP20.Divisor.weight sr.1 + CP20.Divisor.weight (pickT sr) ∧
          CP20.Divisor.weight sr.1 + CP20.Divisor.weight (pickT sr) ≤ m + D_max := by
        intro sr hsr
        obtain ⟨hprod, hact⟩ := Finset.mem_filter.mp hsr
        obtain ⟨_, hRpow⟩ := Finset.mem_product.mp hprod
        have hRsub : sr.2 ⊆ S_rest := Finset.mem_powerset.mp hRpow
        have hP₁_notR : P₁ ∉ sr.2 := fun h => (Finset.notMem_erase P₁ S_Y) (Finset.mem_of_mem_erase (hRsub h))
        have hP₂_notR : P₂ ∉ sr.2 := fun h => (Finset.notMem_erase P₂ (S_Y.erase P₁)) (hRsub h)
        have hRsub_Y : sr.2 ⊆ S_Y := hRsub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        set T₀ := hact.choose
        have hspec : T₀ ∈ grpList sr.2 ∧
            m < CP20.Divisor.weight sr.1 + CP20.Divisor.weight T₀ ∧
            CP20.Divisor.weight sr.1 + CP20.Divisor.weight T₀ ≤ m + D_max := hact.choose_spec
        have hpick_eq : pickT sr = T₀ := dite_eq_left hact
        rw [hpick_eq]
        refine ⟨?_, ?_, hspec.2.1, hspec.2.2⟩
        · have hmem := hspec.1
          simp only [grpList, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h <;> rw [h]
          · exact hRsub_Y
          · exact Finset.insert_subset hP₁_mem hRsub_Y
          · exact Finset.insert_subset hP₂_mem hRsub_Y
          · exact Finset.insert_subset hP₁_mem (Finset.insert_subset hP₂_mem hRsub_Y)
        · have hmem := hspec.1
          simp only [grpList, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with h | h | h | h <;> rw [h]
          · rw [Finset.erase_eq_of_notMem hP₁_notR, Finset.erase_eq_of_notMem hP₂_notR]
          · rw [Finset.erase_insert hP₁_notR, Finset.erase_eq_of_notMem hP₂_notR]
          · have hP₁_not2 : P₁ ∉ insert P₂ sr.2 := by simp [hP12_ne, hP₁_notR]
            rw [Finset.erase_eq_of_notMem hP₁_not2, Finset.erase_insert hP₂_notR]
          · have hP₁_not2 : P₁ ∉ insert P₂ sr.2 := by simp [hP12_ne, hP₁_notR]
            rw [Finset.erase_insert hP₁_not2, Finset.erase_insert hP₂_notR]
      refine Finset.card_le_card_of_injOn ψ ?_ ?_
      · intro sr hsr
        rw [Finset.mem_coe] at hsr ⊢
        have hS' := (Finset.mem_product.mp (Finset.mem_filter.mp hsr).1).1
        obtain ⟨hsub, _, hgt, hle⟩ := hpick_props sr hsr
        exact (hbuild_target hS' hsub hgt hle).1
      · intro sr₁ hsr₁ sr₂ hsr₂ hEq
        rw [Finset.mem_coe] at hsr₁ hsr₂
        have hS₁ := (Finset.mem_product.mp (Finset.mem_filter.mp hsr₁).1).1
        have hS₂ := (Finset.mem_product.mp (Finset.mem_filter.mp hsr₂).1).1
        obtain ⟨hsub₁, her₁, hgt₁, hle₁⟩ := hpick_props sr₁ hsr₁
        obtain ⟨hsub₂, her₂, hgt₂, hle₂⟩ := hpick_props sr₂ hsr₂
        have hb₁ := hbuild_target hS₁ hsub₁ hgt₁ hle₁
        have hb₂ := hbuild_target hS₂ hsub₂ hgt₂ hle₂
        have hL_eq : CP20.Divisor.block sr₁.1 * CP20.Divisor.block (pickT sr₁) =
            CP20.Divisor.block sr₂.1 * CP20.Divisor.block (pickT sr₂) := by
          have := congrArg Sigma.snd hEq; simpa [ψ] using this
        have hSeq : sr₁.1 = sr₂.1 := by rw [← hb₁.2.1, ← hb₂.2.1, hL_eq]
        have hTeq : pickT sr₁ = pickT sr₂ := by rw [← hb₁.2.2, ← hb₂.2.2, hL_eq]
        have hReq : sr₁.2 = sr₂.2 := by rw [← her₁, ← her₂, hTeq]
        exact Prod.ext hSeq hReq
    have hact_le :
        ∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter isActive, |grpVal sr.1 sr.2| ≤
          (10 * ((min b W : ℕ) : ℝ) ^ 2 / (W : ℝ)) * (target.card : ℝ) := by
      calc
        ∑ sr ∈ (V_dom ×ˢ S_rest.powerset).filter isActive, |grpVal sr.1 sr.2|
            ≤ ∑ _sr ∈ (V_dom ×ˢ S_rest.powerset).filter isActive,
                (10 * ((min b W : ℕ) : ℝ) ^ 2 / (W : ℝ)) :=
              Finset.sum_le_sum fun sr hsr =>
                let hp := Finset.mem_product.mp (Finset.mem_filter.mp hsr).1
                hgrp_bound sr.1 hp.1 sr.2 hp.2
        _ = (((V_dom ×ˢ S_rest.powerset).filter isActive).card : ℝ) *
              (10 * ((min b W : ℕ) : ℝ) ^ 2 / (W : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (target.card : ℝ) * (10 * ((min b W : ℕ) : ℝ) ^ 2 / (W : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hact_card) (by positivity)
        _ = (10 * ((min b W : ℕ) : ℝ) ^ 2 / (W : ℝ)) * (target.card : ℝ) := mul_comm _ _
    linarith
  · -- Case 1: `S_Y.card < 2`, so `b = W` and every active `(S', T')` has `|g W| ≤ 2 W ≤ 10 W = 10 W^2 / W`!
    have hb_eq : b = W := by dsimp only [b, secondSmallDeg]; rw [dite_eq_right h2]
    have h10W : 10 * ((min b W : ℕ) : ℝ) ^ 2 / (W : ℝ) = 10 * (W : ℝ) := by
      rw [hb_eq, min_self]; field_simp [hW_pos.ne']
    rw [h10W]
    let isAct1 : Finset K[X] × Finset K[X] → Prop := fun st =>
      m < CP20.Divisor.weight st.1 + CP20.Divisor.weight st.2 ∧
      CP20.Divisor.weight st.1 + CP20.Divisor.weight st.2 ≤ m + D_max
    have hphi_abs :
        |genExtendedPhysSum A₀ B₀ γ Z Kstar W m c_shift (f₀ + S * T_cls)| ≤
          (∑ st ∈ (V_dom ×ˢ S_Y.powerset).filter (fun st => ¬ isAct1 st),
            |g (W : ℝ) (c_shift - (((CP20.Divisor.weight st.1 + CP20.Divisor.weight st.2 : ℕ) : ℝ) - (m : ℝ)))|) +
          (∑ st ∈ (V_dom ×ˢ S_Y.powerset).filter isAct1,
            |g (W : ℝ) (c_shift - (((CP20.Divisor.weight st.1 + CP20.Divisor.weight st.2 : ℕ) : ℝ) - (m : ℝ)))|) := by
      unfold genExtendedPhysSum
      rw [← Finset.sum_product']
      calc
        |∑ st ∈ V_dom ×ˢ S_Y.powerset, _|
            ≤ ∑ st ∈ V_dom ×ˢ S_Y.powerset, |_| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ st ∈ V_dom ×ˢ S_Y.powerset,
              |g (W : ℝ) (c_shift - (((CP20.Divisor.weight st.1 + CP20.Divisor.weight st.2 : ℕ) : ℝ) - (m : ℝ)))| := by
              refine Finset.sum_le_sum fun st _ => ?_
              rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
              have hmu_le : |(CP20.mobius (CP20.Divisor.block st.1) : ℝ)| ≤ 1 := by
                unfold CP20.mobius; split_ifs <;> simp
              exact mul_le_of_le_one_left (abs_nonneg _) hmu_le
        _ = (∑ st ∈ (V_dom ×ˢ S_Y.powerset).filter isAct1, _) +
            (∑ st ∈ (V_dom ×ˢ S_Y.powerset).filter (fun st => ¬ isAct1 st), _) :=
              (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        _ = _ := add_comm _ _
    have hinact1 :
        ∑ st ∈ (V_dom ×ˢ S_Y.powerset).filter (fun st => ¬ isAct1 st),
          |g (W : ℝ) (c_shift - (((CP20.Divisor.weight st.1 + CP20.Divisor.weight st.2 : ℕ) : ℝ) - (m : ℝ)))| ≤
        genNonposAbsSum A₀ B₀ γ Z Kstar W m c_shift (f₀ + S * T_cls) := by
      unfold genNonposAbsSum
      have hrhs_eq :
          ∑ V_set ∈ V_dom, ∑ U_set ∈ S_Y.powerset.filter (fun T' => CP20.Divisor.weight V_set + CP20.Divisor.weight T' ≤ m),
            |g (W : ℝ) (c_shift - (((CP20.Divisor.weight V_set + CP20.Divisor.weight U_set : ℕ) : ℝ) - (m : ℝ)))| =
          ∑ st ∈ (V_dom ×ˢ S_Y.powerset).filter (fun st => CP20.Divisor.weight st.1 + CP20.Divisor.weight st.2 ≤ m),
            |g (W : ℝ) (c_shift - (((CP20.Divisor.weight st.1 + CP20.Divisor.weight st.2 : ℕ) : ℝ) - (m : ℝ)))| := by
        symm
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun S' _ => (Finset.sum_filter _ _).symm
      rw [hrhs_eq]
      refine (Finset.sum_subset ?_ ?_).ge
      · intro st hst
        obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hst
        exact Finset.mem_filter.mpr ⟨hp, fun h => by omega⟩
      · intro st hst hnot
        obtain ⟨hp, hnact⟩ := Finset.mem_filter.mp hst
        have hgtD : m + D_max < CP20.Divisor.weight st.1 + CP20.Divisor.weight st.2 := by
          simp only [Finset.mem_filter, hp, true_and] at hnot
          dsimp only [isAct1] at hnact
          omega
        have hgz : g (W : ℝ) (c_shift - (((CP20.Divisor.weight st.1 + CP20.Divisor.weight st.2 : ℕ) : ℝ) - (m : ℝ))) = 0 := by
          apply g_eq_zero hW_pos
          have h1 : (m : ℝ) + (D_max : ℝ) ≤ ((CP20.Divisor.weight st.1 + CP20.Divisor.weight st.2 : ℕ) : ℝ) := by
            exact_mod_cast (show m + D_max ≤ CP20.Divisor.weight st.1 + CP20.Divisor.weight st.2 by omega)
          have hD_r : (D_max : ℝ) = 2 * (W : ℝ) + (c_ceil : ℝ) := by dsimp only [D_max]; push_cast; ring
          rw [abs_of_nonpos (by linarith)]
          linarith
        rw [hgz, abs_zero]
    have hact1_card : ((V_dom ×ˢ S_Y.powerset).filter isAct1).card ≤ target.card := by
      let ψ : Finset K[X] × Finset K[X] → Σ _ : ℕ, K[X] := fun st =>
        ⟨CP20.Divisor.weight st.1 + CP20.Divisor.weight st.2 - m,
          CP20.Divisor.block st.1 * CP20.Divisor.block st.2⟩
      refine Finset.card_le_card_of_injOn ψ ?_ ?_
      · intro st hst
        rw [Finset.mem_coe] at hst ⊢
        obtain ⟨hp, hgt, hle⟩ := Finset.mem_filter.mp hst
        obtain ⟨hS', hT'⟩ := Finset.mem_product.mp hp
        exact (hbuild_target hS' (Finset.mem_powerset.mp hT') hgt hle).1
      · intro st₁ hst₁ st₂ hst₂ hEq
        rw [Finset.mem_coe] at hst₁ hst₂
        obtain ⟨hp₁, hgt₁, hle₁⟩ := Finset.mem_filter.mp hst₁
        obtain ⟨hp₂, hgt₂, hle₂⟩ := Finset.mem_filter.mp hst₂
        obtain ⟨hS₁, hT₁⟩ := Finset.mem_product.mp hp₁
        obtain ⟨hS₂, hT₂⟩ := Finset.mem_product.mp hp₂
        have hb₁ := hbuild_target hS₁ (Finset.mem_powerset.mp hT₁) hgt₁ hle₁
        have hb₂ := hbuild_target hS₂ (Finset.mem_powerset.mp hT₂) hgt₂ hle₂
        have hL_eq : CP20.Divisor.block st₁.1 * CP20.Divisor.block st₁.2 =
            CP20.Divisor.block st₂.1 * CP20.Divisor.block st₂.2 := by
          have := congrArg Sigma.snd hEq; simpa [ψ] using this
        exact Prod.ext (by rw [← hb₁.2.1, ← hb₂.2.1, hL_eq]) (by rw [← hb₁.2.2, ← hb₂.2.2, hL_eq])
    have hact1_le :
        ∑ st ∈ (V_dom ×ˢ S_Y.powerset).filter isAct1,
          |g (W : ℝ) (c_shift - (((CP20.Divisor.weight st.1 + CP20.Divisor.weight st.2 : ℕ) : ℝ) - (m : ℝ)))| ≤
        10 * (W : ℝ) * (target.card : ℝ) := by
      calc
        ∑ st ∈ (V_dom ×ˢ S_Y.powerset).filter isAct1, _
            ≤ ∑ _st ∈ (V_dom ×ˢ S_Y.powerset).filter isAct1, (10 * (W : ℝ)) :=
              Finset.sum_le_sum fun st _ => (abs_g_le hW_pos _).trans (by linarith)
        _ = (((V_dom ×ˢ S_Y.powerset).filter isAct1).card : ℝ) * (10 * (W : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (target.card : ℝ) * (10 * (W : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hact1_card) (by positivity)
        _ = 10 * (W : ℝ) * (target.card : ℝ) := mul_comm _ _
    linarith

/-- **Step F2 (`genExtendedPhysSum_avg_bound`, `CP20-Q4 §§9–10`)**:
Averaging `genExtendedPhysSum_pointwise_charge` over `polyClass K S f₀ m` yields
`|finAvg cls (genExtendedPhysSum)| ≤
  16 * exp 4 * (c_ceil + Kstar) * Kstar^2 / (Z + 1) + C_phys * W * (1 + log W)^2 / n`. -/
theorem genExtendedPhysSum_avg_bound {A₀ B₀ S : K[X]}
    (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0) (hSmon : S.Monic)
    (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    (hCorr : GeneralCorrelationHyp K A₀ B₀ S) (J : ℕ) :
    let c_ceil : ℕ := S.natDegree + J + (A₀.natDegree + 1) / 2
    ∃ C_phys : ℝ, 0 < C_phys ∧ ∃ N_phys : ℕ, ∀ n : ℕ, N_phys ≤ n →
      ∀ γ : K, γ ≠ 0 → ∀ f₀ ∈ polyBox K γ n, IsCoprime (A₀ * f₀ ^ 2 + B₀) S →
      let m := n - S.natDegree - J
      let N := 2 * n + A₀.natDegree
      let c_shift : ℝ := (N : ℝ) / 2 - (m : ℝ)
      let W := genW n
      |finAvg (polyClass K S f₀ m)
        (genExtendedPhysSum A₀ B₀ γ (innerZ m) (innerKstar K m) W m c_shift)| ≤
        16 * Real.exp 4 * ((c_ceil : ℝ) + (innerKstar K m : ℝ)) * (innerKstar K m : ℝ) ^ 2 /
            ((innerZ m : ℝ) + 1) +
          C_phys * (W : ℝ) * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ) := by
  intro c_ceil
  obtain ⟨C₂₀, hC₂₀, N₂₀, hsieve20⟩ := gen_two_color_sieve_bound_eq20 hA₀ hW₀ hSmon hS_bad hCorr J
  obtain ⟨N₀, hparams⟩ := genParams_eventually K A₀ B₀ S J
  refine ⟨60 * C₂₀, by positivity, max N₂₀ N₀, fun n hn γ hγ f₀ hf₀ hadm => ?_⟩
  dsimp only
  have hn20 : N₂₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨_, _, hm2, hm_half, hSJ_n, hdegB, _, hW1, _, hcW, _, hK1, _, _, hZ1, hSZ, h4WR0Z,
    hDKZ, _, _, h3WR0, h2ZmK, hDm, _, _, hKCW⟩ := hparams n hn0
  set m := n - S.natDegree - J
  set N := 2 * n + A₀.natDegree
  set c_shift : ℝ := (N : ℝ) / 2 - (m : ℝ)
  set W := genW n
  set D_max := 2 * W + c_ceil
  set Z := innerZ m
  set R0 := innerR0 m
  set Kstar := innerKstar K m
  have hSm : S.natDegree + m ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hR0Z : R0 ≤ Z := Nat.div_le_self Z 20
  have hc0 : 0 ≤ c_shift := by
    dsimp only [c_shift, N]
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) A₀.natDegree]
  have hc_le : c_shift ≤ (c_ceil : ℝ) := by
    dsimp only [c_shift, c_ceil, N]
    have hm_eq : (m : ℝ) = (n : ℝ) - (S.natDegree : ℝ) - (J : ℝ) := by
      have : m + S.natDegree + J = n := by omega
      have hcast : ((m + S.natDegree + J : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have hdiv : (A₀.natDegree : ℝ) / 2 ≤ (((A₀.natDegree + 1) / 2 : ℕ) : ℝ) := by
      have : A₀.natDegree ≤ 2 * ((A₀.natDegree + 1) / 2) := by omega
      have hcast : (A₀.natDegree : ℝ) ≤ 2 * (((A₀.natDegree + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    push_cast; linarith
  -- Step 1: Average `genExtendedPhysSum_pointwise_charge`!
  have hstep1 :
      |finAvg (polyClass K S f₀ m) (genExtendedPhysSum A₀ B₀ γ Z Kstar W m c_shift)| ≤
        finAvg (polyClass K S f₀ m) (genNonposAbsSum A₀ B₀ γ Z Kstar W m c_shift) +
        (10 / (W : ℝ)) * ∑ d ∈ Finset.Icc 1 D_max,
          genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
            if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
              ((min (secondSmallDeg K Z W (L * Q)) W : ℕ) : ℝ) ^ 2
            else 0) := by
    refine (abs_finAvg_le_finAvg_abs _ _).trans ?_
    unfold finAvg
    rw [card_polyClass hSmon.ne_zero m, Nat.cast_pow]
    have hsum_pt :
        ∑ F ∈ polyClass K S f₀ m, |genExtendedPhysSum A₀ B₀ γ Z Kstar W m c_shift F| ≤
          (∑ F ∈ polyClass K S f₀ m, genNonposAbsSum A₀ B₀ γ Z Kstar W m c_shift F) +
          (10 / (W : ℝ)) * ∑ d ∈ Finset.Icc 1 D_max,
            ∑ F ∈ polyClass K S f₀ m,
              ∑ L ∈ (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F),
                if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
                  ((min (secondSmallDeg K Z W (L * (monicGenY A₀ B₀ γ F / L))) W : ℕ) : ℝ) ^ 2
                else 0 := by
      have h1 := Finset.sum_le_sum fun F hF =>
        genExtendedPhysSum_pointwise_charge hA₀ hW₀ hSmon hS_bad hγ hdegB hSm hf₀ hadm
          hW1 hR0Z hKCW hc0 hc_le hF
      refine h1.trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib]
      congr 1
      have hF_rew : ∀ F ∈ polyClass K S f₀ m,
          (10 * ((min (secondSmallDeg K Z W (monicGenY A₀ B₀ γ F)) W : ℕ) : ℝ) ^ 2 / (W : ℝ)) *
            ∑ d ∈ Finset.Icc 1 D_max,
              (((CP20.Divisor.monics K (m + d)).filter
                (fun L => L ∣ monicGenY A₀ B₀ γ F ∧ ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L)).card : ℝ) =
          (10 / (W : ℝ)) * ∑ d ∈ Finset.Icc 1 D_max,
            ∑ L ∈ (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F),
              if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
                ((min (secondSmallDeg K Z W (L * (monicGenY A₀ B₀ γ F / L))) W : ℕ) : ℝ) ^ 2
              else 0 := by
        intro F _
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hinner :
            ∑ L ∈ (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F),
              (if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
                ((min (secondSmallDeg K Z W (L * (monicGenY A₀ B₀ γ F / L))) W : ℕ) : ℝ) ^ 2
              else 0) =
            (((CP20.Divisor.monics K (m + d)).filter
              (fun L => L ∣ monicGenY A₀ B₀ γ F ∧ ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L)).card : ℝ) *
              ((min (secondSmallDeg K Z W (monicGenY A₀ B₀ γ F)) W : ℕ) : ℝ) ^ 2 := by
          rw [← Finset.sum_filter, Finset.filter_filter]
          have hconst : ∀ L ∈ (CP20.Divisor.monics K (m + d)).filter
              (fun L => L ∣ monicGenY A₀ B₀ γ F ∧ ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L),
              ((min (secondSmallDeg K Z W (L * (monicGenY A₀ B₀ γ F / L))) W : ℕ) : ℝ) ^ 2 =
              ((min (secondSmallDeg K Z W (monicGenY A₀ B₀ γ F)) W : ℕ) : ℝ) ^ 2 := by
            intro L hL
            obtain ⟨hLm, hLdvd, _⟩ := Finset.mem_filter.mp hL
            rw [EuclideanDomain.mul_div_cancel' (CP20.Divisor.mem_monics.mp hLm).1.ne_zero hLdvd]
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        rw [hinner]; ring
      rw [Finset.sum_congr rfl hF_rew, ← Finset.mul_sum, Finset.sum_comm]
    calc
      (∑ F ∈ polyClass K S f₀ m, |genExtendedPhysSum A₀ B₀ γ Z Kstar W m c_shift F|) / (Fintype.card K : ℝ) ^ m
          ≤ _ / (Fintype.card K : ℝ) ^ m := div_le_div_of_nonneg_right hsum_pt (by positivity)
      _ = (∑ F ∈ polyClass K S f₀ m, genNonposAbsSum A₀ B₀ γ Z Kstar W m c_shift F) / (Fintype.card K : ℝ) ^ m +
            (10 / (W : ℝ)) * ∑ d ∈ Finset.Icc 1 D_max,
              genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
                if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
                  ((min (secondSmallDeg K Z W (L * Q)) W : ℕ) : ℝ) ^ 2
                else 0) := by
            rw [add_div]; congr 1; unfold genMeasureM
            rw [mul_div_assoc]; congr 1; rw [← one_div_mul_eq_div, Finset.mul_sum]
  -- Step 2: Bound each `d ∈ Icc 1 D_max` via `weighted_min_sq_eq_sum_odd` and `hsieve20`!
  have hd_bound : ∀ d ∈ Finset.Icc 1 D_max,
      (10 / (W : ℝ)) * genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
        if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
          ((min (secondSmallDeg K Z W (L * Q)) W : ℕ) : ℝ) ^ 2
        else 0) ≤
      20 * C₂₀ * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ) := by
    intro d hd
    obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
    have hodd :
        genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
            ((min (secondSmallDeg K Z W (L * Q)) W : ℕ) : ℝ) ^ 2
          else 0) =
        ∑ j ∈ Finset.range W, ((2 * j + 1 : ℕ) : ℝ) *
          genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
            if (∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L) ∧ j < secondSmallDeg K Z W (L * Q)
            then (1 : ℝ) else 0) := by
      unfold genMeasureM
      have hF_odd : ∀ F,
          ∑ L ∈ (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F),
            (if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
              ((min (secondSmallDeg K Z W (L * (monicGenY A₀ B₀ γ F / L))) W : ℕ) : ℝ) ^ 2
            else 0) =
          ∑ j ∈ Finset.range W, ((2 * j + 1 : ℕ) : ℝ) *
            ∑ L ∈ (CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F),
              (if (∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L) ∧ j < secondSmallDeg K Z W (L * (monicGenY A₀ B₀ γ F / L))
              then (1 : ℝ) else 0) := by
        intro F
        have h := weighted_min_sq_eq_sum_odd
          ((CP20.Divisor.monics K (m + d)).filter (fun L => L ∣ monicGenY A₀ B₀ γ F))
          (fun _ => (1 : ℝ))
          (fun L => ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L)
          (fun L => secondSmallDeg K Z W (L * (monicGenY A₀ B₀ γ F / L))) W
        simp only [one_mul] at h
        refine (Finset.sum_congr rfl fun L _ => ?_).trans
          (h.trans (Finset.sum_congr rfl fun j _ => congrArg _ (Finset.sum_congr rfl fun L _ => ?_)))
        · by_cases hE : ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L <;> simp [hE]
        · by_cases hE : (∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L) ∧
              j < secondSmallDeg K Z W (L * (monicGenY A₀ B₀ γ F / L)) <;> simp [hE]
      simp_rw [hF_odd]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [hodd, Finset.mul_sum]
    have hj_bound : ∀ j ∈ Finset.range W,
        (10 / (W : ℝ)) * (((2 * j + 1 : ℕ) : ℝ) *
          genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
            if (∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L) ∧ j < secondSmallDeg K Z W (L * Q)
            then (1 : ℝ) else 0)) ≤
        20 * C₂₀ * (1 + Real.log (W : ℝ)) / (n : ℝ) * (1 / ((j : ℝ) + 1)) := by
      intro j hj
      have hjW : j < W := Finset.mem_range.mp hj
      have hmono :
          genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
            if (∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L) ∧ j < secondSmallDeg K Z W (L * Q)
            then (1 : ℝ) else 0) ≤
          genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
            if (∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L) ∧
                ((irreduciblesUpTo K j).filter (fun P => P ∣ L ∨ P ∣ Q)).card ≤ 1
            then (1 : ℝ) else 0) := by
        refine genMeasureM_mono fun F hF L hL => ?_
        obtain ⟨T_c, hT_c, rfl⟩ := Finset.mem_image.mp hF
        have hFbox := polyClass_subset_polyBox hSmon hf₀ hSm (Finset.mem_image.mpr ⟨T_c, hT_c, rfl⟩)
        have hcopY := isCoprime_quad_of_mem_polyClass (T := T_c) hadm
        have hYm := (monicGenY_props hA₀ hW₀ hS_bad hγ hdegB hFbox hcopY).1
        obtain ⟨hLm, hLdvd⟩ := Finset.mem_filter.mp hL
        have hLmon := (CP20.Divisor.mem_monics.mp hLm).1
        have hmulLQ := EuclideanDomain.mul_div_cancel' hLmon.ne_zero hLdvd
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso; apply h2
          refine ⟨h1.1, ?_⟩
          have hjb : j < secondSmallDeg K Z W (monicGenY A₀ B₀ γ (f₀ + S * T_c)) := by rw [← hmulLQ]; exact h1.2
          exact low_events_le_one_of_lt_secondSmallDeg hYm hLmon hLdvd (by omega) hjb
        · norm_num
        · exact le_rfl
      have hs := hsieve20 n hn20 γ hγ f₀ hf₀ hadm d hd1 hdD j hjW.le
      have hM_le := hmono.trans hs
      have hlog_le : 1 + Real.log ((j : ℝ) + 1) ≤ 1 + Real.log (W : ℝ) := by
        have h1 : (j : ℝ) + 1 ≤ (W : ℝ) := by exact_mod_cast (show j + 1 ≤ W by omega)
        linarith [Real.log_le_log (by positivity) h1]
      have hlogj_nn : 0 ≤ 1 + Real.log ((j : ℝ) + 1) := by
        linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j] : (1 : ℝ) ≤ (j : ℝ) + 1)]
      have h2j1 : ((2 * j + 1 : ℕ) : ℝ) ≤ 2 * ((j : ℝ) + 1) := by push_cast; linarith
      have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      calc
        (10 / (W : ℝ)) * (((2 * j + 1 : ℕ) : ℝ) * _)
            ≤ (10 / (W : ℝ)) * (((2 * j + 1 : ℕ) : ℝ) *
                (C₂₀ * ((W : ℝ) / (n : ℝ)) * (1 + Real.log ((j : ℝ) + 1)) / ((j : ℝ) + 1) ^ 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _)) (by positivity)
        _ ≤ (10 / (W : ℝ)) * ((2 * ((j : ℝ) + 1)) *
                (C₂₀ * ((W : ℝ) / (n : ℝ)) * (1 + Real.log (W : ℝ)) / ((j : ℝ) + 1) ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine mul_le_mul h2j1 ?_ (div_nonneg (mul_nonneg (by positivity) hlogj_nn) (sq_nonneg _)) (by positivity)
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by positivity)) (sq_nonneg _)
        _ = 20 * C₂₀ * (1 + Real.log (W : ℝ)) / (n : ℝ) * (1 / ((j : ℝ) + 1)) := by
              field_simp [hW_pos.ne', hn_pos.ne', hj1_pos.ne']; ring
    have hsum_harm : ∑ j ∈ Finset.range W, (1 : ℝ) / ((j : ℝ) + 1) = harmonicSum W := by
      unfold harmonicSum
      refine Finset.sum_bij (fun j _ => j + 1)
        (fun j hj => Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
        (fun _ _ _ _ h => by omega)
        (fun k hk => ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
          by have := Finset.mem_Icc.mp hk; omega⟩)
        (fun j _ => by push_cast; rfl)
    have hharm_le : harmonicSum W ≤ 1 + Real.log (W : ℝ) := by
      suffices hgen : ∀ t : ℕ, 1 ≤ t → harmonicSum t ≤ 1 + Real.log (t : ℝ) from hgen W hW1
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => simp [harmonicSum]
      | succ k hk ih =>
        rw [harmonicSum_succ]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at hlog
        have hsub : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp [hk1_pos.ne']; ring
        push_cast; linarith
    calc
      ∑ j ∈ Finset.range W, _
          ≤ ∑ j ∈ Finset.range W, (20 * C₂₀ * (1 + Real.log (W : ℝ)) / (n : ℝ) * (1 / ((j : ℝ) + 1))) :=
            Finset.sum_le_sum hj_bound
      _ = 20 * C₂₀ * (1 + Real.log (W : ℝ)) / (n : ℝ) * harmonicSum W := by rw [← Finset.mul_sum, hsum_harm]
      _ ≤ 20 * C₂₀ * (1 + Real.log (W : ℝ)) / (n : ℝ) * (1 + Real.log (W : ℝ)) := by
            refine mul_le_mul_of_nonneg_left hharm_le ?_
            have hlogW : 0 ≤ Real.log (W : ℝ) := Real.log_nonneg (by exact_mod_cast hW1); positivity
      _ = 20 * C₂₀ * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ) := by ring
  have hnonpos := gen_nonpos_extension_bound hA₀ hW₀ hSmon hS_bad hγ hdegB hSm hf₀ hadm
    hW1 (by omega) hSZ h2ZmK (by omega) hc0 hc_le
  have hD_le_3W : (D_max : ℝ) ≤ 3 * (W : ℝ) := by
    have : D_max ≤ 3 * W := by omega
    exact_mod_cast this
  have hsum_d :
      (10 / (W : ℝ)) * ∑ d ∈ Finset.Icc 1 D_max,
        genMeasureM K A₀ B₀ S f₀ γ m d (fun L Q =>
          if ∀ P ∈ upperBandPrimes K W R0, ¬ P ∣ L then
            ((min (secondSmallDeg K Z W (L * Q)) W : ℕ) : ℝ) ^ 2
          else 0) ≤
      60 * C₂₀ * (W : ℝ) * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ) := by
    rw [Finset.mul_sum]
    calc
      ∑ d ∈ Finset.Icc 1 D_max, _
          ≤ ∑ _d ∈ Finset.Icc 1 D_max, (20 * C₂₀ * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ)) :=
            Finset.sum_le_sum hd_bound
      _ = (D_max : ℝ) * (20 * C₂₀ * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc, show D_max + 1 - 1 = D_max by omega, nsmul_eq_mul]
      _ ≤ (3 * (W : ℝ)) * (20 * C₂₀ * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right hD_le_3W (by positivity)
      _ = 60 * C₂₀ * (W : ℝ) * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ) := by ring
  linarith

set_option maxHeartbeats 400000 in
/-- **Single Admissible Class Main Theorem (`q4_general_class_asymptotic`, `CP20-Q4 §10`)**:
In every fixed admissible boundary class `polyClass K S f₀ m` (`m = n - S.natDegree - J`),
the irreducible count `countIrredGeneralClass K A₀ B₀ S f₀ m` satisfies
`countIrredGeneralClass = H_S * (q^m / N) * (1 + O((log n)^3 / n^(1/3)))`,
uniformly over `γ ≠ 0` and all admissible `f₀ ∈ polyBox K γ n`. -/
theorem q4_general_class_asymptotic
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ S : K[X]) (hA₀ : A₀ ≠ 0) (hW₀ : wronskian A₀ B₀ ≠ 0)
    (hSmon : S.Monic) (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    (J : ℕ) {C_out c_out : ℝ} (hCout : 0 < C_out) (hcout : 0 < c_out) {N_out : ℕ}
    (hdecay : ∀ n : ℕ, N_out ≤ n → ∀ γ : K, γ ≠ 0 →
      ∀ f₀ ∈ polyBox K γ n, IsCoprime (A₀ * f₀ ^ 2 + B₀) S →
      let m := n - S.natDegree - J
      ∀ d : ℕ, outerL0 n + S.natDegree ≤ d → d ≤ n →
        |genOuterCoeff K A₀ B₀ S f₀ m (n - d)| ≤
          C_out * Real.exp (-c_out * (Real.log (n : ℝ)) ^ 2))
    (hCorr : GeneralCorrelationHyp K A₀ B₀ S) :
    ∃ C : ℝ, 0 < C ∧ ∃ N_cls : ℕ, ∀ n : ℕ, N_cls ≤ n →
      ∀ γ : K, γ ≠ 0 →
      ∀ f₀ ∈ polyBox K γ n, IsCoprime (A₀ * f₀ ^ 2 + B₀) S →
        let m := n - S.natDegree - J
        let N := 2 * n + A₀.natDegree
        |((countIrredGeneralClass K A₀ B₀ S f₀ m : ℝ) -
            localSieveFactor K S * ((Fintype.card K : ℝ) ^ m / (N : ℝ)))| ≤
          C * (localSieveFactor K S * ((Fintype.card K : ℝ) ^ m / (N : ℝ))) *
            ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) := by
  set c_ceil : ℕ := S.natDegree + J + (A₀.natDegree + 1) / 2
  obtain ⟨C_main, hC_main, N_main, hmain⟩ := gen_unsigned_main_term_error hA₀ hW₀ hSmon hS_bad J
  obtain ⟨C_so, hC_so, N_so, hso⟩ := gen_signed_outer_error (K := K) hCout hcout hdecay
  obtain ⟨C_pref, hC_pref, N_pref, hpref⟩ := gen_prefix_error_bound_eq17 hA₀ hW₀ hS_bad hCorr J
  obtain ⟨C_unif, hC_unif, hunif⟩ := gen_uniform_term_bound (K := K) hSmon c_ceil
  obtain ⟨C_phys, hC_phys, N_phys, hphys⟩ := genExtendedPhysSum_avg_bound hA₀ hW₀ hSmon hS_bad hCorr J
  obtain ⟨N₀, hparams⟩ := genParams_eventually K A₀ B₀ S J
  obtain ⟨hu_bd, _, _⟩ := uCoeff_bounds (K := K) hSmon.ne_zero
  set C_S : ℝ := 2 * (3 : ℝ) ^ (CP20.Divisor.primes S).card
  have hC_S_pos : 0 < C_S := by positivity
  have hHS_pos : 0 < localSieveFactor K S := localSieveFactor_pos hSmon.ne_zero
  set N_cls : ℕ := max (max (max N_main N_so) (max N_pref N_phys)) N₀
  set C_zf : ℝ := 6144 * 16 * 6 * C_S
  have hC_zf_pos : 0 < C_zf := by dsimp only [C_zf]; positivity
  set C_norm : ℝ :=
    (C_main + C_so + C_pref + C_zf) +
    C_unif * (2 * 10 ^ 7 : ℝ) * 400 +
    32 * Real.exp 4 * (2 * 10 ^ 7 : ℝ) * ((c_ceil : ℝ) + 101) * (101 : ℝ) ^ 2 +
    C_phys * 100 * 4
  have hC_norm_pos : 0 < C_norm := by dsimp only [C_norm, C_zf]; positivity
  refine ⟨C_norm / localSieveFactor K S, div_pos hC_norm_pos hHS_pos, N_cls,
    fun n hn γ hγ f₀ hf₀ hadm => ?_⟩
  dsimp only
  have hn_main : N_main ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hn_so : N_so ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hn
  have hn_pref : N_pref ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hn_phys : N_phys ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hn
  have hn0 : N₀ ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨hn36, hlog40, hm2, hm_half, hSJ_n, hdegB, _, hW1, hWup, hcW, _, hK1, _, hKup, hZ1, hSZ,
    _, hDKZ, _, _, _, h2ZmK, hDm, _, _, hKCW⟩ := hparams n hn0
  set m := n - S.natDegree - J
  set N := 2 * n + A₀.natDegree
  set c_shift : ℝ := (N : ℝ) / 2 - (m : ℝ)
  set W := genW n
  set D_max := 2 * W + c_ceil
  set Z := innerZ m
  set Kstar := innerKstar K m
  have hSm : S.natDegree + m ≤ n := by omega
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hW_pos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by linarith
  have hn13_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have hc0 : 0 ≤ c_shift := by
    dsimp only [c_shift, N]
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
    push_cast; linarith [Nat.cast_nonneg (α := ℝ) A₀.natDegree]
  have hc_le : c_shift ≤ (c_ceil : ℝ) := by
    dsimp only [c_shift, c_ceil, N]
    have hm_eq : (m : ℝ) = (n : ℝ) - (S.natDegree : ℝ) - (J : ℝ) := by
      have : m + S.natDegree + J = n := by omega
      have hcast : ((m + S.natDegree + J : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast this
      push_cast at hcast; linarith
    have hdiv : (A₀.natDegree : ℝ) / 2 ≤ (((A₀.natDegree + 1) / 2 : ℕ) : ℝ) := by
      have : A₀.natDegree ≤ 2 * ((A₀.natDegree + 1) / 2) := by omega
      have hcast : (A₀.natDegree : ℝ) ≤ 2 * (((A₀.natDegree + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    push_cast; linarith
  -- Step 1: Pointwise folding split averaged over `polyClass K S f₀ m`!
  set TermA : ℝ := finAvg (polyClass K S f₀ m)
    (fun F => ∑ j ∈ Finset.range (m + 1), ((N : ℝ) / 2 - (j : ℝ)) * (CP20.Divisor.B (A₀ * F ^ 2 + B₀) j : ℝ))
  set TermB : ℝ := ∑ d ∈ Finset.Icc 1 D_max, g (W : ℝ) (c_shift - (d : ℝ)) *
    finAvg (polyClass K S f₀ m) (fun F => (CP20.Divisor.B (A₀ * F ^ 2 + B₀) (m + d) : ℝ))
  set TermC : ℝ := finAvg (polyClass K S f₀ m) (fun F =>
    ∑ j ∈ Finset.range ((N + 1) / 2),
      (((N : ℝ) / 2 - (j : ℝ)) - g (W : ℝ) ((N : ℝ) / 2 - (j : ℝ))) *
        ((CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ) * (CP20.Divisor.B (A₀ * F ^ 2 + B₀) j : ℝ)))
  have havg_fold :
      (N : ℝ) * (countIrredGeneralClass K A₀ B₀ S f₀ m : ℝ) / (Fintype.card K : ℝ) ^ m =
        TermA + TermB - TermC := by
    have hpt : ∀ F ∈ polyClass K S f₀ m,
        (N : ℝ) * (if Irreducible (A₀ * F ^ 2 + B₀) then (1 : ℝ) else 0) =
        (∑ j ∈ Finset.range (m + 1), ((N : ℝ) / 2 - (j : ℝ)) * (CP20.Divisor.B (A₀ * F ^ 2 + B₀) j : ℝ)) +
        (∑ d ∈ Finset.Icc 1 D_max, g (W : ℝ) (c_shift - (d : ℝ)) * (CP20.Divisor.B (A₀ * F ^ 2 + B₀) (m + d) : ℝ)) -
        (∑ j ∈ Finset.range ((N + 1) / 2),
          (((N : ℝ) / 2 - (j : ℝ)) - g (W : ℝ) ((N : ℝ) / 2 - (j : ℝ))) *
            ((CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ) * (CP20.Divisor.B (A₀ * F ^ 2 + B₀) j : ℝ))) := by
      intro F hF
      obtain ⟨T_c, hT_c, rfl⟩ := Finset.mem_image.mp hF
      have hFbox := polyClass_subset_polyBox hSmon hf₀ hSm (Finset.mem_image.mpr ⟨T_c, hT_c, rfl⟩)
      have hcopY := isCoprime_quad_of_mem_polyClass (T := T_c) hadm
      obtain ⟨hYm, hYsq, hYdeg, hassoc, _⟩ := monicGenY_props hA₀ hW₀ hS_bad hγ hdegB hFbox hcopY
      have hfold := general_pointwise_folding_split (W := W) (c_ceil := c_ceil) (m := m)
        hYm hYsq hYdeg (by omega) hW1 (by omega) hc_le hcW
      have hirr : Irreducible (monicGenY A₀ B₀ γ (f₀ + S * T_c)) ↔ Irreducible (A₀ * (f₀ + S * T_c) ^ 2 + B₀) :=
        hassoc.irreducible_iff
      have hmu : CP20.mobius (monicGenY A₀ B₀ γ (f₀ + S * T_c)) = CP20.mobius (A₀ * (f₀ + S * T_c) ^ 2 + B₀) :=
        CP20.mobius_associated hassoc
      have hB : ∀ j, CP20.Divisor.B (monicGenY A₀ B₀ γ (f₀ + S * T_c)) j =
          CP20.Divisor.B (A₀ * (f₀ + S * T_c) ^ 2 + B₀) j := fun j => by
        unfold CP20.Divisor.B CP20.Divisor.divisors; rw [hassoc.normalizedFactors_eq]
      simp only [hirr, hmu, hB] at hfold
      exact hfold
    have hlhs : (N : ℝ) * (countIrredGeneralClass K A₀ B₀ S f₀ m : ℝ) / (Fintype.card K : ℝ) ^ m =
        finAvg (polyClass K S f₀ m) (fun F => (N : ℝ) * (if Irreducible (A₀ * F ^ 2 + B₀) then (1 : ℝ) else 0)) := by
      unfold finAvg countIrredGeneralClass
      rw [card_polyClass hSmon.ne_zero m, Nat.cast_pow, ← Finset.mul_sum, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hB_swap :
        TermB = finAvg (polyClass K S f₀ m)
          (fun F => ∑ d ∈ Finset.Icc 1 D_max, g (W : ℝ) (c_shift - (d : ℝ)) *
            (CP20.Divisor.B (A₀ * F ^ 2 + B₀) (m + d) : ℝ)) := by
      dsimp only [TermB]; unfold finAvg
      rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.mul_sum, mul_assoc, ← div_eq_mul_inv]
    rw [hlhs, hB_swap]
    dsimp only [TermA, TermC]; unfold finAvg
    rw [← add_div, ← sub_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl hpt
  -- Step 2: Decompose `TermB` via `gen_inner_coeff_eq16` into prefix + rem + zero-freq!
  set S_zf : ℝ := ∑ d ∈ Finset.Icc 1 D_max, g (W : ℝ) (c_shift - (d : ℝ)) * uCoeff K S (m + d)
  set S_pr : ℝ := ∑ d ∈ Finset.Icc 1 D_max, g (W : ℝ) (c_shift - (d : ℝ)) *
    ((1 / (Fintype.card K : ℝ) ^ (m + d)) *
      ∑ L ∈ prefixSqfCoprime K S Z Kstar m d,
        (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1))
  set S_rm_phys : ℝ := ∑ d ∈ Finset.Icc 1 D_max, g (W : ℝ) (c_shift - (d : ℝ)) *
    ((1 / (Fintype.card K : ℝ) ^ m) *
      ∑ L ∈ remSqfCoprime K S Z Kstar m d,
        (CP20.mobius L : ℝ) * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ))
  set S_un : ℝ := ∑ d ∈ Finset.Icc 1 D_max, g (W : ℝ) (c_shift - (d : ℝ)) *
    ((1 / (Fintype.card K : ℝ) ^ (m + d)) *
      ∑ L ∈ remSqfCoprime K S Z Kstar m d, (CP20.mobius L : ℝ))
  set S_ph : ℝ := finAvg (polyClass K S f₀ m) (genExtendedPhysSum A₀ B₀ γ Z Kstar W m c_shift)
  have hTermB_split : TermB = S_pr + S_rm_phys - S_un + S_zf := by
    have h1 : TermB = S_pr + (S_rm_phys - S_un) + S_zf := by
      dsimp only [TermB, S_pr, S_rm_phys, S_un, S_zf]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      rw [gen_inner_coeff_eq16 hA₀ hW₀ hSmon hS_bad hγ hd1 hdegB hSm hf₀ hadm]
      have hpart := Finset.sum_filter_add_sum_filter_not (sqfMonicsCoprime K S (m + d))
        (fun L => d + Kstar ≤ (smallPart Z L).natDegree)
        (fun L => (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1))
      have hnot_eq : (sqfMonicsCoprime K S (m + d)).filter (fun L => ¬ (d + Kstar ≤ (smallPart Z L).natDegree)) =
          remSqfCoprime K S Z Kstar m d := by
        ext L; simp only [remSqfCoprime, Finset.mem_filter, not_le]
      have hpref_eq : (sqfMonicsCoprime K S (m + d)).filter (fun L => d + Kstar ≤ (smallPart Z L).natDegree) =
          prefixSqfCoprime K S Z Kstar m d := rfl
      rw [hnot_eq, hpref_eq] at hpart
      have hrem_split :
          (1 / (Fintype.card K : ℝ) ^ (m + d)) *
            ∑ L ∈ remSqfCoprime K S Z Kstar m d,
              (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1) =
          (1 / (Fintype.card K : ℝ) ^ m) *
            ∑ L ∈ remSqfCoprime K S Z Kstar m d,
              (CP20.mobius L : ℝ) * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) -
          (1 / (Fintype.card K : ℝ) ^ (m + d)) *
            ∑ L ∈ remSqfCoprime K S Z Kstar m d, (CP20.mobius L : ℝ) := by
        have hs1 :
            ∑ L ∈ remSqfCoprime K S Z Kstar m d,
              (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1) =
            (Fintype.card K : ℝ) ^ d *
              ∑ L ∈ remSqfCoprime K S Z Kstar m d,
                (CP20.mobius L : ℝ) * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) -
            ∑ L ∈ remSqfCoprime K S Z Kstar m d, (CP20.mobius L : ℝ) := by
          have hsub :
              ∑ L ∈ remSqfCoprime K S Z Kstar m d,
                (CP20.mobius L : ℝ) * ((Fintype.card K : ℝ) ^ d * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ) - 1) =
              (∑ L ∈ remSqfCoprime K S Z Kstar m d,
                (Fintype.card K : ℝ) ^ d * ((CP20.mobius L : ℝ) * (classIndicatorI K A₀ B₀ S f₀ m L : ℝ))) -
              (∑ L ∈ remSqfCoprime K S Z Kstar m d, (CP20.mobius L : ℝ)) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun L _ => by ring
          rw [hsub, ← Finset.mul_sum]
        rw [hs1, pow_add]
        have h1' : (Fintype.card K : ℝ) ^ m ≠ 0 := (pow_pos hq_pos _).ne'
        have h2' : (Fintype.card K : ℝ) ^ d ≠ 0 := (pow_pos hq_pos _).ne'
        field_simp [h1', h2']
      rw [← hpart, mul_add, mul_add, hrem_split]
      ring
    linarith
  -- Step 3: Bound every error piece!
  have hB_main := hmain n hn_main γ hγ f₀ hf₀ hadm
  have hB_so := hso n hn_so γ hγ f₀ hf₀ hadm
  have hB_pref := hpref n hn_pref γ hγ f₀ hf₀ hadm
  have hB_unif := hunif (W := W) (Z := Z) (Kstar := Kstar) (m := m) (c_shift := c_shift)
    hW1 hK1 hSZ hc0 hc_le hDKZ (by omega) (by omega)
  have hB_ext := gen_remSqf_to_extendedPhysSum_diff hA₀ hW₀ hSmon hS_bad hγ hdegB hSm hf₀ hadm
    hW1 (by omega) hDKZ hDm hc0 hc_le
  have hB_nonpos := gen_nonpos_extension_bound hA₀ hW₀ hSmon hS_bad hγ hdegB hSm hf₀ hadm
    hW1 (by omega) hSZ h2ZmK (by omega) hc0 hc_le
  have hB_phys := hphys n hn_phys γ hγ f₀ hf₀ hadm
  -- Zero-frequency error `|S_zf| ≤ C_zf / n`
  have hB_zf : |S_zf| ≤ C_zf / (n : ℝ) := by
    have hpow := three_fourths_pow_le_poly (by omega : 1 ≤ m)
    have hm4_ge : (n : ℝ) ^ 4 / 16 ≤ (m : ℝ) ^ 4 := by
      have hhalf : (n : ℝ) / 2 ≤ (m : ℝ) := by
        have h2m : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hm_half
        linarith
      have h4 := pow_le_pow_left₀ (by positivity) hhalf 4
      have : ((n : ℝ) / 2) ^ 4 = (n : ℝ) ^ 4 / 16 := by ring
      linarith
    have h34_le : ((3 : ℝ) / 4) ^ m ≤ 6144 * 16 / (n : ℝ) ^ 4 := by
      refine hpow.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [hm4_ge]
    have hterm_zf : ∀ d ∈ Finset.Icc 1 D_max,
        |g (W : ℝ) (c_shift - (d : ℝ)) * uCoeff K S (m + d)| ≤
          2 * (W : ℝ) * (C_S * ((3 : ℝ) / 4) ^ m) := by
      intro d _
      rw [abs_mul]
      have hu : |uCoeff K S (m + d)| ≤ C_S * ((3 : ℝ) / 4) ^ m := by
        refine (hu_bd (m + d)).trans (mul_le_mul_of_nonneg_left ?_ hC_S_pos.le)
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right m d)
      exact mul_le_mul (abs_g_le hW_pos _) hu (abs_nonneg _) (by positivity)
    have hD_le_3W : (D_max : ℝ) ≤ 3 * (W : ℝ) := by exact_mod_cast (show D_max ≤ 3 * W by omega)
    have hW_le_n : (W : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show W ≤ n by omega)
    have hW2_le_n2 : (W : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hW_le_n 2
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    calc
      |S_zf| ≤ ∑ d ∈ Finset.Icc 1 D_max, |g (W : ℝ) (c_shift - (d : ℝ)) * uCoeff K S (m + d)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 D_max, (2 * (W : ℝ) * (C_S * ((3 : ℝ) / 4) ^ m)) :=
            Finset.sum_le_sum hterm_zf
      _ = (D_max : ℝ) * (2 * (W : ℝ) * (C_S * ((3 : ℝ) / 4) ^ m)) := by
            rw [Finset.sum_const, Nat.card_Icc, show D_max + 1 - 1 = D_max by omega, nsmul_eq_mul]
      _ ≤ (3 * (W : ℝ)) * (2 * (W : ℝ) * (C_S * (6144 * 16 / (n : ℝ) ^ 4))) :=
            mul_le_mul hD_le_3W (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h34_le hC_S_pos.le)
              (by positivity)) (by positivity) (by positivity)
      _ = C_zf * ((W : ℝ) ^ 2 / (n : ℝ) ^ 4) := by dsimp only [C_zf]; ring
      _ ≤ C_zf * ((n : ℝ) ^ 2 / (n : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hW2_le_n2 (by positivity)) hC_zf_pos.le
      _ ≤ C_zf * (1 / (n : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hC_zf_pos.le
            rw [div_le_div_iff₀ (by positivity) hn_pos]
            have : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn_ge1 (by decide)
            nlinarith [this]
      _ = C_zf / (n : ℝ) := by ring
  -- Step 4: Triangle inequality on `TermA + TermB - TermC - H_S`!
  set E_tar : ℝ := (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)
  have hnorm_bound :
      |(N : ℝ) * (countIrredGeneralClass K A₀ B₀ S f₀ m : ℝ) / (Fintype.card K : ℝ) ^ m -
        localSieveFactor K S| ≤ C_norm * E_tar := by
    rw [havg_fold, hTermB_split]
    have hident :
        TermA + (S_pr + S_rm_phys - S_un + S_zf) - TermC - localSieveFactor K S =
        (TermA - localSieveFactor K S) - TermC + S_pr + S_zf - S_un + (S_rm_phys - S_ph) + S_ph := by ring
    rw [hident]
    have htri :
        |(TermA - localSieveFactor K S) - TermC + S_pr + S_zf - S_un + (S_rm_phys - S_ph) + S_ph| ≤
        |TermA - localSieveFactor K S| + |TermC| + |S_pr| + |S_zf| + |S_un| + |S_rm_phys - S_ph| + |S_ph| := by
      have h1 := abs_add_le ((TermA - localSieveFactor K S) - TermC + S_pr + S_zf - S_un + (S_rm_phys - S_ph)) S_ph
      have h2 := abs_add_le ((TermA - localSieveFactor K S) - TermC + S_pr + S_zf - S_un) (S_rm_phys - S_ph)
      have h3 := abs_sub ((TermA - localSieveFactor K S) - TermC + S_pr + S_zf) S_un
      have h4 := abs_add_le ((TermA - localSieveFactor K S) - TermC + S_pr) S_zf
      have h5 := abs_add_le ((TermA - localSieveFactor K S) - TermC) S_pr
      have h6 := abs_sub (TermA - localSieveFactor K S) TermC
      linarith
    -- Compare every piece against `E_tar = (log n)^3 / n^(1/3)`!
    have hZ_inv : 1 / ((Z : ℝ) + 1) ≤ (2 * 10 ^ 7 : ℝ) / (n : ℝ) := by
      have hnat : m ≤ 10 ^ 7 * (Z + 1) := by unfold Z innerZ; omega
      have hnat2 : n ≤ 2 * 10 ^ 7 * (Z + 1) := by omega
      have hreal : (n : ℝ) ≤ (2 * 10 ^ 7 : ℝ) * ((Z : ℝ) + 1) := by exact_mod_cast hnat2
      rw [div_le_div_iff₀ (by positivity) hn_pos]; linarith
    have hW_div_n : (W : ℝ) / (n : ℝ) ≤ 100 * Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have hprod : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
        rw [← Real.rpow_add hn_pos]; norm_num
      rw [div_le_div_iff₀ hn_pos hn13_pos]
      have : 100 * Real.log (n : ℝ) * (n : ℝ) =
          100 * (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
        calc
          100 * Real.log (n : ℝ) * (n : ℝ)
              = 100 * Real.log (n : ℝ) * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by rw [hprod]
          _ = _ := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right hWup hn13_pos.le
    have h1_div_n : 1 / (n : ℝ) ≤ E_tar := by
      dsimp only [E_tar]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      have hlog3 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 3 := one_le_pow₀ hlogn_ge1
      rw [div_le_div_iff₀ hn_pos hn13_pos]
      calc 1 * (n : ℝ) ^ ((1 : ℝ) / 3) ≤ 1 * (n : ℝ) := by linarith
        _ ≤ (Real.log (n : ℝ)) ^ 3 * (n : ℝ) := mul_le_mul_of_nonneg_right hlog3 hn_pos.le
    have hlog_div_n13 : Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) ≤ E_tar := by
      dsimp only [E_tar]
      refine div_le_div_of_nonneg_right ?_ hn13_pos.le
      conv_lhs => rw [← pow_one (Real.log (n : ℝ))]
      exact pow_le_pow_right₀ hlogn_ge1 (by decide)
    have hlog3_div_n : (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ≤ E_tar := by
      dsimp only [E_tar]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      have h1 : (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) := by
        calc (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
          _ = (n : ℝ) := Real.rpow_one _
      exact div_le_div_of_nonneg_left (by positivity) hn13_pos h1
    have hp1 : (C_main + C_so + C_pref + C_zf) / (n : ℝ) ≤ (C_main + C_so + C_pref + C_zf) * E_tar := by
      rw [show (C_main + C_so + C_pref + C_zf) / (n : ℝ) = (C_main + C_so + C_pref + C_zf) * (1 / (n : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left h1_div_n
        (add_nonneg (add_nonneg (add_nonneg hC_main.le hC_so.le) hC_pref.le) hC_zf_pos.le)
    have hp2 : C_unif * ((D_max + Kstar : ℕ) : ℝ) / ((Z : ℝ) + 1) ≤
        C_unif * (2 * 10 ^ 7 : ℝ) * 400 * E_tar := by
      have hDK_le : ((D_max + Kstar : ℕ) : ℝ) ≤ 4 * (W : ℝ) := by
        have : D_max + Kstar ≤ 4 * W := by omega
        exact_mod_cast this
      calc
        C_unif * ((D_max + Kstar : ℕ) : ℝ) / ((Z : ℝ) + 1)
            = C_unif * ((D_max + Kstar : ℕ) : ℝ) * (1 / ((Z : ℝ) + 1)) := by ring
        _ ≤ C_unif * (4 * (W : ℝ)) * ((2 * 10 ^ 7 : ℝ) / (n : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hDK_le hC_unif.le) hZ_inv (by positivity) (by positivity)
        _ = C_unif * (2 * 10 ^ 7 : ℝ) * 4 * ((W : ℝ) / (n : ℝ)) := by ring
        _ ≤ C_unif * (2 * 10 ^ 7 : ℝ) * 4 * (100 * Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left hW_div_n (by positivity)
        _ = C_unif * (2 * 10 ^ 7 : ℝ) * 400 * (Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ ≤ C_unif * (2 * 10 ^ 7 : ℝ) * 400 * E_tar := mul_le_mul_of_nonneg_left hlog_div_n13 (by positivity)
    have hp3 :
        2 * (16 * Real.exp 4 * ((c_ceil : ℝ) + (Kstar : ℝ)) * (Kstar : ℝ) ^ 2 / ((Z : ℝ) + 1)) ≤
        32 * Real.exp 4 * (2 * 10 ^ 7 : ℝ) * ((c_ceil : ℝ) + 101) * (101 : ℝ) ^ 2 * E_tar := by
      have hlogm_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log hm_pos (by exact_mod_cast (show m ≤ n by omega))
      have hKn : (Kstar : ℝ) ≤ 101 * Real.log (n : ℝ) :=
        hKup.trans (mul_le_mul_of_nonneg_left hlogm_le (by norm_num))
      have hK2 : (Kstar : ℝ) ^ 2 ≤ (101 : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hKn 2; rwa [mul_pow] at h1
      have hcK : (c_ceil : ℝ) + (Kstar : ℝ) ≤ ((c_ceil : ℝ) + 101) * Real.log (n : ℝ) := by
        have h1 : (c_ceil : ℝ) ≤ (c_ceil : ℝ) * Real.log (n : ℝ) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) hlogn_ge1
        linarith
      have hprod3 : ((c_ceil : ℝ) + (Kstar : ℝ)) * (Kstar : ℝ) ^ 2 ≤
          ((c_ceil : ℝ) + 101) * (101 : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by
        have h1 := mul_le_mul hcK hK2 (sq_nonneg _) (by positivity)
        refine h1.trans (le_of_eq ?_); ring
      calc
        2 * (16 * Real.exp 4 * ((c_ceil : ℝ) + (Kstar : ℝ)) * (Kstar : ℝ) ^ 2 / ((Z : ℝ) + 1))
            = 32 * Real.exp 4 * (((c_ceil : ℝ) + (Kstar : ℝ)) * (Kstar : ℝ) ^ 2) * (1 / ((Z : ℝ) + 1)) := by ring
        _ ≤ 32 * Real.exp 4 * (((c_ceil : ℝ) + 101) * (101 : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3) *
              ((2 * 10 ^ 7 : ℝ) / (n : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hprod3 (by positivity)) hZ_inv (by positivity) (by positivity)
        _ = 32 * Real.exp 4 * (2 * 10 ^ 7 : ℝ) * ((c_ceil : ℝ) + 101) * (101 : ℝ) ^ 2 *
              ((Real.log (n : ℝ)) ^ 3 / (n : ℝ)) := by ring
        _ ≤ 32 * Real.exp 4 * (2 * 10 ^ 7 : ℝ) * ((c_ceil : ℝ) + 101) * (101 : ℝ) ^ 2 * E_tar :=
              mul_le_mul_of_nonneg_left hlog3_div_n (by positivity)
    have hp4 : C_phys * (W : ℝ) * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ) ≤ C_phys * 100 * 4 * E_tar := by
      have hlogW_le : 1 + Real.log (W : ℝ) ≤ 2 * Real.log (n : ℝ) := by
        have hWn : (W : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show W ≤ n by omega)
        linarith [Real.log_le_log hW_pos hWn]
      have hlogW_sq : (1 + Real.log (W : ℝ)) ^ 2 ≤ 4 * (Real.log (n : ℝ)) ^ 2 := by
        have hnn : 0 ≤ 1 + Real.log (W : ℝ) := by linarith [Real.log_nonneg (by exact_mod_cast hW1 : (1 : ℝ) ≤ (W : ℝ))]
        have h1 := pow_le_pow_left₀ hnn hlogW_le 2
        have h2 : (2 * Real.log (n : ℝ)) ^ 2 = 4 * (Real.log (n : ℝ)) ^ 2 := by ring
        linarith
      calc
        C_phys * (W : ℝ) * (1 + Real.log (W : ℝ)) ^ 2 / (n : ℝ)
            = C_phys * ((W : ℝ) / (n : ℝ)) * (1 + Real.log (W : ℝ)) ^ 2 := by ring
        _ ≤ C_phys * (100 * Real.log (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) * (4 * (Real.log (n : ℝ)) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hW_div_n hC_phys.le) hlogW_sq (sq_nonneg _) (by positivity)
        _ = C_phys * 100 * 4 * E_tar := by dsimp only [E_tar]; ring
    have hsum_4 : C_main / (n : ℝ) + C_so / (n : ℝ) + C_pref / (n : ℝ) + C_zf / (n : ℝ) =
        (C_main + C_so + C_pref + C_zf) / (n : ℝ) := by ring
    have hgoal_eq :
        (C_main + C_so + C_pref + C_zf) * E_tar +
        C_unif * (2 * 10 ^ 7 : ℝ) * 400 * E_tar +
        32 * Real.exp 4 * (2 * 10 ^ 7 : ℝ) * ((c_ceil : ℝ) + 101) * (101 : ℝ) ^ 2 * E_tar +
        C_phys * 100 * 4 * E_tar = C_norm * E_tar := by dsimp only [C_norm]; ring
    linarith [htri, hB_main, hB_so, hB_pref, hB_zf, hB_unif, hB_ext, hB_nonpos, hB_phys,
      hp1, hp2, hp3, hp4, hsum_4, hgoal_eq]
  -- Rescale by `q^m / N`!
  have hscale_pos : 0 < (Fintype.card K : ℝ) ^ m / (N : ℝ) := by positivity
  have hrew_scale :
      (countIrredGeneralClass K A₀ B₀ S f₀ m : ℝ) -
        localSieveFactor K S * ((Fintype.card K : ℝ) ^ m / (N : ℝ)) =
      ((Fintype.card K : ℝ) ^ m / (N : ℝ)) *
        ((N : ℝ) * (countIrredGeneralClass K A₀ B₀ S f₀ m : ℝ) / (Fintype.card K : ℝ) ^ m -
          localSieveFactor K S) := by
    field_simp [(pow_pos hq_pos m).ne', hN_pos.ne']
  rw [hrew_scale, abs_mul, abs_of_pos hscale_pos]
  calc
    ((Fintype.card K : ℝ) ^ m / (N : ℝ)) *
        |(N : ℝ) * (countIrredGeneralClass K A₀ B₀ S f₀ m : ℝ) / (Fintype.card K : ℝ) ^ m -
          localSieveFactor K S|
        ≤ ((Fintype.card K : ℝ) ^ m / (N : ℝ)) * (C_norm * E_tar) :=
          mul_le_mul_of_nonneg_left hnorm_bound hscale_pos.le
    _ = (C_norm / localSieveFactor K S) *
          (localSieveFactor K S * ((Fintype.card K : ℝ) ^ m / (N : ℝ))) * E_tar := by
          field_simp [hHS_pos.ne']

/-! ### Exact Boundary-Class Partition of `polyBox K γ n` and Full Bateman–Horn Theorem -/

/-- Canonical representative `classRep γ n J S top r` in `polyBox K γ n` with top `J`
coefficients `top ∈ lowDegPoly K J` and residue `r ∈ lowDegPoly K S.natDegree` modulo `S`. -/
def classRep (γ : K) (n J : ℕ) (S top r : K[X]) : K[X] :=
  (C γ * X ^ n + X ^ (n - J) * top) + (r - (C γ * X ^ n + X ^ (n - J) * top) % S)

omit [CharP K 2] in
lemma classRep_mem_polyBox {γ : K} {n J : ℕ} {S top r : K[X]}
    (hSmon : S.Monic) (hSJ : S.natDegree + J ≤ n)
    (htop : top ∈ lowDegPoly K J) (hr : r ∈ lowDegPoly K S.natDegree) :
    classRep γ n J S top r ∈ polyBox K γ n := by
  unfold classRep
  rw [mem_polyBox_iff_sub]
  have h1 : X ^ (n - J) * top ∈ lowDegPoly K n := by
    rw [mem_lowDegPoly] at htop ⊢
    by_cases ht0 : top = 0
    · simp [ht0]
    · have htlt : top.natDegree < J := (natDegree_lt_iff_degree_lt ht0).mpr htop
      rw [degree_mul, degree_X_pow, degree_eq_natDegree ht0]
      exact_mod_cast (show (n - J) + top.natDegree < n by omega)
  have h2 : r - (C γ * X ^ n + X ^ (n - J) * top) % S ∈ lowDegPoly K n := by
    rw [mem_lowDegPoly] at hr ⊢
    have hmod : ((C γ * X ^ n + X ^ (n - J) * top) % S).degree < (S.natDegree : WithBot ℕ) := by
      rw [← degree_eq_natDegree hSmon.ne_zero]; exact Polynomial.degree_mod_lt _ hSmon.ne_zero
    exact ((degree_sub_le _ _).trans_lt (max_lt hr hmod)).trans_le (by exact_mod_cast (show S.natDegree ≤ n by omega))
  have heq : (C γ * X ^ n + X ^ (n - J) * top) + (r - (C γ * X ^ n + X ^ (n - J) * top) % S) - C γ * X ^ n =
      X ^ (n - J) * top + (r - (C γ * X ^ n + X ^ (n - J) * top) % S) := by ring
  rw [heq]
  exact lowDegPoly_add h1 h2

omit [CharP K 2] in
lemma classRep_mod_S {γ : K} {n J : ℕ} {S top r : K[X]}
    (hSmon : S.Monic) (hr : r ∈ lowDegPoly K S.natDegree) :
    classRep γ n J S top r % S = r := by
  unfold classRep
  set B := C γ * X ^ n + X ^ (n - J) * top
  have hdvd : S ∣ (B + (r - B % S) - r) := by
    rw [show B + (r - B % S) - r = B - B % S by ring]
    refine ⟨B / S, ?_⟩
    exact (eq_sub_of_add_eq (EuclideanDomain.div_add_mod B S)).symm
  have hmod_eq := dvd_sub_iff_mod_eq.mp hdvd
  have hr_lt : r.degree < S.degree := by
    rw [degree_eq_natDegree hSmon.ne_zero]; exact mem_lowDegPoly.mp hr
  rwa [Polynomial.mod_eq_self_iff hSmon.ne_zero |>.mpr hr_lt] at hmod_eq

omit [CharP K 2] in
lemma classRep_add_mul_coeff_ge {γ : K} {n J m : ℕ} {S top r T : K[X]}
    (hSmon : S.Monic) (hSmJ : S.natDegree + J + m = n)
    (hr : r ∈ lowDegPoly K S.natDegree) (hT : T ∈ lowDegPoly K m)
    {i : ℕ} (hi : n - J ≤ i) :
    (classRep γ n J S top r + S * T).coeff i = (C γ * X ^ n + X ^ (n - J) * top).coeff i := by
  unfold classRep
  set B := C γ * X ^ n + X ^ (n - J) * top
  have hlow : ((r - B % S) + S * T).degree < ((n - J : ℕ) : WithBot ℕ) := by
    have hr' : r.degree < ((n - J : ℕ) : WithBot ℕ) :=
      (mem_lowDegPoly.mp hr).trans_le (by exact_mod_cast (show S.natDegree ≤ n - J by omega))
    have hmod' : (B % S).degree < ((n - J : ℕ) : WithBot ℕ) := by
      have h1 := Polynomial.degree_mod_lt B hSmon.ne_zero
      rw [degree_eq_natDegree hSmon.ne_zero] at h1
      exact h1.trans_le (by exact_mod_cast (show S.natDegree ≤ n - J by omega))
    have hST' : (S * T).degree < ((n - J : ℕ) : WithBot ℕ) := by
      by_cases hT0 : T = 0
      · simp [hT0]
      · have hTlt : T.natDegree < m := (natDegree_lt_iff_degree_lt hT0).mpr (mem_lowDegPoly.mp hT)
        rw [degree_mul, degree_eq_natDegree hSmon.ne_zero, degree_eq_natDegree hT0]
        exact_mod_cast (show S.natDegree + T.natDegree < n - J by omega)
    exact (degree_add_le _ _).trans_lt (max_lt ((degree_sub_le _ _).trans_lt (max_lt hr' hmod')) hST')
  have hzero : ((r - B % S) + S * T).coeff i = 0 :=
    (degree_lt_iff_coeff_zero _ _).mp hlow i hi
  rw [show B + (r - B % S) + S * T = B + ((r - B % S) + S * T) by ring, coeff_add, hzero, add_zero]

omit [CharP K 2] in
/-- Exact partition of `polyBox K γ n` into `q ^ J * q ^ S.natDegree` disjoint boundary classes
`polyClass K S (classRep γ n J S top r) m` (`m = n - S.natDegree - J`). -/
theorem polyBox_partition_biUnion {γ : K} {n J : ℕ} {S : K[X]}
    (hSmon : S.Monic) (hSJ : S.natDegree + J ≤ n) :
    let m := n - S.natDegree - J
    let idx := lowDegPoly K J ×ˢ lowDegPoly K S.natDegree
    ((idx : Set (K[X] × K[X])).PairwiseDisjoint (fun tr => polyClass K S (classRep γ n J S tr.1 tr.2) m)) ∧
    idx.biUnion (fun tr => polyClass K S (classRep γ n J S tr.1 tr.2) m) = polyBox K γ n := by
  intro m idx
  have hSmJ : S.natDegree + J + m = n := by omega
  have hdisj : (idx : Set (K[X] × K[X])).PairwiseDisjoint
      (fun tr => polyClass K S (classRep γ n J S tr.1 tr.2) m) := by
    intro tr₁ htr₁ tr₂ htr₂ hne
    rw [Finset.mem_coe] at htr₁ htr₂
    obtain ⟨htop₁, hr₁⟩ := Finset.mem_product.mp htr₁
    obtain ⟨htop₂, hr₂⟩ := Finset.mem_product.mp htr₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro F hF₁ hF₂
    obtain ⟨T₁, hT₁, hEq₁⟩ := Finset.mem_image.mp hF₁
    obtain ⟨T₂, hT₂, hEq₂⟩ := Finset.mem_image.mp hF₂
    have hEq : classRep γ n J S tr₁.1 tr₁.2 + S * T₁ = classRep γ n J S tr₂.1 tr₂.2 + S * T₂ :=
      hEq₁.trans hEq₂.symm
    have hreq : tr₁.2 = tr₂.2 := by
      have hmod := congrArg (· % S) hEq
      have hms : ∀ P T : K[X], (P + S * T) % S = P % S := fun P T =>
        (dvd_sub_iff_mod_eq.mp ⟨T, by ring⟩)
      rw [hms, hms, classRep_mod_S hSmon hr₁, classRep_mod_S hSmon hr₂] at hmod
      exact hmod
    have htopeq : tr₁.1 = tr₂.1 := by
      ext k
      by_cases hk : k < J
      · have hci := congrArg (fun P => P.coeff (k + (n - J))) hEq
        rw [classRep_add_mul_coeff_ge hSmon hSmJ hr₁ hT₁ (by omega),
            classRep_add_mul_coeff_ge hSmon hSmJ hr₂ hT₂ (by omega)] at hci
        simp only [coeff_add, coeff_X_pow_mul] at hci
        exact add_left_cancel hci
      · have h1 := (degree_lt_iff_coeff_zero _ _).mp (mem_lowDegPoly.mp htop₁) k (by omega)
        have h2 := (degree_lt_iff_coeff_zero _ _).mp (mem_lowDegPoly.mp htop₂) k (by omega)
        rw [h1, h2]
    exact hne (Prod.ext htopeq hreq)
  refine ⟨hdisj, ?_⟩
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro F hF
    obtain ⟨tr, htr, hFcls⟩ := Finset.mem_biUnion.mp hF
    obtain ⟨htop, hr⟩ := Finset.mem_product.mp htr
    exact polyClass_subset_polyBox hSmon (classRep_mem_polyBox hSmon hSJ htop hr) (by omega) hFcls
  · rw [Finset.card_biUnion hdisj, card_polyBox]
    have hconst : ∀ tr ∈ idx, (polyClass K S (classRep γ n J S tr.1 tr.2) m).card = Fintype.card K ^ m :=
      fun _ _ => card_polyClass hSmon.ne_zero m
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    dsimp only [idx]
    rw [Finset.card_product, card_lowDegPoly, card_lowDegPoly, ← pow_add, ← pow_add,
      show J + S.natDegree + m = n by omega]

omit [Fintype K] [CharP K 2] in
/-- For `2 * n + A₀.natDegree > max B₀.natDegree S.natDegree`, every irreducible value
`A₀ * F ^ 2 + B₀` (`F ∈ polyBox K γ n`) is automatically coprime to `S`. -/
lemma irred_isCoprime_S_of_deg_gt [Fintype K] {A₀ B₀ S F : K[X]}
    (hA₀ : A₀ ≠ 0) (hSmon : S.Monic) {γ : K} (hγ : γ ≠ 0) {n : ℕ}
    (hdegB : B₀.natDegree < 2 * n + A₀.natDegree)
    (hdegS : S.natDegree < 2 * n + A₀.natDegree)
    (hF : F ∈ polyBox K γ n) (hirr : Irreducible (A₀ * F ^ 2 + B₀)) :
    IsCoprime (A₀ * F ^ 2 + B₀) S := by
  rw [isCoprime_iff_forall_primes_not_dvd hSmon.ne_zero]
  intro P hPS hPY
  obtain ⟨hPi, _, hPdvdS⟩ := (CP20.Divisor.mem_primes hSmon.ne_zero).mp hPS
  obtain ⟨Q, hQ⟩ := hPY
  rcases hirr.isUnit_or_isUnit hQ with hPunit | hQunit
  · exact hPi.not_isUnit hPunit
  · have hYdeg := (generalQuad_props hA₀ hγ hdegB hF).1
    have hPdeg_eq : (A₀ * F ^ 2 + B₀).natDegree = P.natDegree := by
      rw [hQ, natDegree_mul hPi.ne_zero hQunit.ne_zero, natDegree_eq_zero_of_isUnit hQunit, add_zero]
    have hPleS : P.natDegree ≤ S.natDegree := natDegree_le_of_dvd hPdvdS hSmon.ne_zero
    omega

/-- **Main Theorem (`q4_general_asymptotic_of_hyps`, `CP20-Q4 §10` full Bateman–Horn asymptotic)**:
For any fixed characteristic-2 finite field `K`, coprime `A₀, B₀ ∈ K[X]` (`A₀ ≠ 0`, `B₀/A₀` non-square
via `hOuter.wronskian_ne_zero`), monic bad modulus `S` containing all primes of `A₀ * W₀`,
and any `γ ≠ 0`, conditional only on `GeneralOuterHyp K A₀ B₀ S` and `GeneralCorrelationHyp K A₀ B₀ S`,
there exists `C > 0` such that for all `n ≥ 2`:
```
| countIrredGeneralQuad K A₀ B₀ γ n - (q^n / (2n + deg A₀)) * bhSingularFactor K A₀ |
  ≤ C * ((q^n / (2n + deg A₀)) * bhSingularFactor K A₀) * ((log n)^3 / n^(1/3)).
``` -/
theorem q4_general_asymptotic_of_hyps
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ S : K[X]) (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀)
    (hSmon : S.Monic) (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    (hOuter : GeneralOuterHyp K A₀ B₀ S) (hCorr : GeneralCorrelationHyp K A₀ B₀ S)
    (γ : K) (hγ : γ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |((countIrredGeneralQuad K A₀ B₀ γ n : ℝ) -
          ((Fintype.card K : ℝ) ^ n / ((2 * n + A₀.natDegree : ℝ))) * bhSingularFactor K A₀)| ≤
        C * (((Fintype.card K : ℝ) ^ n / ((2 * n + A₀.natDegree : ℝ))) * bhSingularFactor K A₀) *
          ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) := by
  have hW₀ : wronskian A₀ B₀ ≠ 0 := hOuter.wronskian_ne_zero
  obtain ⟨J, C_out, hCout, c_out, hcout, N_out, hdecay⟩ := hOuter.outer_decay
  obtain ⟨C_cls, hC_cls, N_cls, hcls⟩ :=
    q4_general_class_asymptotic K A₀ B₀ S hA₀ hW₀ hSmon hS_bad J hCout hcout hdecay hCorr
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hbh_pos : 0 < bhSingularFactor K A₀ := bhSingularFactor_pos hA₀
  have hbh_eq := admissibleDensity_mul_localSieveFactor_eq_bh hA₀ hW₀ hSmon hS_bad
  have hadm_card := card_admissible_residues_eq (K := K) (A₀ := A₀) (B₀ := B₀) (S := S) hcop hSmon
  set N_big : ℕ := max N_cls (max (B₀.natDegree + S.natDegree + 2) (S.natDegree + J + 2))
  -- Prove the bound for all `n ≥ N_big` by summing `hcls` over all admissible boundary classes!
  have hbig : ∀ n : ℕ, N_big ≤ n →
      |((countIrredGeneralQuad K A₀ B₀ γ n : ℝ) -
          ((Fintype.card K : ℝ) ^ n / ((2 * n + A₀.natDegree : ℝ))) * bhSingularFactor K A₀)| ≤
        C_cls * (((Fintype.card K : ℝ) ^ n / ((2 * n + A₀.natDegree : ℝ))) * bhSingularFactor K A₀) *
          ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) := by
    intro n hn
    have hn_cls : N_cls ≤ n := le_trans (le_max_left _ _) hn
    have hdegB : B₀.natDegree < 2 * n + A₀.natDegree := by
      have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn; omega
    have hdegS : S.natDegree < 2 * n + A₀.natDegree := by
      have := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn; omega
    have hSJ : S.natDegree + J ≤ n := by
      have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn; omega
    set m := n - S.natDegree - J
    set N := 2 * n + A₀.natDegree
    have hSmJ : S.natDegree + J + m = n := by omega
    obtain ⟨hdisj, hbiU⟩ := polyBox_partition_biUnion (K := K) (γ := γ) (n := n) (J := J) hSmon hSJ
    set admRes := (lowDegPoly K S.natDegree).filter (fun r => IsCoprime (A₀ * r ^ 2 + B₀) S)
    set admIdx := lowDegPoly K J ×ˢ admRes
    -- Every irreducible `F ∈ polyBox K γ n` belongs to a unique admissible class `tr ∈ admIdx`!
    have hcount_eq :
        countIrredGeneralQuad K A₀ B₀ γ n =
        ∑ tr ∈ admIdx, countIrredGeneralClass K A₀ B₀ S (classRep γ n J S tr.1 tr.2) m := by
      unfold countIrredGeneralQuad countIrredGeneralClass
      rw [← hbiU, Finset.filter_biUnion, Finset.card_biUnion]
      · symm
        refine Finset.sum_subset (Finset.product_subset_product subset_rfl (Finset.filter_subset _ _)) ?_
        intro tr htr hnot
        obtain ⟨htop, hr⟩ := Finset.mem_product.mp htr
        have hnot_cop : ¬ IsCoprime (A₀ * tr.2 ^ 2 + B₀) S := fun hc =>
          hnot (Finset.mem_product.mpr ⟨htop, Finset.mem_filter.mpr ⟨hr, hc⟩⟩)
        refine Finset.card_eq_zero.mpr ?_
        ext F; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hFcls hirr
        have hFbox := polyClass_subset_polyBox hSmon (classRep_mem_polyBox hSmon hSJ htop hr) (by omega) hFcls
        have hFcop := irred_isCoprime_S_of_deg_gt hA₀ hSmon hγ hdegB hdegS hFbox hirr
        obtain ⟨T_c, _, rfl⟩ := Finset.mem_image.mp hFcls
        -- `classRep γ n J S tr.1 tr.2 + S * T_c ≡ tr.2 (mod S)`!
        have hmod : (classRep γ n J S tr.1 tr.2 + S * T_c) % S = tr.2 := by
          have h1 : (classRep γ n J S tr.1 tr.2 + S * T_c) % S = (classRep γ n J S tr.1 tr.2) % S :=
            dvd_sub_iff_mod_eq.mp ⟨T_c, by ring⟩
          rw [h1, classRep_mod_S hSmon hr]
        obtain ⟨Q, hQ⟩ : S ∣ (classRep γ n J S tr.1 tr.2 + S * T_c - tr.2) := by
          refine dvd_sub_iff_mod_eq.mpr ?_
          rw [hmod]
          have hrlt : tr.2.degree < S.degree := by
            rw [degree_eq_natDegree hSmon.ne_zero]; exact mem_lowDegPoly.mp hr
          exact (Polynomial.mod_eq_self_iff hSmon.ne_zero |>.mpr hrlt).symm
        have hYeq : classRep γ n J S tr.1 tr.2 + S * T_c = tr.2 + S * Q := by linear_combination hQ
        rw [hYeq] at hFcop
        -- If `IsCoprime (A₀ * (tr.2 + S * Q)^2 + B₀) S`, then `IsCoprime (A₀ * tr.2^2 + B₀) S`!
        apply hnot_cop
        obtain ⟨a, b, hab⟩ := hFcop
        refine ⟨a, b + a * (A₀ * (2 * tr.2 * Q + S * Q ^ 2)), ?_⟩
        linear_combination hab
      · intro tr₁ htr₁ tr₂ htr₂ hne
        exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj htr₁ htr₂ hne)
    -- Compute the sum of class main terms over `admIdx`!
    have hadm_card_r : (admIdx.card : ℝ) = (Fintype.card K : ℝ) ^ (J + S.natDegree) * admissibleDensity K A₀ S := by
      dsimp only [admIdx, admRes]
      rw [Finset.card_product, card_lowDegPoly, Nat.cast_mul, Nat.cast_pow, pow_add, mul_assoc]
      congr 1
      have h1 := congrArg (· * (Fintype.card K : ℝ) ^ S.natDegree) hadm_card
      rw [div_mul_cancel₀ _ (pow_pos hq_pos _).ne'] at h1
      linarith
    have hN_cast : (2 * (n : ℝ) + (A₀.natDegree : ℝ)) = (N : ℝ) := by dsimp only [N]; push_cast; ring
    have hmain_sum :
        ∑ _tr ∈ admIdx, (localSieveFactor K S * ((Fintype.card K : ℝ) ^ m / (N : ℝ))) =
          ((Fintype.card K : ℝ) ^ n / ((2 * n + A₀.natDegree : ℝ))) * bhSingularFactor K A₀ := by
      rw [Finset.sum_const, nsmul_eq_mul, hadm_card_r, ← hbh_eq, hN_cast]
      have hpow : (Fintype.card K : ℝ) ^ (J + S.natDegree) * (Fintype.card K : ℝ) ^ m =
          (Fintype.card K : ℝ) ^ n := by rw [← pow_add]; congr 1; omega
      calc
        (Fintype.card K : ℝ) ^ (J + S.natDegree) * admissibleDensity K A₀ S *
            (localSieveFactor K S * ((Fintype.card K : ℝ) ^ m / (N : ℝ)))
            = ((Fintype.card K : ℝ) ^ (J + S.natDegree) * (Fintype.card K : ℝ) ^ m) / (N : ℝ) *
                (admissibleDensity K A₀ S * localSieveFactor K S) := by ring
        _ = ((Fintype.card K : ℝ) ^ n / (N : ℝ)) * (admissibleDensity K A₀ S * localSieveFactor K S) := by
              rw [hpow]
    -- Apply `hcls` to every admissible class `tr ∈ admIdx` and sum!
    rw [hcount_eq, Nat.cast_sum, ← hmain_sum, ← Finset.sum_sub_distrib]
    have hterm_cls : ∀ tr ∈ admIdx,
        |((countIrredGeneralClass K A₀ B₀ S (classRep γ n J S tr.1 tr.2) m : ℝ) -
            localSieveFactor K S * ((Fintype.card K : ℝ) ^ m / (N : ℝ)))| ≤
          C_cls * (localSieveFactor K S * ((Fintype.card K : ℝ) ^ m / (N : ℝ))) *
            ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) := by
      intro tr htr
      obtain ⟨htop, hradm⟩ := Finset.mem_product.mp htr
      obtain ⟨hr, hrcop⟩ := Finset.mem_filter.mp hradm
      have hf₀_box := classRep_mem_polyBox (γ := γ) hSmon hSJ htop hr
      have hf₀_adm : IsCoprime (A₀ * (classRep γ n J S tr.1 tr.2) ^ 2 + B₀) S := by
        obtain ⟨Q, hQ⟩ : S ∣ (classRep γ n J S tr.1 tr.2 - tr.2) := by
          refine dvd_sub_iff_mod_eq.mpr ?_
          rw [classRep_mod_S hSmon hr]
          have hrlt : tr.2.degree < S.degree := by
            rw [degree_eq_natDegree hSmon.ne_zero]; exact mem_lowDegPoly.mp hr
          exact (Polynomial.mod_eq_self_iff hSmon.ne_zero |>.mpr hrlt).symm
        have heq : classRep γ n J S tr.1 tr.2 = tr.2 + S * Q := by linear_combination hQ
        rw [heq]
        exact isCoprime_quad_of_mem_polyClass hrcop
      exact hcls n hn_cls γ hγ (classRep γ n J S tr.1 tr.2) hf₀_box hf₀_adm
    calc
      |∑ tr ∈ admIdx, _| ≤ ∑ tr ∈ admIdx, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _tr ∈ admIdx, (C_cls * (localSieveFactor K S * ((Fintype.card K : ℝ) ^ m / (N : ℝ))) *
            ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3))) := Finset.sum_le_sum hterm_cls
      _ = C_cls * (∑ _tr ∈ admIdx, (localSieveFactor K S * ((Fintype.card K : ℝ) ^ m / (N : ℝ)))) *
            ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) := by
            rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  -- Absorb finitely many small `n ∈ Ico 2 N_big` into `max C_cls C_small`!
  let rhsBase : ℕ → ℝ := fun n =>
    (((Fintype.card K : ℝ) ^ n / ((2 * n + A₀.natDegree : ℝ))) * bhSingularFactor K A₀) *
      ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3))
  let C_small : ℝ := 1 + ∑ k ∈ Finset.Ico 2 N_big,
    |((countIrredGeneralQuad K A₀ B₀ γ k : ℝ) -
        ((Fintype.card K : ℝ) ^ k / ((2 * k + A₀.natDegree : ℝ))) * bhSingularFactor K A₀)| / rhsBase k
  have hrhs_pos : ∀ k : ℕ, 2 ≤ k → 0 < rhsBase k := by
    intro k hk
    dsimp only [rhsBase]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    have hden_pos : (0 : ℝ) < 2 * (k : ℝ) + (A₀.natDegree : ℝ) := by positivity
    positivity
  refine ⟨max C_cls C_small, lt_of_lt_of_le hC_cls (le_max_left _ _), fun n hn2 => ?_⟩
  by_cases hge : N_big ≤ n
  · exact (hbig n hge).trans (by
      have h1 : C_cls * rhsBase n ≤ max C_cls C_small * rhsBase n :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (hrhs_pos n hn2).le
      dsimp only [rhsBase] at h1
      linarith)
  · have hmem : n ∈ Finset.Ico 2 N_big := Finset.mem_Ico.mpr ⟨hn2, by omega⟩
    have hsingle :
        |((countIrredGeneralQuad K A₀ B₀ γ n : ℝ) -
            ((Fintype.card K : ℝ) ^ n / ((2 * n + A₀.natDegree : ℝ))) * bhSingularFactor K A₀)| / rhsBase n ≤
        C_small := by
      have hle := Finset.single_le_sum (f := fun k =>
        |((countIrredGeneralQuad K A₀ B₀ γ k : ℝ) -
            ((Fintype.card K : ℝ) ^ k / ((2 * k + A₀.natDegree : ℝ))) * bhSingularFactor K A₀)| / rhsBase k)
        (fun k hk => div_nonneg (abs_nonneg _) (hrhs_pos k (Finset.mem_Ico.mp hk).1).le) hmem
      dsimp only [C_small]; linarith
    have hmul := (div_le_iff₀ (hrhs_pos n hn2)).mp (hsingle.trans (le_max_right C_cls C_small))
    dsimp only [rhsBase] at hmul
    linarith

/-- **Qualitative Corollary (`q4_general_exists_irreducible_eventually_of_hyps`)**:
For every sufficiently large degree `n`, there exists `F ∈ K[X]` of degree `n` with leading
coefficient `γ` such that `A₀ * F ^ 2 + B₀` is irreducible in `K[X]`. -/
theorem q4_general_exists_irreducible_eventually_of_hyps
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ S : K[X]) (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀)
    (hSmon : S.Monic) (hS_bad : ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ S)
    (hOuter : GeneralOuterHyp K A₀ B₀ S) (hCorr : GeneralCorrelationHyp K A₀ B₀ S)
    (γ : K) (hγ : γ ≠ 0) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ F : K[X], F.natDegree = n ∧ F.leadingCoeff = γ ∧ Irreducible (A₀ * F ^ 2 + B₀) := by
  obtain ⟨C, hCpos, hbound⟩ :=
    q4_general_asymptotic_of_hyps K A₀ B₀ S hA₀ hcop hSmon hS_bad hOuter hCorr γ hγ
  set N₀ : ℕ := max 2 (Nat.ceil ((3456 * C) ^ 12) + 1)
  refine ⟨N₀, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hbh_pos : 0 < bhSingularFactor K A₀ := bhSingularFactor_pos hA₀
  have hmain_pos : (0 : ℝ) < ((Fintype.card K : ℝ) ^ n / ((2 * n + A₀.natDegree : ℝ))) * bhSingularFactor K A₀ := by
    positivity
  have hlog_le : Real.log (n : ℝ) ≤ 12 * (n : ℝ) ^ ((1 : ℝ) / 12) := by
    have h1 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 12)) ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 12))]
    rw [Real.log_rpow hn_pos] at h1; linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hpow12_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hn_pos _
  have hpow3_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have hratio_le : C * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ 1 / 2 := by
    have hcube : (Real.log (n : ℝ)) ^ 3 ≤ (12 * (n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 :=
      pow_le_pow_left₀ hlog_nn hlog_le 3
    have hrpow_id : ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3) =
        1 / (n : ℝ) ^ ((1 : ℝ) / 12) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 12)) 3, ← Real.rpow_mul hn_pos.le,
        div_eq_div_iff hpow3_pos.ne' hpow12_pos.ne', one_mul, ← Real.rpow_add hn_pos]
      congr 1; norm_num
    have hfrac : (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3) ≤ 1728 / (n : ℝ) ^ ((1 : ℝ) / 12) := by
      calc (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)
          ≤ (12 * (n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3) :=
            div_le_div_of_nonneg_right hcube hpow3_pos.le
        _ = 1728 * (((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = 1728 * (1 / (n : ℝ) ^ ((1 : ℝ) / 12)) := by rw [hrpow_id]
        _ = 1728 / (n : ℝ) ^ ((1 : ℝ) / 12) := by ring
    have hn_big : (3456 * C) ^ 12 ≤ (n : ℝ) := by
      have hnat : Nat.ceil ((3456 * C) ^ 12) ≤ n := by have := le_trans (le_max_right 2 _) hn; omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
    have hn12_big : 3456 * C ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := by
      have hpos3456 : (0 : ℝ) ≤ 3456 * C := by positivity
      have h1 := Real.rpow_le_rpow (pow_nonneg hpos3456 12) hn_big (by norm_num : (0 : ℝ) ≤ 1 / 12)
      rw [← Real.rpow_natCast (3456 * C) 12, ← Real.rpow_mul hpos3456] at h1
      simpa using h1
    have hfinal : C * (1728 / (n : ℝ) ^ ((1 : ℝ) / 12)) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hpow12_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hfrac hCpos.le) hfinal
  have herr := hbound n hn2
  have hcount_pos : (0 : ℝ) < (countIrredGeneralQuad K A₀ B₀ γ n : ℝ) := by
    set M := ((Fintype.card K : ℝ) ^ n / ((2 * n + A₀.natDegree : ℝ))) * bhSingularFactor K A₀
    have hlow : M - C * M * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) ≤
        (countIrredGeneralQuad K A₀ B₀ γ n : ℝ) := by linarith [(abs_le.mp herr).1]
    have hmul : C * M * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) =
        M * (C * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3))) := by ring
    have hhalf : (1 / 2 : ℝ) * M ≤ M - C * M * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) := by
      rw [hmul]; nlinarith [hmain_pos]
    linarith
  have hcard_pos : 0 < countIrredGeneralQuad K A₀ B₀ γ n := by
    by_contra h0
    have hzero : countIrredGeneralQuad K A₀ B₀ γ n = 0 := by omega
    rw [hzero] at hcount_pos; norm_num at hcount_pos
  unfold countIrredGeneralQuad at hcard_pos
  obtain ⟨F, hFmem⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter, mem_polyBox hγ] at hFmem
  exact ⟨F, hFmem.1.1, hFmem.1.2, hFmem.2⟩

end GeneralStepF

end BHQ4

-- Axiom verification: only the standard 3 axioms (`propext`, `Classical.choice`, `Quot.sound`)
#print axioms BHQ4.symmetric_folding_pointwise_real
#print axioms BHQ4.general_pointwise_folding_split
#print axioms BHQ4.admissibleDensity_mul_localSieveFactor_eq_bh
#print axioms BHQ4.card_admissible_residues_eq
#print axioms BHQ4.card_sqfMultiplesCoprime_approx
#print axioms BHQ4.gen_prefix_error_bound_eq17
#print axioms BHQ4.gen_two_color_sieve_bound_eq20
#print axioms BHQ4.gen_uniform_term_bound
#print axioms BHQ4.gen_nonpos_extension_bound
#print axioms BHQ4.genExtendedPhysSum_avg_bound
#print axioms BHQ4.q4_general_class_asymptotic
#print axioms BHQ4.q4_general_asymptotic_of_hyps
#print axioms BHQ4.q4_general_exists_irreducible_eventually_of_hyps
