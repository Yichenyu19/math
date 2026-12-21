import BHQ4.OuterBound
import BHQ4.GeneralSignLaw
import BHQ4.GeneralQuadratic
import CP20.Monics

/-!
# Outer-Range Möbius Exponential Decay for General Inseparable Quadratics `Y = A₀ F² + B₀`

This module generalizes `BHQ4/OuterBound.lean` (`CP20-Q4 §5B`, eqs. (10)–(15)) from `F² + X`
to an arbitrary general inseparable quadratic `Y = A₀ * F ^ 2 + B₀` over a fixed finite field `K`
of characteristic two (`A₀ ≠ 0`, `IsCoprime A₀ B₀`, `B₀ / A₀` not a square), in Lean,
zero warnings, and only the three standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Key Architecture

1. **Weighted-denominator higher-order differencing engine (`WeightedPhiHighDiff`)**:
   - Using the exact truncation-free sign law `GeneralSignLaw.mobius_general_quad_exact`,
     the phase on an admissible congruence class modulo `V₁²` is
     `Φ_W(P) = resInf (P * W) (X * P'^3)` with fixed constant denominator factor `W = V₁²`
     of even degree `2 * dV` and linear shift `P(F) = M₀ * F + U₁`.
   - Generalizing `OuterBound.resInf_phi_expansion`, `diffOp_phi_eq_critical`,
     `mobius_high_diff_residue`, and `inner_sum_psi_V0_eq_zero` to arbitrary nonzero `W`
     of even degree `2 * dV` shifts the critical total depth from `2 * n_P - 1` to
     `R₀ = 2 * (n_P - dV) - 1 = 2 * n_eff - 1`, allowing direct reuse of
     `OuterBound.oddDepthInterval`, `oddDepthBlocks`, `oddDepthInterval_card_lower`,
     `outerK`, `outerL0`, and `outerK_props`.
2. **Bad modulus `badModQuad` and admissible classes (`BadModAndAdmissible`)**:
   - Canonical decomposition `A₀ = A₁ * E²`, `M₀ = A₁ * E`, `A₁ * B₀ = U₁² + X * V₁²`,
     and `badModQuad A₀ B₀ := M₀ * V₁²` (sharing the exact same irreducible factors as
     `A₀ * wronskian A₀ B₀`).
   - Exact cardinality `card_congrClass` for arbitrary nonzero moduli `M` with `deg M ≤ n`,
     and equivalence `IsCoprime (A₀ * F² + B₀) (badModQuad A₀ B₀) ↔ IsCoprime (M₀ * F + U₁) V₁`.
   - Admissible congruence class `admissibleClass K A₀ B₀ γ n S R₀`.
3. **Long congruence-class Möbius decay (`GeneralCongruenceDecay`)**:
   - Exact bijection `F ↦ M₀ * F + U₁` reducing `congrClass K γ n M_cong G₀` to
     `congrClass K (M₀.lc * γ) (n + deg M₀) (monicPart (M₀ * M_cong)) (M₀ * G₀ + U₁)`.
   - `general_congruence_mobius_bound_explicit` (universal constant `c = 1 / 20`) and
     `general_congruence_mobius_bound`.
4. **Outer-range short-divisor coefficient decay (`GeneralOuterCoeffDecay`)**:
   - Class-averaged short-divisor sum `generalOuterCoeffAtDeg` and `generalOuterCoeff`
     on a fixed admissible boundary class `f₀ mod S` (`badModQuad A₀ B₀ ∣ S`).
   - Exact CRT decomposition via `GeneralQuadratic.dvd_quad_iff_dvd_sub_quadRootMod`,
     yielding `general_outer_coeff_at_deg_bound` and `general_outer_coeff_bound`.
-/

noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid

namespace BHQ4

/-! ### Section 1: Weighted-Denominator Higher-Order Differencing Engine -/

section WeightedPhiHighDiff

variable {K : Type} [Field K] [CharP K 2]

/-- Denominator-free polynomial expansion of `resInf ((G + Y) * W) (X * ((G + Y)')^3)`
for any fixed nonzero polynomial `W : K[X]`, when `Y` satisfies the shared logarithmic-derivative
relation `Q_M * Y' = P_M * Y` and `deg Y < n = deg G`. -/
theorem resInf_phiW_expansion [Fintype K] {γ : K} (hγ : γ ≠ 0) {n m : ℕ}
    {M W G Y : K[X]} (hM : M.Monic) (hW : W ≠ 0) (hG : G ∈ polyBox K γ n)
    (hYdeg : Y ∈ lowDegPoly K n)
    (hYrel : X * M * Y.derivative =
      (X * M.derivative + (((n - M.natDegree - 1) % 2 : ℕ) : K[X]) * M) * Y) :
    let Q_M : K[X] := X * M
    let P_M : K[X] := X * M.derivative + (((n - M.natDegree - 1) % 2 : ℕ) : K[X]) * M
    let U : K[X] := Q_M * G.derivative + P_M * G
    resInf ((G + Y) * W) (X * (G + Y).derivative ^ 3) =
      (∑ r ∈ Finset.range (m + 1),
        resInf (Q_M ^ 3 * G ^ (m + 1) * W) (X * U ^ 3 * G ^ (m - r) * Y ^ r)) +
      resInf (Q_M ^ 3 * G ^ (m + 1) * (G + Y) * W) (X * U ^ 3 * Y ^ (m + 1)) +
      resInf (Q_M ^ 3 * W)
        (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2)) := by
  intro Q_M P_M U
  have hG0 : G ≠ 0 := ne_zero_of_mem_polyBox hγ hG
  have hF_mem : G + Y ∈ polyBox K γ n := by
    rw [mem_polyBox_iff_sub] at hG ⊢
    rw [show G + Y - C γ * X ^ n = (G - C γ * X ^ n) + Y by ring]
    exact lowDegPoly_add hG hYdeg
  have hF0 : G + Y ≠ 0 := ne_zero_of_mem_polyBox hγ hF_mem
  have hQM0 : Q_M ≠ 0 := mul_ne_zero X_ne_zero hM.ne_zero
  have hQM30 : Q_M ^ 3 ≠ 0 := pow_ne_zero 3 hQM0
  have hGm0 : G ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hG0
  have hQF' : Q_M * (G + Y).derivative = U + P_M * (G + Y) := by
    rw [derivative_add, mul_add, hYrel]
    have hcancel : P_M * G + P_M * G = 0 := CharTwo.add_self_eq_zero _
    calc
      Q_M * G.derivative + P_M * Y
          = Q_M * G.derivative + P_M * Y + (P_M * G + P_M * G) := by rw [hcancel, add_zero]
      _ = (Q_M * G.derivative + P_M * G) + P_M * (G + Y) := by ring
  have hcube : Q_M ^ 3 * (X * (G + Y).derivative ^ 3) =
      X * U ^ 3 + (G + Y) * (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2)) := by
    have h3_gen : ∀ a b : K[X], (a + b) ^ 3 = a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by
      intro a b
      have h3eq : (3 : K[X]) = 1 := by
        have hcast : (3 : K[X]) = ((3 : ℕ) : K[X]) := by norm_num
        rw [hcast, CharTwo.natCast_eq_mod]
        norm_num
      calc
        (a + b) ^ 3 = a ^ 3 + (3 : K[X]) * (a ^ 2 * b) + (3 : K[X]) * (a * b ^ 2) + b ^ 3 := by ring
        _ = a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by rw [h3eq, one_mul, one_mul]
    have hmul3 : Q_M ^ 3 * (X * (G + Y).derivative ^ 3) = X * (Q_M * (G + Y).derivative) ^ 3 := by
      generalize (G + Y).derivative = dF
      ring
    rw [hmul3, hQF', h3_gen U (P_M * (G + Y))]
    generalize G + Y = F
    generalize U = u
    generalize P_M = p
    ring
  -- Step 1: multiply numerator & denominator by `Q_M^3` and split off the `(G + Y)`-multiple.
  have hstep1 : resInf ((G + Y) * W) (X * (G + Y).derivative ^ 3) =
      resInf (Q_M ^ 3 * (G + Y) * W) (X * U ^ 3) +
      resInf (Q_M ^ 3 * W)
        (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2)) := by
    have hFW : (G + Y) * W ≠ 0 := mul_ne_zero hF0 hW
    have hden1 : Q_M ^ 3 * ((G + Y) * W) = Q_M ^ 3 * (G + Y) * W := by ring
    rw [← resInf_mul_cancel hFW hQM30, hden1, hcube,
      resInf_add (mul_ne_zero (mul_ne_zero hQM30 hF0) hW)]
    have hsecond : resInf (Q_M ^ 3 * (G + Y) * W)
        ((G + Y) * (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2))) =
        resInf (Q_M ^ 3 * W)
          (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2)) := by
      rw [show Q_M ^ 3 * (G + Y) * W = (G + Y) * (Q_M ^ 3 * W) by ring,
        resInf_mul_cancel (mul_ne_zero hQM30 hW) hF0]
    rw [hsecond]
  -- Step 2: expand `resInf (Q_M^3 * (G + Y) * W) (X * U^3)` via `char2_geom_poly_id`.
  have hstep2 : resInf (Q_M ^ 3 * (G + Y) * W) (X * U ^ 3) =
      (∑ r ∈ Finset.range (m + 1),
        resInf (Q_M ^ 3 * G ^ (m + 1) * W) (X * U ^ 3 * G ^ (m - r) * Y ^ r)) +
      resInf (Q_M ^ 3 * G ^ (m + 1) * (G + Y) * W) (X * U ^ 3 * Y ^ (m + 1)) := by
    have hD1 : Q_M ^ 3 * (G + Y) * W ≠ 0 := mul_ne_zero (mul_ne_zero hQM30 hF0) hW
    have hD2 : Q_M ^ 3 * G ^ (m + 1) * W ≠ 0 := mul_ne_zero (mul_ne_zero hQM30 hGm0) hW
    rw [← resInf_mul_cancel hD1 hGm0]
    have hden : G ^ (m + 1) * (Q_M ^ 3 * (G + Y) * W) = Q_M ^ 3 * G ^ (m + 1) * (G + Y) * W := by
      ring
    have hnum : G ^ (m + 1) * (X * U ^ 3) =
        (G + Y) * (∑ r ∈ Finset.range (m + 1), X * U ^ 3 * G ^ (m - r) * Y ^ r) +
          X * U ^ 3 * Y ^ (m + 1) := by
      have hgeom := char2_geom_poly_id G Y m
      calc
        G ^ (m + 1) * (X * U ^ 3)
            = ((G + Y) * (∑ r ∈ Finset.range (m + 1), G ^ (m - r) * Y ^ r) + Y ^ (m + 1)) *
                (X * U ^ 3) := by rw [← hgeom]
        _ = (G + Y) * ((X * U ^ 3) * ∑ r ∈ Finset.range (m + 1), G ^ (m - r) * Y ^ r) +
              X * U ^ 3 * Y ^ (m + 1) := by ring
        _ = (G + Y) * (∑ r ∈ Finset.range (m + 1), X * U ^ 3 * G ^ (m - r) * Y ^ r) +
              X * U ^ 3 * Y ^ (m + 1) := by
                rw [Finset.mul_sum]
                have hsum_eq : (∑ r ∈ Finset.range (m + 1), X * U ^ 3 * (G ^ (m - r) * Y ^ r)) =
                    ∑ r ∈ Finset.range (m + 1), X * U ^ 3 * G ^ (m - r) * Y ^ r :=
                  Finset.sum_congr rfl fun r _ => by ring
                rw [hsum_eq]
    have hden_ne : Q_M ^ 3 * G ^ (m + 1) * (G + Y) * W ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hQM30 hGm0) hF0) hW
    rw [hden, hnum, resInf_add hden_ne]
    have hfirst : resInf (Q_M ^ 3 * G ^ (m + 1) * (G + Y) * W)
        ((G + Y) * ∑ r ∈ Finset.range (m + 1), X * U ^ 3 * G ^ (m - r) * Y ^ r) =
        ∑ r ∈ Finset.range (m + 1),
          resInf (Q_M ^ 3 * G ^ (m + 1) * W) (X * U ^ 3 * G ^ (m - r) * Y ^ r) := by
      rw [show Q_M ^ 3 * G ^ (m + 1) * (G + Y) * W = (G + Y) * (Q_M ^ 3 * G ^ (m + 1) * W) by ring,
        resInf_mul_cancel hD2 hF0, resInf_sum hD2]
    rw [hfirst]
  rw [hstep1, hstep2]

/-- Critical permanent reduction of the `k`-fold differenced weighted residue
`Φ_W(F) = resInf (F * W) (X * F'^3)` for a fixed nonzero polynomial `W`. -/
theorem diffOp_phiW_eq_critical [Fintype K] {γ : K} (hγ : γ ≠ 0) {n k : ℕ} (hk : 2 ≤ k)
    {M W G : K[X]} (hM : M.Monic) (hMn : M.natDegree < n) (hW : W ≠ 0)
    (hG : G ∈ polyBox K γ n)
    (B : Fin k → Finset ℕ)
    (hB : ∀ i, ∀ s ∈ B i,
      s % 2 = 1 ∧ s ≤ n - M.natDegree ∧ 2 * n - 1 - W.natDegree < 2 ^ k * s)
    (H : Fin k → K[X]) (hH : ∀ i, H i ∈ oddDepthSpan K M n (B i)) :
    let Q_M : K[X] := X * M
    let P_M : K[X] := X * M.derivative + (((n - M.natDegree - 1) % 2 : ℕ) : K[X]) * M
    let U : K[X] := Q_M * G.derivative + P_M * G
    diffOp k (fun F => resInf (F * W) (X * F.derivative ^ 3)) G H =
      ∑ π : Equiv.Perm (Fin k),
        resInf (Q_M ^ 3 * G ^ (2 ^ k) * W)
          (X * U ^ 3 * ∏ i : Fin k, (H (π i)) ^ (2 ^ (i : ℕ))) := by
  intro Q_M P_M U
  set m : ℕ := 2 ^ k - 1 with hm_def
  have hm_succ : m + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
  set B_all : Finset ℕ := Finset.univ.biUnion B
  have hB_all : ∀ s ∈ B_all,
      s % 2 = 1 ∧ s ≤ n - M.natDegree ∧ 2 * n - 1 - W.natDegree < 2 ^ k * s := by
    intro s hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨i, _, hsi⟩ := hs
    exact hB i s hsi
  have hB_all_ge1 : ∀ s ∈ B_all, 1 ≤ s ∧ s ≤ n - M.natDegree := by
    intro s hs
    have h := hB_all s hs
    exact ⟨by omega, h.2.1⟩
  have hH_all : ∀ i : Fin k, H i ∈ oddDepthSpan K M n B_all := by
    intro i
    obtain ⟨c, hc⟩ := mem_oddDepthSpan_iff.mp (hH i)
    rw [mem_oddDepthSpan_iff]
    let c' : ℕ → K := fun s => if hs : s ∈ B i then c ⟨s, hs⟩ else 0
    refine ⟨fun s => c' s.1, ?_⟩
    rw [hc]
    have hsub : B i ⊆ B_all := fun s hs => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hs⟩
    have h1 : ∑ s : ↥(B i), C (c s) * oddDepthBasis M n s.1 =
        ∑ s ∈ B i, C (c' s) * oddDepthBasis M n s := by
      rw [← Finset.sum_coe_sort (B i) (fun s => C (c' s) * oddDepthBasis M n s)]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp [c', s.2]
    have h2 : ∑ s : ↥B_all, C (c' s.1) * oddDepthBasis M n s.1 =
        ∑ s ∈ B_all, C (c' s) * oddDepthBasis M n s :=
      Finset.sum_coe_sort B_all (fun s => C (c' s) * oddDepthBasis M n s)
    rw [h1, h2]
    refine Finset.sum_subset hsub fun s _ hsnot => ?_
    simp [c', hsnot]
  have hYI_mem : ∀ I : Finset (Fin k), (∑ i ∈ I, H i) ∈ oddDepthSpan K M n B_all := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact zero_mem_oddDepthSpan M n B_all
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact add_mem_oddDepthSpan (hH_all a) ih
  have hG0 : G ≠ 0 := ne_zero_of_mem_polyBox hγ hG
  have hGdeg : G.natDegree = n := ((mem_polyBox hγ).mp hG).1
  have hQM0 : Q_M ≠ 0 := mul_ne_zero X_ne_zero hM.ne_zero
  have hQM30 : Q_M ^ 3 ≠ 0 := pow_ne_zero 3 hQM0
  have hQM3W0 : Q_M ^ 3 * W ≠ 0 := mul_ne_zero hQM30 hW
  have hQM_deg : Q_M.natDegree = M.natDegree + 1 := by
    dsimp only [Q_M]
    rw [natDegree_mul X_ne_zero hM.ne_zero, natDegree_X, add_comm]
  have hU_props := U_natDegree_and_leadingCoeff hγ hM hMn hG
  have hUdeg : U.natDegree = n + M.natDegree := hU_props.1
  have hD_ne : Q_M ^ 3 * G ^ (m + 1) * W ≠ 0 :=
    mul_ne_zero (mul_ne_zero hQM30 (pow_ne_zero _ hG0)) hW
  -- Expand each summand `I ⊆ Fin k` and kill the tail `r = m + 1`.
  have hterm_eq : ∀ I : Finset (Fin k),
      let Y := ∑ i ∈ I, H i
      resInf ((G + Y) * W) (X * (G + Y).derivative ^ 3) =
        (∑ r ∈ Finset.range (m + 1),
          resInf (Q_M ^ 3 * G ^ (m + 1) * W) (X * U ^ 3 * G ^ (m - r) * Y ^ r)) +
        resInf (Q_M ^ 3 * W)
          (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2)) := by
    intro I
    dsimp only
    set Y := ∑ i ∈ I, H i
    have hYspan : Y ∈ oddDepthSpan K M n B_all := hYI_mem I
    have hYlow : Y ∈ lowDegPoly K n :=
      mem_lowDegPoly_of_mem_oddDepthSpan hM hMn.le hB_all_ge1 hYspan
    have hYrel : Q_M * Y.derivative = P_M * Y :=
      deriv_rel_of_mem_oddDepthSpan (fun s hs => ⟨(hB_all s hs).1, (hB_all s hs).2.1⟩) hYspan
    rw [resInf_phiW_expansion (m := m) hγ hM hW hG hYlow hYrel]
    have hGY_mem : G + Y ∈ polyBox K γ n := by
      rw [mem_polyBox_iff_sub] at hG ⊢
      rw [show G + Y - C γ * X ^ n = (G - C γ * X ^ n) + Y by ring]
      exact lowDegPoly_add hG hYlow
    have hGY0 : G + Y ≠ 0 := ne_zero_of_mem_polyBox hγ hGY_mem
    have hGYdeg : (G + Y).natDegree = n := ((mem_polyBox hγ).mp hGY_mem).1
    have htail : resInf (Q_M ^ 3 * G ^ (m + 1) * (G + Y) * W) (X * U ^ 3 * Y ^ (m + 1)) = 0 := by
      have hden_ne : Q_M ^ 3 * G ^ (m + 1) * (G + Y) * W ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero hQM30 (pow_ne_zero _ hG0)) hGY0) hW
      refine resInf_eq_zero_of_natDegree_add_one_lt hden_ne ?_
      by_cases hY0 : Y = 0
      · left
        rw [hY0, zero_pow (Nat.succ_ne_zero m), mul_zero]
      · right
        obtain ⟨s, hsB, hYdeg_eq⟩ := exists_mem_natDegree_of_mem_oddDepthSpan hM hMn.le
          (fun s hs => (hB_all s hs).2.1) hYspan hY0
        have hs_cond := hB_all s hsB
        have hden_deg : (Q_M ^ 3 * G ^ (m + 1) * (G + Y) * W).natDegree =
            3 * (M.natDegree + 1) + (m + 1) * n + n + W.natDegree := by
          rw [natDegree_mul (mul_ne_zero (mul_ne_zero hQM30 (pow_ne_zero _ hG0)) hGY0) hW,
            natDegree_mul (mul_ne_zero hQM30 (pow_ne_zero _ hG0)) hGY0,
            natDegree_mul hQM30 (pow_ne_zero _ hG0),
            natDegree_pow, natDegree_pow, hQM_deg, hGdeg, hGYdeg]
        have hnum_deg : (X * U ^ 3 * Y ^ (m + 1)).natDegree ≤
            1 + 3 * (n + M.natDegree) + (m + 1) * (n - s) := by
          calc
            (X * U ^ 3 * Y ^ (m + 1)).natDegree
                ≤ (X * U ^ 3).natDegree + (Y ^ (m + 1)).natDegree := natDegree_mul_le
            _ ≤ (X.natDegree + (U ^ 3).natDegree) + (m + 1) * Y.natDegree :=
                  Nat.add_le_add natDegree_mul_le natDegree_pow_le
            _ ≤ (1 + 3 * U.natDegree) + (m + 1) * (n - s) := by
                  rw [natDegree_X, hYdeg_eq]
                  exact Nat.add_le_add (Nat.add_le_add_left natDegree_pow_le 1) le_rfl
            _ = 1 + 3 * (n + M.natDegree) + (m + 1) * (n - s) := by rw [hUdeg]
        have hs_le_n : s ≤ n := by omega
        have hmul_sub : (m + 1) * (n - s) + (m + 1) * s = (m + 1) * n := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hs_le_n]
        rw [hm_succ] at hden_deg hnum_deg hmul_sub ⊢
        rw [hden_deg]
        omega
    rw [htail, add_zero]
  have hdiff_split :
      diffOp k (fun F => resInf (F * W) (X * F.derivative ^ 3)) G H =
        (∑ r ∈ Finset.range (m + 1),
          diffOp k (fun Y =>
            resInf (Q_M ^ 3 * G ^ (m + 1) * W) (X * U ^ 3 * G ^ (m - r) * Y ^ r)) 0 H) +
        diffOp k (fun Y =>
          resInf (Q_M ^ 3 * W)
            (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2))) 0 H := by
    have h1 : diffOp k (fun F => resInf (F * W) (X * F.derivative ^ 3)) G H =
        diffOp k (fun Y =>
          (∑ r ∈ Finset.range (m + 1),
            resInf (Q_M ^ 3 * G ^ (m + 1) * W) (X * U ^ 3 * G ^ (m - r) * Y ^ r)) +
          resInf (Q_M ^ 3 * W)
            (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2))) 0 H := by
      unfold diffOp
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [zero_add]
      exact hterm_eq I
    rw [h1, diffOp_add, diffOp_finset_sum]
  rw [hdiff_split]
  -- Quadratic/lower polynomial term vanishes under `diffOp k` (`k ≥ 2`).
  have hquad_zero :
      diffOp k (fun Y =>
        resInf (Q_M ^ 3 * W)
          (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2))) 0 H = 0 := by
    have hdecomp : ∀ Y : K[X],
        resInf (Q_M ^ 3 * W)
          (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2)) =
          resInf (Q_M ^ 3 * W) (X * (U ^ 2 * P_M + U * P_M ^ 2 * G + P_M ^ 3 * G ^ 2)) +
            (resInf (Q_M ^ 3 * W) (X * U * P_M ^ 2 * Y) +
              resInf (Q_M ^ 3 * W) (X * P_M ^ 3 * Y ^ 2)) := by
      intro Y
      rw [CharTwo.add_sq G Y]
      have hpoly : X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G ^ 2 + Y ^ 2)) =
          X * (U ^ 2 * P_M + U * P_M ^ 2 * G + P_M ^ 3 * G ^ 2) +
            (X * U * P_M ^ 2 * Y + X * P_M ^ 3 * Y ^ 2) := by ring
      rw [hpoly, resInf_add hQM3W0, resInf_add hQM3W0]
    simp_rw [hdecomp]
    rw [diffOp_add, diffOp_add]
    have h0 : diffOp k (fun _ : K[X] =>
        resInf (Q_M ^ 3 * W) (X * (U ^ 2 * P_M + U * P_M ^ 2 * G + P_M ^ 3 * G ^ 2))) 0 H = 0 :=
      diffOp_const_eq_zero (by omega) _ 0 H
    have h1 : diffOp k (fun Y : K[X] => resInf (Q_M ^ 3 * W) (X * U * P_M ^ 2 * Y)) 0 H = 0 :=
      diffOp_additive_eq_zero hk _
        (fun a b => by rw [mul_add, resInf_add hQM3W0])
        (by rw [mul_zero, resInf_zero]) 0 H
    have h2 : diffOp k (fun Y : K[X] => resInf (Q_M ^ 3 * W) (X * P_M ^ 3 * Y ^ 2)) 0 H = 0 :=
      diffOp_additive_eq_zero hk _
        (fun a b => by rw [CharTwo.add_sq, mul_add, resInf_add hQM3W0])
        (by rw [zero_pow (by decide), mul_zero, resInf_zero]) 0 H
    rw [h0, h1, h2, add_zero, add_zero]
  rw [hquad_zero, add_zero]
  -- Split `range (m + 1)` into `r < m` (killed by popcount) and `r = m` (critical permanent).
  rw [Finset.sum_range_succ]
  have hlt_zero : ∑ r ∈ Finset.range m,
      diffOp k (fun Y =>
        resInf (Q_M ^ 3 * G ^ (m + 1) * W) (X * U ^ 3 * G ^ (m - r) * Y ^ r)) 0 H = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrm : r < 2 ^ k - 1 := Finset.mem_range.mp hr
    rw [diffOp_resInf_mul k hD_ne (X * U ^ 3 * G ^ (m - r)) (fun Y => Y ^ r) 0 H,
      char2_pow_diff_eq_zero_of_lt_two_pow_sub_one hrm 0 H, mul_zero, resInf_zero]
  rw [hlt_zero, zero_add, Nat.sub_self, pow_zero, mul_one,
    diffOp_resInf_mul k hD_ne (X * U ^ 3) (fun Y => Y ^ m) 0 H,
    hm_def, char2_pow_diff_critical k 0 H, Finset.mul_sum, resInf_sum hD_ne]
  simp only [hm_succ]

/-- Exact nonzero `K`-linear functional along `H_0 = C x * X_{s_0}` for the weighted phase
`Φ_W(F) = resInf (F * W) (X * F'^3)`. -/
theorem mobius_high_diff_residue_W [Fintype K] {γ : K} (hγ : γ ≠ 0) {n k : ℕ} (hk : 1 ≤ k)
    {M W G : K[X]} (hM : M.Monic) (hMn : M.natDegree < n) (hW : W ≠ 0)
    (hWn : W.natDegree ≤ 2 * n - 1) (hG : G ∈ polyBox K γ n)
    (B' : Fin k → Finset ℕ)
    (hB' : ∀ i, ∀ s ∈ B' i,
      s % 2 = 1 ∧ s ≤ n - M.natDegree ∧ 2 * n - 1 - W.natDegree < 2 ^ (k + 1) * s)
    (H' : Fin k → K[X]) (hH' : ∀ i, H' i ∈ oddDepthSpan K M n (B' i)) (hH'nz : ∀ i, H' i ≠ 0)
    (s : Fin (k + 1) → ℕ)
    (hs_deg : ∀ i : Fin k, (H' i).natDegree = n - s i.succ)
    (hs_dec : ∀ i j : Fin (k + 1), i < j → s j < s i)
    (hs0_props : s 0 % 2 = 1 ∧ s 0 ≤ n - M.natDegree ∧ 2 * n - 1 - W.natDegree < 2 ^ (k + 1) * s 0)
    (hs_eq12 : ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * s i = 2 * n - 1 - W.natDegree) :
    let c : K := γ ^ 3 * (γ ^ (2 ^ (k + 1)) * W.leadingCoeff)⁻¹ *
      ∏ i : Fin k, (H' i).leadingCoeff ^ (2 ^ (i.val + 1))
    c ≠ 0 ∧ ∀ x : K,
      diffOp (k + 1) (fun F => resInf (F * W) (X * F.derivative ^ 3)) G
        (Fin.cons (C x * oddDepthBasis M n (s 0)) H') = c * x := by
  intro c
  have hWlc : W.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hW
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    refine mul_ne_zero
      (mul_ne_zero (pow_ne_zero 3 hγ) (inv_ne_zero (mul_ne_zero (pow_ne_zero _ hγ) hWlc))) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (leadingCoeff_ne_zero.mpr (hH'nz i))
  refine ⟨hc_ne, fun x => ?_⟩
  let B : Fin (k + 1) → Finset ℕ := Fin.cons {s 0} B'
  let H : Fin (k + 1) → K[X] := Fin.cons (C x * oddDepthBasis M n (s 0)) H'
  have hB : ∀ i, ∀ t ∈ B i,
      t % 2 = 1 ∧ t ≤ n - M.natDegree ∧ 2 * n - 1 - W.natDegree < 2 ^ (k + 1) * t := by
    intro i t ht
    refine Fin.cases ?_ (fun j => ?_) i ht
    · intro h0
      simp only [B, Fin.cons_zero, Finset.mem_singleton] at h0
      subst h0
      exact hs0_props
    · intro hj
      simp only [B, Fin.cons_succ] at hj
      exact hB' j t hj
  have hH : ∀ i, H i ∈ oddDepthSpan K M n (B i) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [H, B, Fin.cons_zero]
      exact C_mul_oddDepthBasis_mem_oddDepthSpan (Finset.mem_singleton_self (s 0)) x
    · simp only [H, B, Fin.cons_succ]
      exact hH' j
  rw [diffOp_phiW_eq_critical hγ (by omega : 2 ≤ k + 1) hM hMn hW hG B hB H hH]
  set Q_M : K[X] := X * M
  set P_M : K[X] := X * M.derivative + (((n - M.natDegree - 1) % 2 : ℕ) : K[X]) * M
  set U : K[X] := Q_M * G.derivative + P_M * G
  have hG0 : G ≠ 0 := ne_zero_of_mem_polyBox hγ hG
  have hGdeg : G.natDegree = n := ((mem_polyBox hγ).mp hG).1
  have hGlc : G.leadingCoeff = γ := ((mem_polyBox hγ).mp hG).2
  have hQM0 : Q_M ≠ 0 := mul_ne_zero X_ne_zero hM.ne_zero
  have hQM_monic : Q_M.Monic := monic_X.mul hM
  have hQM_deg : Q_M.natDegree = M.natDegree + 1 := by
    dsimp only [Q_M]
    rw [natDegree_mul X_ne_zero hM.ne_zero, natDegree_X, add_comm]
  have hU_props := U_natDegree_and_leadingCoeff hγ hM hMn hG
  have hUdeg : U.natDegree = n + M.natDegree := hU_props.1
  have hUlc : U.leadingCoeff = γ := hU_props.2
  have hU0 : U ≠ 0 := by
    intro h0; rw [h0, leadingCoeff_zero] at hUlc; exact hγ hUlc.symm
  have hD0 : Q_M ^ 3 * G ^ (2 ^ (k + 1)) * W ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hQM0) (pow_ne_zero _ hG0)) hW
  by_cases hx : x = 0
  · subst hx
    rw [mul_zero]
    refine Finset.sum_eq_zero fun π _ => ?_
    have hprod0 : ∏ i : Fin (k + 1), (H (π i)) ^ (2 ^ (i : ℕ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (π.symm 0)) ?_
      rw [π.apply_symm_apply]
      simp [H, zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]
    rw [hprod0, mul_zero, resInf_zero]
  · have hH_nz : ∀ j : Fin (k + 1), H j ≠ 0 := by
      intro j
      refine Fin.cases ?_ (fun i => hH'nz i) j
      simp only [H, Fin.cons_zero]
      exact mul_ne_zero (C_ne_zero.mpr hx) (oddDepthBasis_ne_zero hM n (s 0))
    have hH_deg : ∀ j : Fin (k + 1), (H j).natDegree = n - s j := by
      intro j
      refine Fin.cases ?_ (fun i => hs_deg i) j
      simp only [H, Fin.cons_zero]
      rw [natDegree_C_mul hx, oddDepthBasis_natDegree hM hMn.le hs0_props.2.1]
    have hs_le_n : ∀ j : Fin (k + 1), s j ≤ n := by
      intro j
      refine Fin.cases (by omega : s 0 ≤ n) (fun i => ?_) j
      have h0 : s i.succ < s 0 := hs_dec 0 i.succ (Fin.succ_pos i)
      omega
    have hD_deg : (Q_M ^ 3 * G ^ (2 ^ (k + 1)) * W).natDegree =
        3 * (M.natDegree + 1) + 2 ^ (k + 1) * n + W.natDegree := by
      rw [natDegree_mul (mul_ne_zero (pow_ne_zero 3 hQM0) (pow_ne_zero _ hG0)) hW,
        natDegree_mul (pow_ne_zero 3 hQM0) (pow_ne_zero _ hG0),
        natDegree_pow, natDegree_pow, hQM_deg, hGdeg]
    have hD_lc : (Q_M ^ 3 * G ^ (2 ^ (k + 1)) * W).leadingCoeff =
        γ ^ (2 ^ (k + 1)) * W.leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_pow,
        hQM_monic.leadingCoeff, one_pow, one_mul, hGlc]
    have hsum_two_pow : ∑ i : Fin (k + 1), 2 ^ (i : ℕ) = 2 ^ (k + 1) - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) (k + 1)]
      exact sum_two_pow_range (k + 1)
    have hnum_nz : ∀ π : Equiv.Perm (Fin (k + 1)),
        X * U ^ 3 * ∏ i : Fin (k + 1), (H (π i)) ^ (2 ^ (i : ℕ)) ≠ 0 := by
      intro π
      refine mul_ne_zero (mul_ne_zero X_ne_zero (pow_ne_zero 3 hU0)) ?_
      exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hH_nz (π i))
    have hnum_deg : ∀ π : Equiv.Perm (Fin (k + 1)),
        (X * U ^ 3 * ∏ i : Fin (k + 1), (H (π i)) ^ (2 ^ (i : ℕ))).natDegree +
            ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * s (π i) =
          1 + 3 * (n + M.natDegree) + (2 ^ (k + 1) - 1) * n := by
      intro π
      have hprod_deg :
          (∏ i : Fin (k + 1), (H (π i)) ^ (2 ^ (i : ℕ))).natDegree =
            ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * (n - s (π i)) := by
        rw [natDegree_prod _ _ (fun i _ => pow_ne_zero _ (hH_nz (π i)))]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [natDegree_pow, hH_deg (π i)]
      rw [natDegree_mul (mul_ne_zero X_ne_zero (pow_ne_zero 3 hU0))
            (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hH_nz (π i))),
        natDegree_mul X_ne_zero (pow_ne_zero 3 hU0), natDegree_X, natDegree_pow, hUdeg,
        hprod_deg, add_assoc, ← Finset.sum_add_distrib]
      congr 1
      have hsub_add : ∀ i : Fin (k + 1),
          2 ^ (i : ℕ) * (n - s (π i)) + 2 ^ (i : ℕ) * s (π i) = 2 ^ (i : ℕ) * n := by
        intro i
        rw [← Nat.mul_add, Nat.sub_add_cancel (hs_le_n (π i))]
      simp_rw [hsub_add, ← Finset.sum_mul, hsum_two_pow]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (k + 1)))]
    · have hdeg1 :
          (X * U ^ 3 *
            ∏ i : Fin (k + 1), (H ((1 : Equiv.Perm (Fin (k + 1))) i)) ^ (2 ^ (i : ℕ))).natDegree + 1 =
            (Q_M ^ 3 * G ^ (2 ^ (k + 1)) * W).natDegree := by
        have h1 := hnum_deg 1
        simp only [Equiv.Perm.coe_one, id_eq] at h1 ⊢
        rw [hs_eq12] at h1
        rw [hD_deg]
        have hpow_ge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        have hmul : (2 ^ (k + 1) - 1) * n + n = 2 ^ (k + 1) * n := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel hpow_ge]
        omega
      rw [resInf_of_natDegree_add_one_eq hD0 (hnum_nz 1) hdeg1, hD_lc]
      simp only [Equiv.Perm.coe_one, id_eq]
      rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_X, one_mul,
        leadingCoeff_pow, hUlc, leadingCoeff_prod]
      simp_rw [leadingCoeff_pow]
      rw [Fin.prod_univ_succ]
      have hH0_lc : (H 0).leadingCoeff = x := by
        simp only [H, Fin.cons_zero]
        rw [leadingCoeff_mul, leadingCoeff_C, (oddDepthBasis_monic hM n (s 0)).leadingCoeff,
          mul_one]
      rw [hH0_lc, Fin.val_zero, pow_zero, pow_one]
      have htail_lc :
          (∏ i : Fin k, (H i.succ).leadingCoeff ^ (2 ^ (i.succ : ℕ))) =
            ∏ i : Fin k, (H' i).leadingCoeff ^ (2 ^ (i.val + 1)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [H]
      rw [htail_lc, div_eq_mul_inv]
      dsimp only [c]
      ring
    · intro π _ hπne
      refine resInf_eq_zero_of_natDegree_add_one_lt hD0 (Or.inr ?_)
      have hlt := strict_rearrangement_two_pow_lt_of_ne_one hs_dec hπne
      rw [hs_eq12] at hlt
      have hdeg_pi := hnum_deg π
      rw [hD_deg]
      have hpow_ge : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hmul : (2 ^ (k + 1) - 1) * n + n = 2 ^ (k + 1) * n := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hpow_ge]
      omega
    · intro h
      exact (h (Finset.mem_univ _)).elim

/-- Line orthogonality for the weighted phase `Φ_W`. -/
theorem inner_sum_psi_line_W_eq_zero [Fintype K] {γ : K} (hγ : γ ≠ 0) {n k : ℕ} (hk : 1 ≤ k)
    {M W G : K[X]} (hM : M.Monic) (hMn : M.natDegree < n) (hW : W ≠ 0)
    (hWn : W.natDegree ≤ 2 * n - 1) (hG : G ∈ polyBox K γ n)
    (B' : Fin k → Finset ℕ)
    (hB' : ∀ i, ∀ s ∈ B' i,
      s % 2 = 1 ∧ s ≤ n - M.natDegree ∧ 2 * n - 1 - W.natDegree < 2 ^ (k + 1) * s)
    (H' : Fin k → K[X]) (hH' : ∀ i, H' i ∈ oddDepthSpan K M n (B' i)) (hH'nz : ∀ i, H' i ≠ 0)
    (s : Fin (k + 1) → ℕ)
    (hs_deg : ∀ i : Fin k, (H' i).natDegree = n - s i.succ)
    (hs_dec : ∀ i j : Fin (k + 1), i < j → s j < s i)
    (hs0_props : s 0 % 2 = 1 ∧ s 0 ≤ n - M.natDegree ∧ 2 * n - 1 - W.natDegree < 2 ^ (k + 1) * s 0)
    (hs_eq12 : ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * s i = 2 * n - 1 - W.natDegree) :
    ∑ x : K, psi (diffOp (k + 1) (fun F => resInf (F * W) (X * F.derivative ^ 3)) G
      (Fin.cons (C x * oddDepthBasis M n (s 0)) H')) = 0 := by
  obtain ⟨hc_ne, hlin⟩ := mobius_high_diff_residue_W hγ hk hM hMn hW hWn hG B' hB' H' hH' hH'nz
    s hs_deg hs_dec hs0_props hs_eq12
  simp_rw [hlin]
  exact sum_psi_mul_eq_zero hc_ne

/-- Full `V_0` inner vanishing for the weighted phase `Φ_W`. -/
theorem inner_sum_psi_V0_W_eq_zero [Fintype K] {γ : K} (hγ : γ ≠ 0) {n k : ℕ} (hk : 1 ≤ k)
    {M W G : K[X]} (hM : M.Monic) (hMn : M.natDegree < n) (hW : W ≠ 0)
    (hWn : W.natDegree ≤ 2 * n - 1) (hG : G ∈ polyBox K γ n)
    (B₀ : Finset ℕ)
    (hB₀ : ∀ s ∈ B₀, s % 2 = 1 ∧ s ≤ n - M.natDegree ∧ 2 * n - 1 - W.natDegree < 2 ^ (k + 1) * s)
    (B' : Fin k → Finset ℕ)
    (hB' : ∀ i, ∀ s ∈ B' i,
      s % 2 = 1 ∧ s ≤ n - M.natDegree ∧ 2 * n - 1 - W.natDegree < 2 ^ (k + 1) * s)
    (H' : Fin k → K[X]) (hH' : ∀ i, H' i ∈ oddDepthSpan K M n (B' i)) (hH'nz : ∀ i, H' i ≠ 0)
    (s : Fin (k + 1) → ℕ)
    (hs_deg : ∀ i : Fin k, (H' i).natDegree = n - s i.succ)
    (hs_dec : ∀ i j : Fin (k + 1), i < j → s j < s i)
    (hs0_mem : s 0 ∈ B₀)
    (hs_eq12 : ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * s i = 2 * n - 1 - W.natDegree) :
    ∑ H₀ ∈ oddDepthSpan K M n B₀,
      psi (diffOp (k + 1) (fun F => resInf (F * W) (X * F.derivative ^ 3)) G (Fin.cons H₀ H')) = 0 := by
  set Φ : K[X] → K := fun F => resInf (F * W) (X * F.derivative ^ 3)
  set V₀ : Finset K[X] := oddDepthSpan K M n B₀
  have hadd_V₀ : ∀ H₁ ∈ V₀, ∀ H₂ ∈ V₀,
      diffOp (k + 1) Φ G (Fin.cons (H₁ + H₂) H') =
        diffOp (k + 1) Φ G (Fin.cons H₁ H') + diffOp (k + 1) Φ G (Fin.cons H₂ H') := by
    intro H₁ h₁ H₂ h₂
    let B : Fin (k + 1) → Finset ℕ := Fin.cons B₀ B'
    have hB : ∀ i, ∀ t ∈ B i,
        t % 2 = 1 ∧ t ≤ n - M.natDegree ∧ 2 * n - 1 - W.natDegree < 2 ^ (k + 1) * t := by
      intro i t ht
      refine Fin.cases ?_ (fun j => ?_) i ht
      · intro h0; exact hB₀ t (by simpa [B] using h0)
      · intro hj; exact hB' j t (by simpa [B] using hj)
    have hmem : ∀ H₀ ∈ V₀, ∀ i : Fin (k + 1),
        Fin.cons (α := fun _ => K[X]) H₀ H' i ∈ oddDepthSpan K M n (B i) := by
      intro H₀ hH₀ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [B] using hH₀
      · simpa [B] using hH' j
    rw [diffOp_phiW_eq_critical hγ (by omega) hM hMn hW hG B hB _
          (hmem (H₁ + H₂) (add_mem_oddDepthSpan h₁ h₂)),
      diffOp_phiW_eq_critical hγ (by omega) hM hMn hW hG B hB _ (hmem H₁ h₁),
      diffOp_phiW_eq_critical hγ (by omega) hM hMn hW hG B hB _ (hmem H₂ h₂)]
    set Q_M : K[X] := X * M
    have hD0 : Q_M ^ 3 * G ^ (2 ^ (k + 1)) * W ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 3 (mul_ne_zero X_ne_zero hM.ne_zero))
        (pow_ne_zero _ (ne_zero_of_mem_polyBox hγ hG))) hW
    rw [← resInf_sum hD0, ← resInf_sum hD0, ← resInf_sum hD0, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← char2_pow_diff_critical (k + 1) 0,
      ← char2_pow_diff_critical (k + 1) 0, ← char2_pow_diff_critical (k + 1) 0]
    have hupd : ∀ H₀ : K[X],
        Fin.cons (α := fun _ => K[X]) H₀ H' =
          Function.update (Fin.cons (α := fun _ => K[X]) (0 : K[X]) H') 0 H₀ := by
      intro H₀
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [hupd (H₁ + H₂), hupd H₁, hupd H₂,
      char2_pow_diff_critical_add_update (k + 1) 0 _ 0 H₁ H₂, mul_add, resInf_add hD0]
  have hdouble : (Fintype.card K : ℤ) * ∑ H₀ ∈ V₀, psi (diffOp (k + 1) Φ G (Fin.cons H₀ H')) = 0 := by
    have hshift : ∀ x : K,
        ∑ H₀ ∈ V₀, psi (diffOp (k + 1) Φ G (Fin.cons H₀ H')) =
          ∑ H₀ ∈ V₀, psi (diffOp (k + 1) Φ G (Fin.cons (H₀ + C x * oddDepthBasis M n (s 0)) H')) := by
      intro x
      have hline : C x * oddDepthBasis M n (s 0) ∈ V₀ :=
        C_mul_oddDepthBasis_mem_oddDepthSpan hs0_mem x
      symm
      refine Finset.sum_bij (fun H₀ _ => H₀ + C x * oddDepthBasis M n (s 0))
        (fun H₀ hH₀ => add_mem_oddDepthSpan hH₀ hline)
        (fun _ _ _ _ heq => add_right_cancel heq)
        (fun Y hY => ⟨Y + C x * oddDepthBasis M n (s 0), add_mem_oddDepthSpan hY hline, by
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]⟩)
        (fun _ _ => rfl)
    calc
      (Fintype.card K : ℤ) * ∑ H₀ ∈ V₀, psi (diffOp (k + 1) Φ G (Fin.cons H₀ H'))
          = ∑ _x : K, ∑ H₀ ∈ V₀, psi (diffOp (k + 1) Φ G (Fin.cons H₀ H')) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ x : K, ∑ H₀ ∈ V₀,
            psi (diffOp (k + 1) Φ G (Fin.cons (H₀ + C x * oddDepthBasis M n (s 0)) H')) :=
            Finset.sum_congr rfl fun x _ => hshift x
      _ = ∑ H₀ ∈ V₀, ∑ x : K,
            psi (diffOp (k + 1) Φ G (Fin.cons (H₀ + C x * oddDepthBasis M n (s 0)) H')) :=
            Finset.sum_comm
      _ = ∑ H₀ ∈ V₀, (0 : ℤ) := by
            refine Finset.sum_congr rfl fun H₀ hH₀ => ?_
            have hsplit : ∀ x : K,
                psi (diffOp (k + 1) Φ G (Fin.cons (H₀ + C x * oddDepthBasis M n (s 0)) H')) =
                  psi (diffOp (k + 1) Φ G (Fin.cons H₀ H')) *
                    psi (diffOp (k + 1) Φ G (Fin.cons (C x * oddDepthBasis M n (s 0)) H')) := by
              intro x
              rw [hadd_V₀ H₀ hH₀ _ (C_mul_oddDepthBasis_mem_oddDepthSpan hs0_mem x), psi_add]
            simp_rw [hsplit, ← Finset.mul_sum]
            rw [inner_sum_psi_line_W_eq_zero hγ hk hM hMn hW hWn hG B' hB' H' hH' hH'nz s
              hs_deg hs_dec (hB₀ (s 0) hs0_mem) hs_eq12, mul_zero]
      _ = 0 := Finset.sum_const_zero
  have hcard_ne : (Fintype.card K : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_eq_zero.mp hdouble).resolve_left hcard_ne

/-- Generalized final-averaging odd-depth block `V_0` allowing an independent depth cap `maxS`. -/
def oddDepthBlock0Gen (n_eff maxS k : ℕ) : Finset ℕ :=
  (Finset.range (maxS + 1)).filter fun s =>
    s % 2 = 1 ∧ 2 * n_eff - 1 < (2 ^ k - 1) * s ∧ 2 ^ k * s < 2 * (2 * n_eff - 1)

/-- Generalized equation (12) depth alignment with effective degree `n_eff` and depth cap `maxS`. -/
theorem exists_eq12_depth_gen {n_eff maxS k : ℕ} (hn : 1 ≤ n_eff) (hk : 1 ≤ k)
    (hmax : 2 * (2 * n_eff - 1) ≤ 2 ^ (k + 1) * maxS)
    (s' : Fin k → ℕ)
    (hs'_mem : ∀ i, s' i ∈ oddDepthInterval n_eff (k + 1))
    (hs'_dec : ∀ i j : Fin k, i < j → s' j < s' i) :
    ∃ s₀ ∈ oddDepthBlock0Gen n_eff maxS (k + 1),
      (∀ i j : Fin (k + 1), i < j →
        Fin.cons (α := fun _ => ℕ) s₀ s' j < Fin.cons (α := fun _ => ℕ) s₀ s' i) ∧
      ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * Fin.cons (α := fun _ => ℕ) s₀ s' i = 2 * n_eff - 1 := by
  set R₀ := 2 * n_eff - 1
  set m := 2 ^ (k + 1) - 1
  have hm_ge3 : 3 ≤ m := by
    have : 4 ≤ 2 ^ (k + 1) :=
      le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have hm_succ : m + 1 = 2 ^ (k + 1) := by omega
  set S_tail : ℕ := ∑ i : Fin k, 2 ^ (i.val + 1) * s' i
  have hsum_w : ∑ i : Fin k, 2 ^ (i.val + 1) = m - 1 := by
    have hfull : ∑ i : Fin (k + 1), 2 ^ (i : ℕ) = m := by
      rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) (k + 1)]
      exact sum_two_pow_range (k + 1)
    rw [Fin.sum_univ_succ] at hfull
    simp only [Fin.val_zero, pow_zero, Fin.val_succ] at hfull
    omega
  have hi0 : (⟨0, hk⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
  have hupper : m * S_tail < (m - 1) * R₀ := by
    rw [Finset.mul_sum, ← hsum_w, Finset.sum_mul]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨0, hk⟩, hi0, ?_⟩
    · have hlt : m * s' i < R₀ := (Finset.mem_filter.mp (hs'_mem i)).2.2.2
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ hlt.le
    · have hlt : m * s' ⟨0, hk⟩ < R₀ := (Finset.mem_filter.mp (hs'_mem ⟨0, hk⟩)).2.2.2
      rw [mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left hlt (by positivity)
  have hlower : (m - 1) * R₀ < (m + 1) * S_tail := by
    rw [Finset.mul_sum, ← hsum_w, Finset.sum_mul]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨0, hk⟩, hi0, ?_⟩
    · have hgt : R₀ < (m + 1) * s' i := by
        rw [hm_succ]; exact (Finset.mem_filter.mp (hs'_mem i)).2.2.1
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ hgt.le
    · have hgt : R₀ < (m + 1) * s' ⟨0, hk⟩ := by
        rw [hm_succ]; exact (Finset.mem_filter.mp (hs'_mem ⟨0, hk⟩)).2.2.1
      rw [mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left hgt (by positivity)
  have hS_lt : S_tail < R₀ := by
    have hle : (m - 1) * R₀ ≤ m * R₀ := Nat.mul_le_mul_right R₀ (by omega)
    nlinarith
  set s₀ : ℕ := R₀ - S_tail
  have hs0_add : s₀ + S_tail = R₀ := Nat.sub_add_cancel hS_lt.le
  have hS_even : S_tail % 2 = 0 := by
    have hdvd : 2 ∣ S_tail := Finset.dvd_sum fun i _ => by
      rw [pow_succ', mul_assoc]
      exact dvd_mul_right 2 _
    exact Nat.dvd_iff_mod_eq_zero.mp hdvd
  have hs0_odd : s₀ % 2 = 1 := by omega
  have hm_s0 : R₀ < m * s₀ := by
    have hmul : m * s₀ + m * S_tail = m * R₀ := by rw [← Nat.mul_add, hs0_add]
    have hsub : (m - 1) * R₀ + R₀ = m * R₀ := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  have h2k_s0 : 2 ^ (k + 1) * s₀ < 2 * R₀ := by
    have hmul : (m + 1) * s₀ + (m + 1) * S_tail = (m + 1) * R₀ := by rw [← Nat.mul_add, hs0_add]
    have hsub : (m - 1) * R₀ + 2 * R₀ = (m + 1) * R₀ := by
      rw [← Nat.add_mul, show m - 1 + 2 = m + 1 by omega]
    rw [← hm_succ]
    omega
  have hs0_le : s₀ ≤ maxS := by
    have hlt : 2 ^ (k + 1) * s₀ < 2 ^ (k + 1) * maxS := lt_of_lt_of_le h2k_s0 hmax
    exact (Nat.lt_of_mul_lt_mul_left hlt).le
  have hs0_mem : s₀ ∈ oddDepthBlock0Gen n_eff maxS (k + 1) := by
    rw [oddDepthBlock0Gen, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hs0_odd, hm_s0, h2k_s0⟩
  refine ⟨s₀, hs0_mem, ?_, ?_⟩
  · intro i j hij
    refine Fin.cases ?_ (fun i' => ?_) i hij
    · intro h0j
      refine Fin.cases (fun h => (lt_irrefl _ h).elim) (fun j' _ => ?_) j h0j
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hlt_j : m * s' j' < R₀ := (Finset.mem_filter.mp (hs'_mem j')).2.2.2
      exact Nat.lt_of_mul_lt_mul_left (lt_trans hlt_j hm_s0)
    · intro hij'
      refine Fin.cases (fun h => (Fin.not_lt_zero _ h).elim) (fun j' h => ?_) j hij'
      simp only [Fin.cons_succ]
      exact hs'_dec i' j' (Fin.succ_lt_succ_iff.mp h)
  · rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.val_succ, Fin.cons_succ]
    exact hs0_add

/-- Explicit finite-parameter bound for the weighted phase average
`|𝔼_{P ∈ congrClass K γ n_P M_P R_P} ψ(resInf (P * W) (X * P'^3))| ≤ (k * |K|^(-w))^(2^(-k))`
when `W ≠ 0` has even degree `W.natDegree = 2 * dV` with `dV < n_P`. -/
theorem congrClass_psi_W_bound_explicit [Fintype K] {γ : K} (hγ : γ ≠ 0)
    {n_P dV k w : ℕ} (hdV : dV < n_P) (hk : 2 ≤ k)
    {M_P W : K[X]} (hM_P : M_P.Monic) (hW : W ≠ 0) (hWdeg : W.natDegree = 2 * dV) (R_P : K[X])
    (hb : 2 * (2 * (n_P - dV) - 1) ≤ 2 ^ k * (n_P - M_P.natDegree))
    (hcard : (k - 1) * w ≤ (oddDepthInterval (n_P - dV) k).card) :
    |finAvg (congrClass K γ n_P M_P R_P)
        (fun P => (psi (resInf (P * W) (X * P.derivative ^ 3)) : ℝ))| ≤
      ((k : ℝ) * (Fintype.card K : ℝ) ^ (-(w : ℤ))) ^ ((2 : ℝ) ^ (-(k : ℤ))) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk' : 1 ≤ k' := by omega
  set n_eff : ℕ := n_P - dV
  have hn_eff : 1 ≤ n_eff := by omega
  have hR₀_eq : 2 * n_P - 1 - W.natDegree = 2 * n_eff - 1 := by omega
  have hWn : W.natDegree ≤ 2 * n_P - 1 := by omega
  have hcard' : k' * w ≤ (oddDepthInterval n_eff (k' + 1)).card := by simpa using hcard
  have hMn : M_P.natDegree < n_P := by
    by_contra hge
    have h0 : n_P - M_P.natDegree = 0 := by omega
    rw [h0, mul_zero] at hb
    omega
  let B₀ : Finset ℕ := oddDepthBlock0Gen n_eff (n_P - M_P.natDegree) (k' + 1)
  let B' : Fin k' → Finset ℕ := oddDepthBlocks n_eff k' w hcard'
  let B : Fin (k' + 1) → Finset ℕ := Fin.cons B₀ B'
  let S : Fin (k' + 1) → Finset K[X] := fun i => oddDepthSpan K M_P n_P (B i)
  have hB₀_props : ∀ s ∈ B₀,
      s % 2 = 1 ∧ s ≤ n_P - M_P.natDegree ∧ 2 * n_P - 1 - W.natDegree < 2 ^ (k' + 1) * s := by
    intro s hs
    dsimp only [B₀] at hs
    rw [oddDepthBlock0Gen, Finset.mem_filter, Finset.mem_range] at hs
    refine ⟨hs.2.1, by omega, ?_⟩
    have hle : (2 ^ (k' + 1) - 1) * s ≤ 2 ^ (k' + 1) * s := Nat.mul_le_mul_right s (Nat.sub_le _ _)
    rw [hR₀_eq]
    omega
  have hB'_props : ∀ i, ∀ s ∈ B' i,
      s % 2 = 1 ∧ s ≤ n_P - M_P.natDegree ∧ 2 * n_P - 1 - W.natDegree < 2 ^ (k' + 1) * s := by
    intro i s hs
    have hmem := oddDepthBlocks_subset n_eff k' w hcard' i hs
    rw [oddDepthInterval, Finset.mem_filter] at hmem
    refine ⟨hmem.2.1, ?_, by rw [hR₀_eq]; exact hmem.2.2.1⟩
    have hm_ge3 : 3 ≤ 2 ^ (k' + 1) - 1 := by
      have : 4 ≤ 2 ^ (k' + 1) :=
        le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have h1 : 2 ^ (k' + 1) * s ≤ 2 * ((2 ^ (k' + 1) - 1) * s) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right s (by omega)
    have h2 : 2 ^ (k' + 1) * s < 2 ^ (k' + 1) * (n_P - M_P.natDegree) :=
      lt_of_le_of_lt h1 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hmem.2.2.2 (by decide)) hb)
    exact (Nat.lt_of_mul_lt_mul_left h2).le
  have hB_all : ∀ i, ∀ s ∈ B i,
      s % 2 = 1 ∧ s ≤ n_P - M_P.natDegree ∧ 2 * n_P - 1 - W.natDegree < 2 ^ (k' + 1) * s := by
    intro i s hs
    refine Fin.cases (fun h0 => hB₀_props s (by simpa [B] using h0))
      (fun j hj => hB'_props j s (by simpa [B] using hj)) i hs
  set Φ : K[X] → K := fun P => resInf (P * W) (X * P.derivative ^ 3)
  set A : Finset K[X] := congrClass K γ n_P M_P R_P
  have hpow_bound : |finAvg A (fun P => (psi (Φ P) : ℝ))| ^ (2 ^ (k' + 1)) ≤
      ∑ i : Fin k', (1 : ℝ) / ((S i.succ).card : ℝ) := by
    refine iter_cauchy_schwarz_vanish_bound S
      (fun i => oddDepthSpan_nonempty M_P n_P (B i))
      (fun i H hH P => congrClass_shift_iff
        (mem_lowDegPoly_of_mem_oddDepthSpan hM_P hMn.le
          (fun s hs => ⟨by have := (hB_all i s hs).1; omega, (hB_all i s hs).2.1⟩) hH)
        (dvd_of_mem_oddDepthSpan hH) P)
      (fun i H₁ hH₁ H₂ => oddDepthSpan_shift_iff hH₁ H₂)
      (fun P => (psi (Φ P) : ℝ))
      (fun P => by rcases psi_eq_one_or_neg_one (Φ P) with h | h <;> simp [h])
      ?_
    intro H' hH' hH'nz
    have hmul_psi : ∀ H₀ G,
        mulDiffOp (k' + 1) (fun P => (psi (Φ P) : ℝ)) G (Fin.cons H₀ H') =
          (psi (diffOp (k' + 1) Φ G (Fin.cons H₀ H')) : ℝ) :=
      fun H₀ G => mulDiffOp_psi_eq (k' + 1) Φ G (Fin.cons H₀ H')
    simp_rw [hmul_psi]
    rw [finAvg_comm]
    unfold finAvg
    rw [div_eq_zero_iff]
    left
    refine Finset.sum_eq_zero fun G hG => ?_
    have hGbox : G ∈ polyBox K γ n_P := congrClass_subset_polyBox γ n_P M_P R_P hG
    rw [div_eq_zero_iff]
    left
    have hex_s' : ∀ i : Fin k', ∃ s ∈ B' i, (H' i).natDegree = n_P - s := fun i =>
      exists_mem_natDegree_of_mem_oddDepthSpan hM_P hMn.le
        (fun s hs => (hB'_props i s hs).2.1) (by simpa [S, B] using hH' i) (hH'nz i)
    choose s' hs'_mem hs'_deg using hex_s'
    have hs'_int : ∀ i, s' i ∈ oddDepthInterval n_eff (k' + 1) :=
      fun i => oddDepthBlocks_subset n_eff k' w hcard' i (hs'_mem i)
    have hs'_dec : ∀ i j : Fin k', i < j → s' j < s' i :=
      fun i j hij => oddDepthBlocks_desc n_eff k' w hcard' hij (hs'_mem i) (hs'_mem j)
    obtain ⟨s₀, hs₀_mem, hs_dec, hs_eq12⟩ :=
      exists_eq12_depth_gen hn_eff hk' hb s' hs'_int hs'_dec
    have hsum_int :
        ∑ H₀ ∈ oddDepthSpan K M_P n_P B₀, psi (diffOp (k' + 1) Φ G (Fin.cons H₀ H')) = 0 :=
      inner_sum_psi_V0_W_eq_zero hγ hk' hM_P hMn hW hWn hGbox B₀ hB₀_props B' hB'_props
        H' (fun i => by simpa [S, B] using hH' i) hH'nz
        (Fin.cons s₀ s') hs'_deg hs_dec hs₀_mem (by rw [hR₀_eq]; exact hs_eq12)
    have hcast : (∑ H₀ ∈ S 0, (psi (diffOp (k' + 1) Φ G (Fin.cons H₀ H')) : ℝ)) =
        ((∑ H₀ ∈ oddDepthSpan K M_P n_P B₀, psi (diffOp (k' + 1) Φ G (Fin.cons H₀ H')) : ℤ) : ℝ) := by
      simp [S, B]
    rw [hcast, hsum_int, Int.cast_zero]
  have hcard_S : ∀ i : Fin k', (S i.succ).card = Fintype.card K ^ w := by
    intro i
    change (oddDepthSpan K M_P n_P (B' i)).card = Fintype.card K ^ w
    rw [card_oddDepthSpan hM_P (fun s hs => (hB'_props i s hs).2.1),
      oddDepthBlocks_card n_eff k' w hcard' i]
  have hrhs_le : ∑ i : Fin k', (1 : ℝ) / ((S i.succ).card : ℝ) ≤
      ((k' + 1 : ℕ) : ℝ) * (Fintype.card K : ℝ) ^ (-(w : ℤ)) := by
    have hsum_eq : ∑ i : Fin k', (1 : ℝ) / ((S i.succ).card : ℝ) =
        (k' : ℝ) * (Fintype.card K : ℝ) ^ (-(w : ℤ)) := by
      calc
        ∑ i : Fin k', (1 : ℝ) / ((S i.succ).card : ℝ)
            = ∑ _i : Fin k', (1 : ℝ) / ((Fintype.card K : ℝ) ^ w) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [hcard_S i, Nat.cast_pow]
        _ = (k' : ℝ) * ((Fintype.card K : ℝ) ^ w)⁻¹ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div]
        _ = (k' : ℝ) * (Fintype.card K : ℝ) ^ (-(w : ℤ)) := by
              rw [zpow_neg, zpow_natCast]
    rw [hsum_eq]
    have hq_nonneg : (0 : ℝ) ≤ (Fintype.card K : ℝ) ^ (-(w : ℤ)) := by positivity
    have hk_le : (k' : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k'
    exact mul_le_mul_of_nonneg_right hk_le hq_nonneg
  set x : ℝ := |finAvg A (fun P => (psi (Φ P) : ℝ))|
  set rhs : ℝ := ((k' + 1 : ℕ) : ℝ) * (Fintype.card K : ℝ) ^ (-(w : ℤ))
  have hx_nonneg : 0 ≤ x := abs_nonneg _
  have hpow_le : x ^ (2 ^ (k' + 1)) ≤ rhs := hpow_bound.trans hrhs_le
  have hexp_pos : (0 : ℝ) < (2 : ℝ) ^ (-(k' + 1 : ℤ)) := by positivity
  have hrpow : (x ^ (2 ^ (k' + 1))) ^ ((2 : ℝ) ^ (-(k' + 1 : ℤ))) ≤
      rhs ^ ((2 : ℝ) ^ (-(k' + 1 : ℤ))) :=
    Real.rpow_le_rpow (pow_nonneg hx_nonneg _) hpow_le hexp_pos.le
  have hcancel : (x ^ (2 ^ (k' + 1))) ^ ((2 : ℝ) ^ (-(k' + 1 : ℤ))) = x := by
    rw [← Real.rpow_natCast x (2 ^ (k' + 1)), ← Real.rpow_mul hx_nonneg]
    have hprod : ((2 ^ (k' + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(k' + 1 : ℤ)) = 1 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : ℝ) (k' + 1),
        ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have h0 : ((k' + 1 : ℕ) : ℤ) + -(k' + 1 : ℤ) = 0 := by push_cast; ring
      rw [h0, zpow_zero]
    rw [hprod, Real.rpow_one]
  rwa [hcancel] at hrpow

end WeightedPhiHighDiff

/-! ### Section 2: Canonical Bad Modulus `badModQuad`, Admissible Classes, and Cardinality -/

section BadModAndAdmissible

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- Monic associate of a polynomial `P` (returns `1` for `P = 0`). -/
def monicPart (P : K[X]) : K[X] :=
  if P = 0 then 1 else C (P.leadingCoeff⁻¹) * P

omit [Fintype K] [CharP K 2] in
theorem monicPart_monic (P : K[X]) : (monicPart P).Monic := by
  unfold monicPart
  split_ifs with hP
  · exact monic_one
  · rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hP)]

omit [Fintype K] [CharP K 2] in
theorem monicPart_natDegree {P : K[X]} (hP : P ≠ 0) : (monicPart P).natDegree = P.natDegree := by
  unfold monicPart
  rw [ite_eq_right hP, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hP))]

omit [Fintype K] [CharP K 2] in
theorem monicPart_associated {P : K[X]} (hP : P ≠ 0) : Associated (monicPart P) P := by
  unfold monicPart
  rw [ite_eq_right hP]
  have hu : IsUnit (C (P.leadingCoeff⁻¹)) :=
    Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hP)))
  exact associated_unit_mul_left P (C (P.leadingCoeff⁻¹)) hu

omit [Fintype K] [CharP K 2] in
theorem monicPart_dvd_iff {P Q : K[X]} (hP : P ≠ 0) : monicPart P ∣ Q ↔ P ∣ Q :=
  (monicPart_associated hP).dvd_iff_dvd_left

omit [Fintype K] [CharP K 2] in
theorem dvd_monicPart_iff {P Q : K[X]} (hP : P ≠ 0) : Q ∣ monicPart P ↔ Q ∣ P :=
  (monicPart_associated hP).dvd_iff_dvd_right

omit [Fintype K] [CharP K 2] in
theorem isCoprime_monicPart_right {P Q : K[X]} (hP : P ≠ 0) :
    IsCoprime Q (monicPart P) ↔ IsCoprime Q P := by
  set M := monicPart P
  obtain ⟨u, hu⟩ := monicPart_associated hP
  change M * (u : K[X]ˣ) = P at hu
  constructor
  · intro ⟨a, b, hab⟩
    refine ⟨a, b * (u⁻¹ : K[X]ˣ), ?_⟩
    have h1 : P * (u⁻¹ : K[X]ˣ) = M := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    calc
      a * Q + b * (u⁻¹ : K[X]ˣ) * P = a * Q + b * (P * (u⁻¹ : K[X]ˣ)) := by ring
      _ = a * Q + b * M := by rw [h1]
      _ = 1 := hab
  · intro ⟨a, b, hab⟩
    refine ⟨a, b * (u : K[X]ˣ), ?_⟩
    calc
      a * Q + b * (u : K[X]ˣ) * M = a * Q + b * (M * (u : K[X]ˣ)) := by ring
      _ = a * Q + b * P := by rw [hu]
      _ = 1 := hab

omit [CharP K 2] in
theorem congrClass_monicPart (γ : K) (n : ℕ) {M : K[X]} (hM : M ≠ 0) (R : K[X]) :
    congrClass K γ n (monicPart M) R = congrClass K γ n M R := by
  ext F
  simp only [congrClass, Finset.mem_filter, monicPart_dvd_iff hM]

omit [CharP K 2] in
/-- Exact cardinality of `congrClass K γ n M R` for any nonzero modulus `M` with `deg M ≤ n`. -/
theorem card_congrClass {γ : K} (hγ : γ ≠ 0) {n : ℕ} {M : K[X]}
    (hM : M ≠ 0) (hdeg : M.natDegree ≤ n) (R : K[X]) :
    (congrClass K γ n M R).card = Fintype.card K ^ (n - M.natDegree) := by
  rw [← congrClass_monicPart γ n hM R, ← monicPart_natDegree hM]
  set M' := monicPart M
  have hM'mon : M'.Monic := monicPart_monic M
  have hM'deg : M'.natDegree ≤ n := by simpa [M', monicPart_natDegree hM] using hdeg
  rw [← card_polyBox K γ (n - M'.natDegree)]
  symm
  set R₀ : K[X] := R % M'
  have hR₀deg : R₀.degree < M'.degree := Polynomial.degree_mod_lt R hM'mon.ne_zero
  have hR₀lt : R₀.degree < (n : WithBot ℕ) :=
    hR₀deg.trans_le (by rw [degree_eq_natDegree hM'mon.ne_zero]; exact_mod_cast hM'deg)
  have hmod_iff : ∀ F : K[X], M' ∣ (F - R) ↔ M' ∣ (F - R₀) := fun F => by
    rw [dvd_sub_iff_mod_eq, dvd_sub_iff_mod_eq,
      Polynomial.mod_eq_self_iff hM'mon.ne_zero |>.mpr hR₀deg]
  refine Finset.card_bij (fun Q _ => R₀ + M' * Q) ?_ ?_ ?_
  · intro Q hQ
    obtain ⟨hQdeg, hQlc⟩ := (mem_polyBox hγ).mp hQ
    have hQ0 : Q ≠ 0 := ne_zero_of_mem_polyBox hγ hQ
    have hMQ0 : M' * Q ≠ 0 := mul_ne_zero hM'mon.ne_zero hQ0
    have hMQ_deg : (M' * Q).natDegree = n := by
      rw [natDegree_mul hM'mon.ne_zero hQ0, hQdeg, Nat.add_sub_of_le hM'deg]
    have hMQ_lc : (M' * Q).leadingCoeff = γ := by
      rw [leadingCoeff_mul, hM'mon.leadingCoeff, one_mul, hQlc]
    have hRlt_MQ : R₀.degree < (M' * Q).degree := by
      rwa [degree_eq_natDegree hMQ0, hMQ_deg]
    have hF_mem : R₀ + M' * Q ∈ polyBox K γ n := by
      rw [mem_polyBox hγ]
      refine ⟨?_, ?_⟩
      · have hd := degree_add_eq_right_of_degree_lt hRlt_MQ
        rw [degree_eq_natDegree hMQ0, hMQ_deg] at hd
        exact natDegree_eq_of_degree_eq_some hd
      · rw [leadingCoeff_add_of_degree_lt hRlt_MQ, hMQ_lc]
    refine Finset.mem_filter.mpr ⟨hF_mem, ?_⟩
    rw [hmod_iff]
    exact ⟨Q, by ring⟩
  · intro Q₁ _ Q₂ _ heq
    exact mul_left_cancel₀ hM'mon.ne_zero (add_left_cancel heq)
  · intro F hF
    obtain ⟨hFbox, hFdvd⟩ := Finset.mem_filter.mp hF
    obtain ⟨hFdeg, hFlc⟩ := (mem_polyBox hγ).mp hFbox
    have hF0 : F ≠ 0 := ne_zero_of_mem_polyBox hγ hFbox
    obtain ⟨Q, hQ⟩ := (hmod_iff F).mp hFdvd
    have hRlt_F : R₀.degree < F.degree := by rwa [degree_eq_natDegree hF0, hFdeg]
    have hFR_deg : (F - R₀).degree = (n : WithBot ℕ) := by
      have hneg : (-R₀).degree < F.degree := by rwa [degree_neg]
      have hd := degree_add_eq_left_of_degree_lt hneg
      rw [← sub_eq_add_neg, degree_eq_natDegree hF0, hFdeg] at hd
      exact hd
    have hFR_lc : (F - R₀).leadingCoeff = γ := by
      have hneg : (-R₀).degree < F.degree := by rwa [degree_neg]
      have hlc := leadingCoeff_add_of_degree_lt' hneg
      rw [← sub_eq_add_neg, hFlc] at hlc
      exact hlc
    have hMQ0 : M' * Q ≠ 0 := by
      intro h0
      rw [h0] at hQ
      rw [hQ, degree_zero] at hFR_deg
      exact WithBot.bot_ne_coe hFR_deg
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hMQ0
    have hQbox : Q ∈ polyBox K γ (n - M'.natDegree) := by
      rw [mem_polyBox hγ]
      have hMQ_nat : (M' * Q).natDegree = n := by
        rw [← hQ]
        exact natDegree_eq_of_degree_eq_some hFR_deg
      rw [natDegree_mul hM'mon.ne_zero hQ0] at hMQ_nat
      have hMQ_lc : (M' * Q).leadingCoeff = γ := by rw [← hQ]; exact hFR_lc
      rw [leadingCoeff_mul, hM'mon.leadingCoeff, one_mul] at hMQ_lc
      exact ⟨by omega, hMQ_lc⟩
    refine ⟨Q, hQbox, ?_⟩
    rw [← hQ, add_sub_cancel]

/-- Canonical monic squarefree factor `A₁` of `A₀ = A₁ * E²`. -/
def quadA1 (A₀ : K[X]) : K[X] :=
  if h : A₀ ≠ 0 then (exists_monic_squarefree_mul_sq h).choose else 1

/-- Canonical square-root factor `E` of `A₀ = A₁ * E²`. -/
def quadE (A₀ : K[X]) : K[X] :=
  if h : A₀ ≠ 0 then (exists_monic_squarefree_mul_sq h).choose_spec.choose else 1

/-- Canonical linear factor `M₀ := A₁ * E`. -/
def quadM0 (A₀ : K[X]) : K[X] :=
  quadA1 A₀ * quadE A₀

/-- Canonical even part `U₁` in `A₁ * B₀ = U₁² + X * V₁²`. -/
def quadU1 (A₀ B₀ : K[X]) : K[X] :=
  (exists_unique_quad_decomp (quadA1 A₀) B₀).exists.choose.1

/-- Canonical odd part `V₁` in `A₁ * B₀ = U₁² + X * V₁²`. -/
def quadV1 (A₀ B₀ : K[X]) : K[X] :=
  (exists_unique_quad_decomp (quadA1 A₀) B₀).exists.choose.2

/-- Canonical bad modulus `badModQuad A₀ B₀ := M₀ * V₁²` (sharing all irreducible factors with
`A₀ * wronskian A₀ B₀`). -/
def badModQuad (A₀ B₀ : K[X]) : K[X] :=
  quadM0 A₀ * quadV1 A₀ B₀ ^ 2

theorem quad_decomp_spec {A₀ B₀ : K[X]} (hA₀ : A₀ ≠ 0) :
    (quadA1 A₀).Monic ∧ Squarefree (quadA1 A₀) ∧ quadE A₀ ≠ 0 ∧
      A₀ = quadA1 A₀ * quadE A₀ ^ 2 ∧
      quadA1 A₀ * B₀ = quadU1 A₀ B₀ ^ 2 + X * quadV1 A₀ B₀ ^ 2 := by
  have hspec := (exists_monic_squarefree_mul_sq hA₀).choose_spec.choose_spec
  have hA1 : quadA1 A₀ = (exists_monic_squarefree_mul_sq hA₀).choose := by
    unfold quadA1; rw [dite_eq_left hA₀]
  have hE : quadE A₀ = (exists_monic_squarefree_mul_sq hA₀).choose_spec.choose := by
    unfold quadE; rw [dite_eq_left hA₀]
  have hUV : quadA1 A₀ * B₀ = quadU1 A₀ B₀ ^ 2 + X * quadV1 A₀ B₀ ^ 2 :=
    (exists_unique_quad_decomp (quadA1 A₀) B₀).exists.choose_spec
  rw [hA1, hE]
  exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, by rwa [← hA1]⟩

theorem quadM0_ne_zero {A₀ : K[X]} (hA₀ : A₀ ≠ 0) : quadM0 A₀ ≠ 0 := by
  obtain ⟨hA1m, _, hE, _, _⟩ := quad_decomp_spec (B₀ := 0) hA₀
  exact mul_ne_zero hA1m.ne_zero hE

theorem quadV1_ne_zero {A₀ B₀ : K[X]} (hA₀ : A₀ ≠ 0)
    (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2) : quadV1 A₀ B₀ ≠ 0 := by
  obtain ⟨_, _, _, hfac, hUV⟩ := quad_decomp_spec (B₀ := B₀) hA₀
  intro h0
  apply hnonsq
  refine ⟨quadE A₀ * quadU1 A₀ B₀, ?_⟩
  have h1 : A₀ * B₀ = quadE A₀ ^ 2 * (quadA1 A₀ * B₀) := by
    conv_lhs => rw [hfac]
    ring
  rw [h1, hUV, h0, zero_pow (by decide), mul_zero, add_zero]
  ring

theorem badModQuad_ne_zero {A₀ B₀ : K[X]} (hA₀ : A₀ ≠ 0)
    (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2) : badModQuad A₀ B₀ ≠ 0 :=
  mul_ne_zero (quadM0_ne_zero hA₀) (pow_ne_zero 2 (quadV1_ne_zero hA₀ hnonsq))

omit [Fintype K] [CharP K 2] in
/-- Automatic coprimality `IsCoprime A₁ V₁` whenever `IsCoprime A₀ B₀`, `A₀ = A₁ * E²`,
`Squarefree A₁`, and `A₁ * B₀ = U₁² + X * V₁²`. -/
theorem isCoprime_A1_V1 {A₀ B₀ A₁ E U₁ V₁ : K[X]}
    (hcop : IsCoprime A₀ B₀) (hA₀ : A₀ = A₁ * E ^ 2) (hA₁ : Squarefree A₁)
    (hUV : A₁ * B₀ = U₁ ^ 2 + X * V₁ ^ 2) :
    IsCoprime A₁ V₁ := by
  rw [← EuclideanDomain.gcd_isUnit_iff]
  by_contra hnu
  set g := EuclideanDomain.gcd A₁ V₁
  have hg0 : g ≠ 0 := by
    intro h0
    exact hA₁.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
  obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg0
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
  have hpA1 : p ∣ A₁ := hp_dvd.trans (EuclideanDomain.gcd_dvd_left A₁ V₁)
  have hpV1 : p ∣ V₁ := hp_dvd.trans (EuclideanDomain.gcd_dvd_right A₁ V₁)
  have hpU1sq : p ∣ U₁ ^ 2 := by
    have h1 : p ∣ U₁ ^ 2 + X * V₁ ^ 2 := by
      rw [← hUV]; exact dvd_mul_of_dvd_left hpA1 B₀
    have h2 : p ∣ X * V₁ ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpV1 (by decide)) X
    have h3 : U₁ ^ 2 = (U₁ ^ 2 + X * V₁ ^ 2) - X * V₁ ^ 2 := by ring
    rw [h3]
    exact dvd_sub h1 h2
  have hpU1 : p ∣ U₁ := hp_prime.dvd_of_dvd_pow hpU1sq
  have hp2_AB : p ^ 2 ∣ A₁ * B₀ := by
    rw [hUV]
    exact dvd_add (pow_dvd_pow_of_dvd hpU1 2) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hpV1 2) X)
  have hp_not_B0 : ¬ (p ∣ B₀) := by
    intro hpB0
    have hpA0 : p ∣ A₀ := by rw [hA₀]; exact dvd_mul_of_dvd_left hpA1 (E ^ 2)
    obtain ⟨a, b, hab⟩ := hcop
    have hp1 : p ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hpA0 a) (dvd_mul_of_dvd_right hpB0 b)
    exact hp_irr.not_isUnit (isUnit_of_dvd_one hp1)
  have hcop_p2_B0 : IsCoprime (p ^ 2) B₀ :=
    (hp_prime.coprime_iff_not_dvd.mpr hp_not_B0).pow_left
  have hp2_A1 : p ^ 2 ∣ A₁ := hcop_p2_B0.dvd_of_dvd_mul_right hp2_AB
  exact hp_irr.not_isUnit (hA₁ p (by rwa [← sq]))

omit [Fintype K] in
/-- For coprime `(A₀, B₀)` with `A₀ = A₁ * E²`, `M₀ = A₁ * E`, `A₁ * B₀ = U₁² + X * V₁²`,
coprimality of `Y = A₀ * F² + B₀` with `M₀ * V₁²` is equivalent to `IsCoprime (M₀ * F + U₁) V₁`. -/
theorem isCoprime_quad_badMod_iff {A₀ B₀ A₁ E U₁ V₁ F : K[X]}
    (hcop : IsCoprime A₀ B₀) (hA₀ : A₀ = A₁ * E ^ 2) (hA₁ : Squarefree A₁)
    (hUV : A₁ * B₀ = U₁ ^ 2 + X * V₁ ^ 2) :
    IsCoprime (A₀ * F ^ 2 + B₀) (A₁ * E * V₁ ^ 2) ↔ IsCoprime (A₁ * E * F + U₁) V₁ := by
  have hA1V1 : IsCoprime A₁ V₁ := isCoprime_A1_V1 hcop hA₀ hA₁ hUV
  have hY_A0 : IsCoprime (A₀ * F ^ 2 + B₀) A₀ := by
    obtain ⟨a, b, hab⟩ := hcop
    refine ⟨b, a - b * F ^ 2, ?_⟩
    calc
      b * (A₀ * F ^ 2 + B₀) + (a - b * F ^ 2) * A₀ = a * A₀ + b * B₀ := by ring
      _ = 1 := hab
  have hY_M0 : IsCoprime (A₀ * F ^ 2 + B₀) (A₁ * E) := by
    obtain ⟨a, b, hab⟩ := hY_A0
    refine ⟨a, b * E, ?_⟩
    calc
      a * (A₀ * F ^ 2 + B₀) + b * E * (A₁ * E) = a * (A₀ * F ^ 2 + B₀) + b * (A₁ * E ^ 2) := by ring
      _ = a * (A₀ * F ^ 2 + B₀) + b * A₀ := by rw [← hA₀]
      _ = 1 := hab
  set P := A₁ * E * F + U₁
  have hid : A₁ * (A₀ * F ^ 2 + B₀) = P ^ 2 + X * V₁ ^ 2 :=
    mul_quad_eq_sq_add_X_mul_sq hA₀ hUV
  constructor
  · intro h
    have hYV2 : IsCoprime (A₀ * F ^ 2 + B₀) (V₁ ^ 2) := IsCoprime.of_mul_right_right h
    have hYV1 : IsCoprime (A₀ * F ^ 2 + B₀) V₁ := by
      obtain ⟨a, b, hab⟩ := hYV2
      exact ⟨a, b * V₁, by calc
        a * (A₀ * F ^ 2 + B₀) + b * V₁ * V₁ = a * (A₀ * F ^ 2 + B₀) + b * V₁ ^ 2 := by ring
        _ = 1 := hab⟩
    have hA1Y : IsCoprime (A₁ * (A₀ * F ^ 2 + B₀)) V₁ := hA1V1.mul_left hYV1
    obtain ⟨a, b, hab⟩ := hA1Y
    rw [hid] at hab
    refine ⟨a * P, b + a * X * V₁, ?_⟩
    calc
      a * P * P + (b + a * X * V₁) * V₁ = a * (P ^ 2 + X * V₁ ^ 2) + b * V₁ := by ring
      _ = 1 := hab
  · intro hP
    have hP2 : IsCoprime (P ^ 2) V₁ := hP.pow_left
    obtain ⟨a, b, hab⟩ := hP2
    have hA1Y : IsCoprime (A₁ * (A₀ * F ^ 2 + B₀)) V₁ := by
      refine ⟨a, b - a * X * V₁, ?_⟩
      rw [hid]
      calc
        a * (P ^ 2 + X * V₁ ^ 2) + (b - a * X * V₁) * V₁ = a * P ^ 2 + b * V₁ := by ring
        _ = 1 := hab
    have hYV1 : IsCoprime (A₀ * F ^ 2 + B₀) V₁ := IsCoprime.of_mul_left_right hA1Y
    exact hY_M0.mul_right hYV1.pow_right

/-- If `IsCoprime M (badModQuad A₀ B₀)` (or `IsCoprime M S` with `badModQuad A₀ B₀ ∣ S`),
then `IsCoprime M A₀`. -/
theorem isCoprime_A0_of_isCoprime_badMod {A₀ B₀ M S : K[X]} (hA₀ : A₀ ≠ 0)
    (hS : badModQuad A₀ B₀ ∣ S) (hMS : IsCoprime M S) :
    IsCoprime M A₀ := by
  obtain ⟨_, _, _, hfac, _⟩ := quad_decomp_spec (B₀ := B₀) hA₀
  obtain ⟨q, hq⟩ := hS
  rw [hq] at hMS
  have hMbad : IsCoprime M (badModQuad A₀ B₀) := hMS.of_mul_right_left
  unfold badModQuad quadM0 at hMbad
  have hMM0 : IsCoprime M (quadA1 A₀ * quadE A₀) := hMbad.of_mul_right_left
  have hMA1 : IsCoprime M (quadA1 A₀) := hMM0.of_mul_right_left
  have hME : IsCoprime M (quadE A₀) := hMM0.of_mul_right_right
  rw [hfac]
  exact hMA1.mul_right hME.pow_right

/-- Admissible congruence class modulo `S` inside `polyBox K γ n`:
polynomials `F ∈ congrClass K γ n S R₀` whose quadratic value `A₀ * F² + B₀` is coprime
to `badModQuad A₀ B₀`. -/
def admissibleClass (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ : K[X]) (γ : K) (n : ℕ) (S R₀ : K[X]) : Finset K[X] :=
  (congrClass K γ n S R₀).filter fun F => IsCoprime (A₀ * F ^ 2 + B₀) (badModQuad A₀ B₀)

/-- When `quadV1 A₀ B₀ ∣ S` and `IsCoprime (A₀ * R₀² + B₀) (badModQuad A₀ B₀)`,
every element of `congrClass K γ n S R₀` is automatically admissible. -/
theorem admissibleClass_eq_congrClass {A₀ B₀ : K[X]} (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀)
    (γ : K) (n : ℕ) {S R₀ : K[X]} (hV1 : quadV1 A₀ B₀ ∣ S)
    (hadm : IsCoprime (A₀ * R₀ ^ 2 + B₀) (badModQuad A₀ B₀)) :
    admissibleClass K A₀ B₀ γ n S R₀ = congrClass K γ n S R₀ := by
  obtain ⟨_, hA1sq, _, hfac, hUV⟩ := quad_decomp_spec (B₀ := B₀) hA₀
  have hR₀_P : IsCoprime (quadM0 A₀ * R₀ + quadU1 A₀ B₀) (quadV1 A₀ B₀) :=
    (isCoprime_quad_badMod_iff hcop hfac hA1sq hUV).mp hadm
  ext F
  simp only [admissibleClass, Finset.mem_filter, and_iff_left_iff_imp]
  intro hF
  have hS_dvd : S ∣ (F - R₀) := (Finset.mem_filter.mp hF).2
  have hV1_dvd : quadV1 A₀ B₀ ∣ ((quadM0 A₀ * R₀ + quadU1 A₀ B₀) -
      (quadM0 A₀ * F + quadU1 A₀ B₀)) := by
    have hdiff : (quadM0 A₀ * R₀ + quadU1 A₀ B₀) - (quadM0 A₀ * F + quadU1 A₀ B₀) =
        -(quadM0 A₀ * (F - R₀)) := by ring
    rw [hdiff]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (hV1.trans hS_dvd) _)
  exact (isCoprime_quad_badMod_iff hcop hfac hA1sq hUV).mpr (isCoprime_of_dvd_sub hR₀_P hV1_dvd)

end BadModAndAdmissible

/-! ### Section 3: Long Congruence-Class Möbius Decay for General Quadratics -/

section GeneralCongruenceDecay

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- Explicit threshold `N₀` for a given quadratic `A₀ * F² + B₀` (with decomposition `M₀, U₁, V₁`). -/
def generalOuterN0OfDeg (dM dU dV : ℕ) : ℕ :=
  max (2 ^ 36) (4 * max dU (max dM dV) + 8)

/-- Canonical threshold `N₀` for `A₀ * F² + B₀`. -/
def generalOuterN0 (A₀ B₀ : K[X]) : ℕ :=
  generalOuterN0OfDeg (quadM0 A₀).natDegree (quadU1 A₀ B₀).natDegree (quadV1 A₀ B₀).natDegree

omit [CharP K 2] in
/-- Exact linear-shift reduction from `congrClass K γ n M_cong G₀` to
`congrClass K (M₀.lc * γ) (n + deg M₀) (monicPart (M₀ * M_cong)) (M₀ * G₀ + U₁)`. -/
theorem finAvg_congrClass_linear_shift {γ : K} (hγ : γ ≠ 0) {n : ℕ}
    {M₀ U₁ M_cong G₀ : K[X]} (hM₀ : M₀ ≠ 0) (hM_cong : M_cong ≠ 0)
    (hU₁ : U₁.natDegree < n + M₀.natDegree) (f : K[X] → ℝ) :
    finAvg (congrClass K γ n M_cong G₀) (fun F => f (M₀ * F + U₁)) =
      finAvg (congrClass K (M₀.leadingCoeff * γ) (n + M₀.natDegree)
        (monicPart (M₀ * M_cong)) (M₀ * G₀ + U₁)) f := by
  set γ_P : K := M₀.leadingCoeff * γ
  have hγ_P : γ_P ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.mpr hM₀) hγ
  set n_P : ℕ := n + M₀.natDegree
  set M_P : K[X] := monicPart (M₀ * M_cong)
  set R_P : K[X] := M₀ * G₀ + U₁
  have hMM_ne : M₀ * M_cong ≠ 0 := mul_ne_zero hM₀ hM_cong
  have hmaps : ∀ F ∈ congrClass K γ n M_cong G₀, M₀ * F + U₁ ∈ congrClass K γ_P n_P M_P R_P := by
    intro F hF
    obtain ⟨hFbox, hFdvd⟩ := Finset.mem_filter.mp hF
    obtain ⟨hFdeg, hFlc⟩ := (mem_polyBox hγ).mp hFbox
    have hF0 : F ≠ 0 := ne_zero_of_mem_polyBox hγ hFbox
    have hMF0 : M₀ * F ≠ 0 := mul_ne_zero hM₀ hF0
    have hMFdeg : (M₀ * F).natDegree = n_P := by
      rw [natDegree_mul hM₀ hF0, hFdeg]; omega
    have hMFlc : (M₀ * F).leadingCoeff = γ_P := by
      rw [leadingCoeff_mul, hFlc]
    have hUlt : U₁.degree < (M₀ * F).degree := by
      by_cases hU0 : U₁ = 0
      · rw [hU0, degree_zero, degree_eq_natDegree hMF0]; exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree hU0, degree_eq_natDegree hMF0, hMFdeg]; exact_mod_cast hU₁
    have hPbox : M₀ * F + U₁ ∈ polyBox K γ_P n_P := by
      rw [mem_polyBox hγ_P]
      refine ⟨?_, ?_⟩
      · have hd := degree_add_eq_left_of_degree_lt hUlt
        rw [degree_eq_natDegree hMF0, hMFdeg] at hd
        exact natDegree_eq_of_degree_eq_some hd
      · rw [leadingCoeff_add_of_degree_lt' hUlt, hMFlc]
    refine Finset.mem_filter.mpr ⟨hPbox, ?_⟩
    rw [monicPart_dvd_iff hMM_ne, show M₀ * F + U₁ - R_P = M₀ * (F - G₀) by dsimp [R_P]; ring]
    exact mul_dvd_mul_left M₀ hFdvd
  have hinj : ∀ F₁ ∈ congrClass K γ n M_cong G₀, ∀ F₂ ∈ congrClass K γ n M_cong G₀,
      M₀ * F₁ + U₁ = M₀ * F₂ + U₁ → F₁ = F₂ := by
    intro F₁ _ F₂ _ heq
    exact mul_left_cancel₀ hM₀ (add_right_cancel heq)
  have hsurj : ∀ P ∈ congrClass K γ_P n_P M_P R_P,
      ∃ F ∈ congrClass K γ n M_cong G₀, M₀ * F + U₁ = P := by
    intro P hP
    obtain ⟨hPbox, hPdvd⟩ := Finset.mem_filter.mp hP
    obtain ⟨hPdeg, hPlc⟩ := (mem_polyBox hγ_P).mp hPbox
    have hP0 : P ≠ 0 := ne_zero_of_mem_polyBox hγ_P hPbox
    obtain ⟨Q, hQ⟩ := (monicPart_dvd_iff hMM_ne).mp hPdvd
    set F : K[X] := G₀ + M_cong * Q
    have hPF : M₀ * F + U₁ = P := by
      dsimp only [F]
      have h1 : P = R_P + M₀ * M_cong * Q := eq_add_of_sub_eq' hQ
      rw [h1]
      dsimp only [R_P]
      ring
    have hMF_eq : M₀ * F = P - U₁ := by linear_combination hPF
    have hUlt : (-U₁).degree < P.degree := by
      rw [degree_neg]
      by_cases hU0 : U₁ = 0
      · rw [hU0, degree_zero, degree_eq_natDegree hP0]; exact WithBot.bot_lt_coe _
      · rw [degree_eq_natDegree hU0, degree_eq_natDegree hP0, hPdeg]; exact_mod_cast hU₁
    have hMF_deg_eq : (M₀ * F).degree = (n_P : WithBot ℕ) := by
      rw [hMF_eq, sub_eq_add_neg, degree_add_eq_left_of_degree_lt hUlt,
        degree_eq_natDegree hP0, hPdeg]
    have hMF0 : M₀ * F ≠ 0 := by
      intro h0
      rw [h0, degree_zero] at hMF_deg_eq
      exact WithBot.bot_ne_coe hMF_deg_eq
    have hF0 : F ≠ 0 := right_ne_zero_of_mul hMF0
    have hMF_nat : (M₀ * F).natDegree = n_P := natDegree_eq_of_degree_eq_some hMF_deg_eq
    rw [natDegree_mul hM₀ hF0] at hMF_nat
    have hMF_lc : (M₀ * F).leadingCoeff = γ_P := by
      rw [hMF_eq, sub_eq_add_neg, leadingCoeff_add_of_degree_lt' hUlt, hPlc]
    rw [leadingCoeff_mul] at hMF_lc
    have hFbox : F ∈ polyBox K γ n := by
      rw [mem_polyBox hγ]
      exact ⟨by omega, mul_left_cancel₀ (leadingCoeff_ne_zero.mpr hM₀) hMF_lc⟩
    refine ⟨F, Finset.mem_filter.mpr ⟨hFbox, ⟨Q, by dsimp [F]; ring⟩⟩, hPF⟩
  unfold finAvg
  have hsum : ∑ F ∈ congrClass K γ n M_cong G₀, f (M₀ * F + U₁) =
      ∑ P ∈ congrClass K γ_P n_P M_P R_P, f P :=
    Finset.sum_bij (fun F _ => M₀ * F + U₁) hmaps hinj
      (fun P hP => let ⟨F, hF, hEq⟩ := hsurj P hP; ⟨F, hF, hEq⟩) (fun _ _ => rfl)
  have hcard : (congrClass K γ n M_cong G₀).card =
      (congrClass K γ_P n_P M_P R_P).card :=
    Finset.card_bij (fun F _ => M₀ * F + U₁) hmaps hinj
      (fun P hP => let ⟨F, hF, hEq⟩ := hsurj P hP; ⟨F, hF, hEq⟩)
  rw [hsum, hcard]

/-- Sign-law reduction on any congruence class modulo `M_cong` divisible by `V₁²` with
admissible representative `G₀`:
`|𝔼_{F ∈ class(M_cong, G₀)} μ(A₀ F² + B₀)| =
 |𝔼_{F ∈ class(M_cong, G₀)} ψ(resInf ((M₀ F + U₁) * V₁²) (X * (M₀ F + U₁)'³))|`. -/
theorem abs_finAvg_general_mobius_eq_psi {A₀ B₀ A₁ E U₁ V₁ : K[X]}
    (hA₀ : A₀ = A₁ * E ^ 2) (hA₁ : Squarefree A₁) (hE : E ≠ 0)
    (hUV : A₁ * B₀ = U₁ ^ 2 + X * V₁ ^ 2)
    {γ : K} (hγ : γ ≠ 0) {n : ℕ}
    (hn : max U₁.natDegree V₁.natDegree < (A₁ * E).natDegree + n)
    {M_cong G₀ : K[X]} (hV2 : V₁ ^ 2 ∣ M_cong)
    (hcopG₀ : IsCoprime (A₁ * E * G₀ + U₁) V₁) :
    |finAvg (congrClass K γ n M_cong G₀) (fun F => (CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ))| =
      |finAvg (congrClass K γ n M_cong G₀)
        (fun F => (psi (resInf ((A₁ * E * F + U₁) * V₁ ^ 2)
          (X * (A₁ * E * F + U₁).derivative ^ 3)) : ℝ))| := by
  set M₀ := A₁ * E
  have hM₀ : M₀ ≠ 0 := mul_ne_zero hA₁.ne_zero hE
  set C := congrClass K γ n M_cong G₀
  by_cases hC : C.Nonempty
  · obtain ⟨F₀, hF₀⟩ := hC
    have hPdeg : ∀ F ∈ C, (M₀ * F + U₁).natDegree = M₀.natDegree + n := by
      intro F hF
      have hFbox : F ∈ polyBox K γ n := congrClass_subset_polyBox γ n M_cong G₀ hF
      have hF0 : F ≠ 0 := ne_zero_of_mem_polyBox hγ hFbox
      have hFdeg : F.natDegree = n := ((mem_polyBox hγ).mp hFbox).1
      have hMFdeg : (M₀ * F).natDegree = M₀.natDegree + n := by rw [natDegree_mul hM₀ hF0, hFdeg]
      have hUlt : U₁.natDegree < (M₀ * F).natDegree := by
        rw [hMFdeg]; exact lt_of_le_of_lt (le_max_left _ _) hn
      rw [natDegree_add_eq_left_of_natDegree_lt hUlt, hMFdeg]
    have hVlt₀ : V₁.natDegree < (M₀ * F₀ + U₁).natDegree := by
      rw [hPdeg F₀ hF₀]; exact lt_of_le_of_lt (le_max_right _ _) hn
    have hcop₀ : IsCoprime (M₀ * F₀ + U₁) V₁ := by
      have hdvd : V₁ ∣ ((M₀ * G₀ + U₁) - (M₀ * F₀ + U₁)) := by
        have h1 : (M₀ * G₀ + U₁) - (M₀ * F₀ + U₁) = -(M₀ * (F₀ - G₀)) := by ring
        rw [h1]
        have hF₀dvd : M_cong ∣ (F₀ - G₀) := (Finset.mem_filter.mp hF₀).2
        exact dvd_neg.mpr (dvd_mul_of_dvd_right
          ((dvd_pow_self V₁ (by decide : 2 ≠ 0)).trans (hV2.trans hF₀dvd)) _)
      exact isCoprime_of_dvd_sub hcopG₀ hdvd
    set σ : ℤ := CP20.mobius (A₀ * F₀ ^ 2 + B₀) *
      psi (resInf ((M₀ * F₀ + U₁) * V₁ ^ 2) (X * (M₀ * F₀ + U₁).derivative ^ 3))
    have hσ_abs : |(σ : ℝ)| = 1 := by
      have hsq_mul : Squarefree (A₁ * (A₀ * F₀ ^ 2 + B₀)) :=
        squarefree_mul_quad_of_isCoprime hA₀ hUV hcop₀
      have hsq_Y : Squarefree (A₀ * F₀ ^ 2 + B₀) :=
        hsq_mul.squarefree_of_dvd (dvd_mul_left _ _)
      have hσsq : σ ^ 2 = 1 := by
        dsimp only [σ]
        rw [mul_pow, CP20.mobius_sq hsq_Y, psi_sq_val, mul_one]
      rcases sq_eq_one_iff.mp hσsq with h | h <;> simp [h]
    have hpt : ∀ F ∈ C,
        (CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ) =
          (σ : ℝ) * (psi (resInf ((M₀ * F + U₁) * V₁ ^ 2)
            (X * (M₀ * F + U₁).derivative ^ 3)) : ℝ) := by
      intro F hF
      have hmod12 : V₁ ^ 2 ∣ (F₀ - F) := by
        have h1 : M_cong ∣ (F₀ - G₀) := (Finset.mem_filter.mp hF₀).2
        have h2 : M_cong ∣ (F - G₀) := (Finset.mem_filter.mp hF).2
        have hsub : F₀ - F = (F₀ - G₀) - (F - G₀) := by ring
        rw [hsub]
        exact hV2.trans (dvd_sub h1 h2)
      have hexact := mobius_general_quad_exact hA₀ hA₁ hUV hmod12 hVlt₀
        ((hPdeg F₀ hF₀).trans (hPdeg F hF).symm) hcop₀
      dsimp only at hexact
      have hpsisq : psi (resInf ((M₀ * F + U₁) * V₁ ^ 2) (X * (M₀ * F + U₁).derivative ^ 3)) *
          psi (resInf ((M₀ * F + U₁) * V₁ ^ 2) (X * (M₀ * F + U₁).derivative ^ 3)) = 1 := by
        rw [← sq]; exact psi_sq_val _
      have hint : CP20.mobius (A₀ * F ^ 2 + B₀) =
          σ * psi (resInf ((M₀ * F + U₁) * V₁ ^ 2) (X * (M₀ * F + U₁).derivative ^ 3)) := by
        calc
          CP20.mobius (A₀ * F ^ 2 + B₀)
              = CP20.mobius (A₀ * F ^ 2 + B₀) *
                  (psi (resInf ((M₀ * F + U₁) * V₁ ^ 2) (X * (M₀ * F + U₁).derivative ^ 3)) *
                    psi (resInf ((M₀ * F + U₁) * V₁ ^ 2) (X * (M₀ * F + U₁).derivative ^ 3))) := by
                rw [hpsisq, mul_one]
          _ = (CP20.mobius (A₀ * F ^ 2 + B₀) *
                psi (resInf ((M₀ * F + U₁) * V₁ ^ 2) (X * (M₀ * F + U₁).derivative ^ 3))) *
                psi (resInf ((M₀ * F + U₁) * V₁ ^ 2) (X * (M₀ * F + U₁).derivative ^ 3)) := by ring
          _ = σ * psi (resInf ((M₀ * F + U₁) * V₁ ^ 2) (X * (M₀ * F + U₁).derivative ^ 3)) := by
                rw [← hexact]
      exact_mod_cast hint
    have havg : finAvg C (fun F => (CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ)) =
        (σ : ℝ) * finAvg C (fun F => (psi (resInf ((M₀ * F + U₁) * V₁ ^ 2)
          (X * (M₀ * F + U₁).derivative ^ 3)) : ℝ)) := by
      unfold finAvg
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl hpt
    rw [havg, abs_mul, hσ_abs, one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hC]
    simp [finAvg]

/-- **Explicit super-polynomial Möbius decay on long congruence classes for general quadratics**
(for any explicit decomposition `A₀ = A₁ * E²`, `A₁ * B₀ = U₁² + X * V₁²`, with universal
constant `c = 1 / 20` and explicit threshold `generalOuterN0OfDeg`). -/
theorem general_congruence_mobius_bound_of_decomp {A₀ B₀ A₁ E U₁ V₁ : K[X]}
    (hA₀ : A₀ = A₁ * E ^ 2) (hA₁ : Squarefree A₁) (hE : E ≠ 0)
    (hUV : A₁ * B₀ = U₁ ^ 2 + X * V₁ ^ 2) (hV₁ : V₁ ≠ 0)
    {γ : K} (hγ : γ ≠ 0) {n : ℕ}
    (hn : generalOuterN0OfDeg (A₁ * E).natDegree U₁.natDegree V₁.natDegree ≤ n)
    {M_cong : K[X]} (hM_cong : M_cong.Monic) (hV2 : V₁ ^ 2 ∣ M_cong)
    (hMdeg : M_cong.natDegree ≤ n - outerL0 n)
    (G₀ : K[X]) (hcopG₀ : IsCoprime (A₁ * E * G₀ + U₁) V₁) :
    |finAvg (congrClass K γ n M_cong G₀) (fun F => (CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ))| ≤
      Real.exp (-((1 : ℝ) / 20) * (Real.log (n : ℝ)) ^ 2) := by
  set M₀ := A₁ * E
  have hM₀ : M₀ ≠ 0 := mul_ne_zero hA₁.ne_zero hE
  set dM := M₀.natDegree
  set dU := U₁.natDegree
  set dV := V₁.natDegree
  set D := max dU (max dM dV)
  have hn36 : 2 ^ 36 ≤ n := le_trans (le_max_left _ _) hn
  have hnD : 4 * D + 8 ≤ n := le_trans (le_max_right _ _) hn
  have hdU_le : dU ≤ D := le_max_left _ _
  have hdM_le : dM ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
  have hdV_le : dV ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
  have hn_max : max dU dV < dM + n := by omega
  -- Step 1: reduce `μ(A₀ F² + B₀)` to `ψ(Φ_{V₁²}(P))` via `mobius_general_quad_exact` + shift.
  rw [abs_finAvg_general_mobius_eq_psi hA₀ hA₁ hE hUV hγ hn_max hV2 hcopG₀]
  have hshift := finAvg_congrClass_linear_shift (M₀ := M₀) (U₁ := U₁) (M_cong := M_cong) (G₀ := G₀)
    hγ hM₀ hM_cong.ne_zero (by omega : dU < n + dM)
    (fun P => (psi (resInf (P * V₁ ^ 2) (X * P.derivative ^ 3)) : ℝ))
  change |finAvg (congrClass K γ n M_cong G₀)
      (fun F => (psi (resInf ((M₀ * F + U₁) * V₁ ^ 2)
        (X * (M₀ * F + U₁).derivative ^ 3)) : ℝ))| ≤ _
  rw [hshift]
  -- Step 2: apply `congrClass_psi_W_bound_explicit` with `k = outerK n` and `n_eff = n + dM - dV`.
  obtain ⟨hk3, h2k_le, hk_le_logn, _, hlogn_ge18⟩ := outerK_props hn36
  set k := outerK n
  set n_P := n + dM
  set n_eff := n_P - dV
  set M_P := monicPart (M₀ * M_cong)
  have hM_P_mon : M_P.Monic := monicPart_monic _
  have hM_P_deg : M_P.natDegree = dM + M_cong.natDegree := by
    rw [monicPart_natDegree (mul_ne_zero hM₀ hM_cong.ne_zero), natDegree_mul hM₀ hM_cong.ne_zero]
  have hsub_deg : n_P - M_P.natDegree = n - M_cong.natDegree := by omega
  have hneff_lo : n ≤ 2 * n_eff := by omega
  have hneff_hi : n_eff ≤ 2 * n := by omega
  have hdV_lt : dV < n_P := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn36)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k_ge8_nat : 8 ≤ 2 ^ k :=
    le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk3)
  have h2k_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast h2k_ge8_nat
  -- Verify `2 * (2 * n_eff - 1) ≤ 2^k * (n_P - M_P.natDegree)`.
  have hb_cond : 2 * (2 * n_eff - 1) ≤ 2 ^ k * (n_P - M_P.natDegree) := by
    rw [hsub_deg]
    by_cases hL0_le_n : outerL0 n ≤ n
    · have hL0_le : outerL0 n ≤ n - M_cong.natDegree := by omega
      have hreal_L0 : 12 * (n : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ) ≤ (outerL0 n : ℝ) := Nat.le_ceil _
      have hm_pos : (0 : ℝ) < ((2 ^ k - 1 : ℕ) : ℝ) := by
        have : 1 ≤ 2 ^ k - 1 := by omega
        exact_mod_cast this
      have hm_le_2k : ((2 ^ k - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
        have : 2 ^ k - 1 ≤ 2 ^ k := Nat.sub_le _ _
        exact_mod_cast this
      have h12n_le : 12 * (n : ℝ) ≤ (2 : ℝ) ^ k * (outerL0 n : ℝ) := by
        have h1 := (div_le_iff₀ hm_pos).mp hreal_L0
        nlinarith
      have h12n_nat : 12 * n ≤ 2 ^ k * outerL0 n := by exact_mod_cast h12n_le
      have hmul_le : 2 ^ k * outerL0 n ≤ 2 ^ k * (n - M_cong.natDegree) :=
        Nat.mul_le_mul_left _ hL0_le
      omega
    · have hM0 : M_cong.natDegree = 0 := by omega
      rw [hM0, Nat.sub_zero]
      have hmul : 8 * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n h2k_ge8_nat
      omega
  -- Verify `2 * 4^k + 1 ≤ n_eff` using `4^k ≤ n^(2/3)` and `n^(1/3) ≥ 4096`.
  have h4k_neff : 2 * 4 ^ k + 1 ≤ n_eff := by
    have h2k_le_n13 : (2 : ℝ) ^ k ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
      h2k_le.trans (div_le_self (Real.rpow_nonneg hn_pos.le _) (by linarith))
    have h4k_le : (4 : ℝ) ^ k ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2k_le_n13 2
      have hlhs : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hrhs : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
      rwa [hlhs, hrhs] at hsq
    have hn13_ge : (6 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
      have hn_ge : ((2 : ℝ) ^ 36) ≤ (n : ℝ) := by exact_mod_cast hn36
      have h6_3 : (6 : ℝ) ^ (3 : ℕ) ≤ (2 : ℝ) ^ 36 := by norm_num
      have hpow : (6 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) := h6_3.trans hn_ge
      have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [← Real.rpow_natCast (6 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 6)] at hr
      norm_num at hr
      exact hr
    have hprod : (6 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hn13_ge (Real.rpow_nonneg hn_pos.le ((2 : ℝ) / 3))
      rw [← Real.rpow_add hn_pos] at h1
      norm_num at h1
      exact h1
    have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hreal : (2 * (4 : ℝ) ^ k + 1) * 2 ≤ (n : ℝ) := by linarith
    have hnat : (2 * 4 ^ k + 1) * 2 ≤ n := by exact_mod_cast hreal
    omega
  -- Choose `w = |oddDepthInterval n_eff k| / (k - 1)` and derive `(1/8) * (log n)^2 - 1/8 ≤ w / 2^k`.
  set Nodd := (oddDepthInterval n_eff k).card
  set w := Nodd / (k - 1)
  have hodd_lower : n ≤ 8 * Nodd * 4 ^ k := by
    have h1 : n_eff ≤ 4 * Nodd * 4 ^ k := oddDepthInterval_card_lower (by omega : 2 ≤ k) h4k_neff
    calc
      n ≤ 2 * n_eff := hneff_lo
      _ ≤ 2 * (4 * Nodd * 4 ^ k) := Nat.mul_le_mul_left 2 h1
      _ = 8 * Nodd * 4 ^ k := by ring
  have hcard_w : (k - 1) * w ≤ Nodd := Nat.mul_div_le Nodd (k - 1)
  have h8k_le : (8 : ℝ) ^ k ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
    have hcube := pow_le_pow_left₀ (by positivity) h2k_le 3
    have hlhs : ((2 : ℝ) ^ k) ^ 3 = (8 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hrhs : ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) ^ 3 =
        (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
      rw [div_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le]
      norm_num
    rwa [hlhs, hrhs] at hcube
  have hw_plus_one : (1 : ℝ) / 8 * (Real.log (n : ℝ)) ^ 2 ≤ ((w : ℝ) + 1) / (2 : ℝ) ^ k := by
    have hdiv_lt : Nodd < (w + 1) * (k - 1) := by
      have h := Nat.lt_div_mul_add (a := Nodd) (b := k - 1) (by omega)
      have heq : (w + 1) * (k - 1) = (Nodd / (k - 1)) * (k - 1) + (k - 1) := by dsimp only [w]; ring
      omega
    have hdiv_lt' : Nodd < (w + 1) * k :=
      lt_of_lt_of_le hdiv_lt (Nat.mul_le_mul_left (w + 1) (Nat.sub_le k 1))
    have hn_le_nat : n ≤ 8 * ((w + 1) * k) * 4 ^ k :=
      hodd_lower.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hdiv_lt'.le))
    have hn_le_real : (n : ℝ) ≤ 8 * ((w : ℝ) + 1) * (k : ℝ) * (4 : ℝ) ^ k := by
      have h : (n : ℝ) ≤ ((8 * ((w + 1) * k) * 4 ^ k : ℕ) : ℝ) := by exact_mod_cast hn_le_nat
      push_cast at h
      linarith
    have h8_split : (4 : ℝ) ^ k * (2 : ℝ) ^ k = (8 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    have h1 : (n : ℝ) ≤ 8 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) * (k : ℝ) * (8 : ℝ) ^ k := by
      calc
        (n : ℝ) ≤ 8 * ((w : ℝ) + 1) * (k : ℝ) * (4 : ℝ) ^ k := hn_le_real
        _ = 8 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) * (k : ℝ) * ((4 : ℝ) ^ k * (2 : ℝ) ^ k) := by
              field_simp
        _ = 8 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) * (k : ℝ) * (8 : ℝ) ^ k := by rw [h8_split]
    have h2 : 8 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) * (k : ℝ) * (8 : ℝ) ^ k ≤
        8 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) * Real.log (n : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) := by
      have hcoef : 0 ≤ 8 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) := by positivity
      have hprod : (k : ℝ) * (8 : ℝ) ^ k ≤ Real.log (n : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) :=
        mul_le_mul hk_le_logn h8k_le (by positivity) hlogn_pos.le
      have := mul_le_mul_of_nonneg_left hprod hcoef
      linarith
    have h3 : (n : ℝ) ≤
        8 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) * Real.log (n : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) :=
      h1.trans h2
    have h4 : (Real.log (n : ℝ)) ^ 2 ≤ 8 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) := by
      have hlogn_ne : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hmul := mul_le_mul_of_nonneg_right h3
        (show (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) by positivity)
      have hrhs_simp :
          8 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) * Real.log (n : ℝ) *
              ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) =
            8 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) := by
        field_simp
      have hlhs_simp : (n : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) = (Real.log (n : ℝ)) ^ 2 := by
        field_simp
      rw [hlhs_simp, hrhs_simp] at hmul
      exact hmul
    linarith
  have hw_div_ge : (1 : ℝ) / 8 * (Real.log (n : ℝ)) ^ 2 - 1 / 8 ≤ (w : ℝ) / (2 : ℝ) ^ k := by
    have hinv_le : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hsplit : ((w : ℝ) + 1) / (2 : ℝ) ^ k = (w : ℝ) / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k := by
      rw [add_div]
    linarith
  have hγ_P : M₀.leadingCoeff * γ ≠ 0 := mul_ne_zero (leadingCoeff_ne_zero.mpr hM₀) hγ
  have hV2_ne : V₁ ^ 2 ≠ 0 := pow_ne_zero 2 hV₁
  have hV2_deg : (V₁ ^ 2).natDegree = 2 * dV := natDegree_pow V₁ 2
  have hexpl := congrClass_psi_W_bound_explicit (K := K) hγ_P hdV_lt (by omega : 2 ≤ k)
    hM_P_mon hV2_ne hV2_deg (M₀ * G₀ + U₁) hb_cond hcard_w
  refine hexpl.trans ?_
  have hq_ge2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by
    have : 2 ≤ Fintype.card K := by
      rw [card_eq_two_pow_finrank]
      exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (finrankTwo_pos K))
    exact_mod_cast this
  have hlogq_ge : (1 : ℝ) / 2 ≤ Real.log (Fintype.card K : ℝ) :=
    one_half_le_log_two.trans (Real.log_le_log (by norm_num) hq_ge2)
  have hbase_pos : (0 : ℝ) < (k : ℝ) * (Fintype.card K : ℝ) ^ (-(w : ℤ)) := by positivity
  rw [Real.rpow_def_of_pos hbase_pos]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul hk_pos.ne' (by positivity), Real.log_zpow, Int.cast_neg, Int.cast_natCast,
    zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  have hlogk_le_2k : Real.log (k : ℝ) ≤ (2 : ℝ) ^ k := by
    have h1 : Real.log (k : ℝ) ≤ (k : ℝ) := by
      have := Real.log_le_sub_one_of_pos hk_pos; linarith
    have h2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    exact h1.trans h2
  have hdiv_logk : Real.log (k : ℝ) / (2 : ℝ) ^ k ≤ 1 :=
    (div_le_one (by positivity)).mpr hlogk_le_2k
  have hsplit : (Real.log (k : ℝ) + -(w : ℝ) * Real.log (Fintype.card K : ℝ)) / (2 : ℝ) ^ k =
      Real.log (k : ℝ) / (2 : ℝ) ^ k - ((w : ℝ) / (2 : ℝ) ^ k) * Real.log (Fintype.card K : ℝ) := by
    ring
  rw [hsplit]
  have hmul_logq : ((1 : ℝ) / 8 * (Real.log (n : ℝ)) ^ 2 - 1 / 8) * (1 / 2) ≤
      ((w : ℝ) / (2 : ℝ) ^ k) * Real.log (Fintype.card K : ℝ) :=
    mul_le_mul hw_div_ge hlogq_ge (by norm_num) (by nlinarith)
  nlinarith

/-- **Explicit long congruence-class Möbius decay for general inseparable quadratics**
(using the canonical decomposition `quadM0`, `quadU1`, `quadV1` with universal constant `c = 1 / 20`). -/
theorem general_congruence_mobius_bound_explicit {A₀ B₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2)
    {γ : K} (hγ : γ ≠ 0) {n : ℕ} (hn : generalOuterN0 A₀ B₀ ≤ n)
    {M_cong : K[X]} (hM_cong : M_cong.Monic) (hV2 : quadV1 A₀ B₀ ^ 2 ∣ M_cong)
    (hMdeg : M_cong.natDegree ≤ n - outerL0 n)
    (G₀ : K[X]) (hcopG₀ : IsCoprime (quadM0 A₀ * G₀ + quadU1 A₀ B₀) (quadV1 A₀ B₀)) :
    |finAvg (congrClass K γ n M_cong G₀) (fun F => (CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ))| ≤
      Real.exp (-((1 : ℝ) / 20) * (Real.log (n : ℝ)) ^ 2) := by
  obtain ⟨_, hA1sq, hE, hfac, hUV⟩ := quad_decomp_spec (B₀ := B₀) hA₀
  have hV1 : quadV1 A₀ B₀ ≠ 0 := quadV1_ne_zero hA₀ hnonsq
  exact general_congruence_mobius_bound_of_decomp hfac hA1sq hE hUV hV1 hγ hn hM_cong hV2 hMdeg
    G₀ hcopG₀

/-- **Main Theorem 1: Super-polynomial Möbius decay on long congruence classes for general
inseparable quadratics `Y = A₀ F² + B₀`** (`general_congruence_mobius_bound`):
for fixed `A₀ ≠ 0`, `IsCoprime A₀ B₀`, `¬ ∃ R, A₀ * B₀ = R ^ 2`, there exist `c > 0` and `N₀ : ℕ`
such that for all `n ≥ N₀`, `γ ≠ 0`, monic `M_cong` with `quadV1 A₀ B₀ ^ 2 ∣ M_cong` and
`M_cong.natDegree ≤ n - outerL0 n`, and every admissible `G₀` (`IsCoprime (M₀ * G₀ + U₁) V₁`),
`|𝔼_{F ∈ class(M_cong, G₀)} μ(A₀ F² + B₀)| ≤ exp(-c * (log n)²)`! -/
theorem general_congruence_mobius_bound {A₀ B₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (_hcop : IsCoprime A₀ B₀) (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ {γ : K}, γ ≠ 0 →
        ∀ {M_cong : K[X]}, M_cong.Monic → quadV1 A₀ B₀ ^ 2 ∣ M_cong →
          M_cong.natDegree ≤ n - outerL0 n →
          ∀ G₀ : K[X], IsCoprime (quadM0 A₀ * G₀ + quadU1 A₀ B₀) (quadV1 A₀ B₀) →
            |finAvg (congrClass K γ n M_cong G₀)
              (fun F => (CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ))| ≤
              Real.exp (-c * (Real.log (n : ℝ)) ^ 2) :=
  ⟨(1 : ℝ) / 20, by norm_num, generalOuterN0 A₀ B₀, fun _ hn _ hγ _ hM hV2 hdeg G₀ hcopG₀ =>
    general_congruence_mobius_bound_explicit hA₀ hnonsq hγ hn hM hV2 hdeg G₀ hcopG₀⟩

/-- `RatFunc K` non-square variant of `general_congruence_mobius_bound`. -/
theorem general_congruence_mobius_bound_ratFunc {A₀ B₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀)
    (hnonsq : ¬ ∃ q : RatFunc K,
      algebraMap K[X] (RatFunc K) B₀ / algebraMap K[X] (RatFunc K) A₀ = q ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ {γ : K}, γ ≠ 0 →
        ∀ {M_cong : K[X]}, M_cong.Monic → quadV1 A₀ B₀ ^ 2 ∣ M_cong →
          M_cong.natDegree ≤ n - outerL0 n →
          ∀ G₀ : K[X], IsCoprime (quadM0 A₀ * G₀ + quadU1 A₀ B₀) (quadV1 A₀ B₀) →
            |finAvg (congrClass K γ n M_cong G₀)
              (fun F => (CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ))| ≤
              Real.exp (-c * (Real.log (n : ℝ)) ^ 2) := by
  obtain ⟨⟨u₀, v₀⟩, hdecomp, _⟩ := exists_unique_quad_decomp A₀ B₀
  have hns : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2 := fun h =>
    hnonsq ((exists_sq_mul_iff_div_isSquare_fractionRing (F := RatFunc K) hA₀ hdecomp).mp h)
  exact general_congruence_mobius_bound hA₀ hcop hns

end GeneralCongruenceDecay

/-! ### Section 4: Outer-Range Short-Divisor Coefficient Decay for General Quadratics -/

section GeneralOuterCoeffDecay

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- Explicit CRT representative solving `R ≡ r₁ (mod M)` and `R ≡ r₂ (mod S)` when `IsCoprime M S`. -/
def crtPoly (M S r₁ r₂ : K[X]) : K[X] :=
  if h : IsCoprime M S then
    h.choose_spec.choose * S * r₁ + h.choose * M * r₂
  else 0

omit [Fintype K] [CharP K 2] in
theorem crtPoly_spec {M S : K[X]} (hcop : IsCoprime M S) (r₁ r₂ : K[X]) :
    M ∣ (crtPoly M S r₁ r₂ - r₁) ∧ S ∣ (crtPoly M S r₁ r₂ - r₂) := by
  unfold crtPoly
  rw [dite_eq_left hcop]
  set a := hcop.choose
  set b := hcop.choose_spec.choose
  have hab : a * M + b * S = 1 := hcop.choose_spec.choose_spec
  constructor
  · refine ⟨a * (r₂ - r₁), ?_⟩
    have h1 : b * S = 1 - a * M := by linear_combination hab
    calc
      b * S * r₁ + a * M * r₂ - r₁
          = (1 - a * M) * r₁ + a * M * r₂ - r₁ := by rw [h1]
      _ = M * (a * (r₂ - r₁)) := by ring
  · refine ⟨b * (r₁ - r₂), ?_⟩
    have h2 : a * M = 1 - b * S := by linear_combination hab
    calc
      b * S * r₁ + a * M * r₂ - r₂
          = b * S * r₁ + (1 - b * S) * r₂ - r₂ := by rw [h2]
      _ = S * (b * (r₁ - r₂)) := by ring

omit [Fintype K] [CharP K 2] in
theorem crtPoly_dvd_iff {M S r₁ r₂ F : K[X]} (hcop : IsCoprime M S) :
    M ∣ (F - r₁) ∧ S ∣ (F - r₂) ↔ (M * S) ∣ (F - crtPoly M S r₁ r₂) := by
  obtain ⟨h1, h2⟩ := crtPoly_spec hcop r₁ r₂
  constructor
  · rintro ⟨hM, hS⟩
    have hM' : M ∣ (F - crtPoly M S r₁ r₂) := by
      have heq : F - crtPoly M S r₁ r₂ = (F - r₁) - (crtPoly M S r₁ r₂ - r₁) := by ring
      rw [heq]; exact dvd_sub hM h1
    have hS' : S ∣ (F - crtPoly M S r₁ r₂) := by
      have heq : F - crtPoly M S r₁ r₂ = (F - r₂) - (crtPoly M S r₁ r₂ - r₂) := by ring
      rw [heq]; exact dvd_sub hS h2
    exact hcop.mul_dvd hM' hS'
  · intro hMS
    have hM' : M ∣ (F - crtPoly M S r₁ r₂) := (dvd_mul_right M S).trans hMS
    have hS' : S ∣ (F - crtPoly M S r₁ r₂) := (dvd_mul_left S M).trans hMS
    exact ⟨by
      have heq : F - r₁ = (F - crtPoly M S r₁ r₂) + (crtPoly M S r₁ r₂ - r₁) := by ring
      rw [heq]; exact dvd_add hM' h1,
      by
      have heq : F - r₂ = (F - crtPoly M S r₁ r₂) + (crtPoly M S r₁ r₂ - r₂) := by ring
      rw [heq]; exact dvd_add hS' h2⟩

/-- Class-averaged short-divisor Möbius coefficient at explicit divisor degree `j`:
`𝔼_{F ∈ congrClass K γ n S f₀} [μ(A₀ F² + B₀) * B_j(A₀ F² + B₀)]`. -/
def generalOuterCoeffAtDeg (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ : K[X]) (γ : K) (n : ℕ) (S f₀ : K[X]) (j : ℕ) : ℝ :=
  finAvg (congrClass K γ n S f₀) fun F =>
    (CP20.mobius (A₀ * F ^ 2 + B₀) * CP20.Divisor.B (A₀ * F ^ 2 + B₀) j : ℝ)

/-- Class-averaged outer-range folding coefficient indexed by `d ≤ m = n - deg S`
(corresponding to short divisor degree `j = (n - deg S) - d`). -/
def generalOuterCoeff (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ : K[X]) (γ : K) (n : ℕ) (S f₀ : K[X]) (d : ℕ) : ℝ :=
  generalOuterCoeffAtDeg K A₀ B₀ γ n S f₀ (n - S.natDegree - d)

/-- Exact CRT decomposition of `generalOuterCoeffAtDeg` as an average over monic moduli `M`
of degree `j` of `μ(M)` times the long congruence-class average of `μ(A₀ F² + B₀)` modulo
`M * monicPart S`. -/
theorem generalOuterCoeffAtDeg_eq_avg_congrClass {A₀ B₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀)
    {γ : K} (hγ : γ ≠ 0) {n j : ℕ} {S f₀ : K[X]}
    (hS0 : S ≠ 0) (hbad : badModQuad A₀ B₀ ∣ S)
    (hadm : IsCoprime (A₀ * f₀ ^ 2 + B₀) S)
    (hj : j + S.natDegree ≤ n) :
    generalOuterCoeffAtDeg K A₀ B₀ γ n S f₀ j =
      finAvg (CP20.Divisor.monics K j) fun M =>
        if Squarefree M ∧ IsCoprime M S then
          (CP20.mobius M : ℝ) *
            finAvg (congrClass K γ n (M * monicPart S)
              (crtPoly M S (quadRootMod A₀ B₀ M) f₀))
              (fun F => (CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ))
        else 0 := by
  obtain ⟨_, hA1sq, _, hfac, hUV⟩ := quad_decomp_spec (B₀ := B₀) hA₀
  have hS_deg_le : S.natDegree ≤ n := by omega
  have hY_cop_S : ∀ F ∈ congrClass K γ n S f₀, IsCoprime (A₀ * F ^ 2 + B₀) S := by
    intro F hF
    have hFdvd : S ∣ (F - f₀) := (Finset.mem_filter.mp hF).2
    have hdiff : S ∣ ((A₀ * f₀ ^ 2 + B₀) - (A₀ * F ^ 2 + B₀)) := by
      have hid : (A₀ * f₀ ^ 2 + B₀) - (A₀ * F ^ 2 + B₀) = -(A₀ * (F + f₀) * (F - f₀)) := by ring
      rw [hid]
      exact dvd_neg.mpr (dvd_mul_of_dvd_right hFdvd _)
    exact isCoprime_of_dvd_sub hadm hdiff
  have hY_ne_zero : ∀ F ∈ congrClass K γ n S f₀, A₀ * F ^ 2 + B₀ ≠ 0 := by
    intro F hF
    have hcopS : IsCoprime (A₀ * F ^ 2 + B₀) S := hY_cop_S F hF
    obtain ⟨q, hq⟩ := hbad
    rw [hq] at hcopS
    have hcopBad : IsCoprime (A₀ * F ^ 2 + B₀) (badModQuad A₀ B₀) := hcopS.of_mul_right_left
    have hcopP : IsCoprime (quadM0 A₀ * F + quadU1 A₀ B₀) (quadV1 A₀ B₀) :=
      (isCoprime_quad_badMod_iff hcop hfac hA1sq hUV).mp hcopBad
    have hsq_mul : Squarefree (quadA1 A₀ * (A₀ * F ^ 2 + B₀)) :=
      squarefree_mul_quad_of_isCoprime hfac hUV hcopP
    exact (hsq_mul.squarefree_of_dvd (dvd_mul_left _ _)).ne_zero
  unfold generalOuterCoeffAtDeg finAvg
  rw [card_congrClass hγ hS0 hS_deg_le f₀, CP20.Divisor.card_monics]
  have hswap :
      (∑ F ∈ congrClass K γ n S f₀,
          (CP20.mobius (A₀ * F ^ 2 + B₀) * CP20.Divisor.B (A₀ * F ^ 2 + B₀) j : ℝ)) =
        ∑ M ∈ CP20.Divisor.monics K j,
          (CP20.mobius M : ℝ) *
            ∑ F ∈ (congrClass K γ n S f₀).filter (fun F => M ∣ (A₀ * F ^ 2 + B₀)),
              (CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ) := by
    calc
      (∑ F ∈ congrClass K γ n S f₀,
          (CP20.mobius (A₀ * F ^ 2 + B₀) * CP20.Divisor.B (A₀ * F ^ 2 + B₀) j : ℝ))
          = ∑ F ∈ congrClass K γ n S f₀, ∑ M ∈ CP20.Divisor.monics K j,
              if M ∣ (A₀ * F ^ 2 + B₀) then
                (CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ) * (CP20.mobius M : ℝ)
              else 0 := by
              refine Finset.sum_congr rfl fun F hF => ?_
              rw [B_eq_sum_monics (hY_ne_zero F hF) j, Int.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun M _ => ?_
              split_ifs <;> simp
      _ = ∑ M ∈ CP20.Divisor.monics K j, ∑ F ∈ congrClass K γ n S f₀,
            if M ∣ (A₀ * F ^ 2 + B₀) then
              (CP20.mobius M : ℝ) * (CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ)
            else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun F _ => ?_
            split_ifs <;> ring
      _ = ∑ M ∈ CP20.Divisor.monics K j,
            (CP20.mobius M : ℝ) *
              ∑ F ∈ (congrClass K γ n S f₀).filter (fun F => M ∣ (A₀ * F ^ 2 + B₀)),
                (CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ) := by
            refine Finset.sum_congr rfl fun M _ => ?_
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun F _ => ?_
            split_ifs <;> ring
  rw [hswap]
  have hpow_split : ((Fintype.card K ^ (n - S.natDegree) : ℕ) : ℝ) =
      ((Fintype.card K ^ (n - (j + S.natDegree)) : ℕ) : ℝ) * ((Fintype.card K ^ j : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← pow_add, show n - (j + S.natDegree) + j = n - S.natDegree by omega]
  rw [hpow_split, ← div_div]
  congr 1
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun M hM => ?_
  obtain ⟨hMmon, hMdeg⟩ := CP20.Divisor.mem_monics.mp hM
  dsimp only
  by_cases hcond : Squarefree M ∧ IsCoprime M S
  · rw [ite_eq_left hcond]
    obtain ⟨hMsq, hMcopS⟩ := hcond
    have hMcopA0 : IsCoprime M A₀ := isCoprime_A0_of_isCoprime_badMod hA₀ hbad hMcopS
    have hMS0 : M * monicPart S ≠ 0 := mul_ne_zero hMmon.ne_zero (monicPart_monic S).ne_zero
    have hMS_deg : (M * monicPart S).natDegree = j + S.natDegree := by
      rw [natDegree_mul hMmon.ne_zero (monicPart_monic S).ne_zero, hMdeg, monicPart_natDegree hS0]
    have hfilt_eq : (congrClass K γ n S f₀).filter (fun F => M ∣ (A₀ * F ^ 2 + B₀)) =
        congrClass K γ n (M * monicPart S) (crtPoly M S (quadRootMod A₀ B₀ M) f₀) := by
      ext F
      simp only [congrClass, Finset.mem_filter]
      rw [and_assoc, and_congr_right_iff]
      intro _
      rw [dvd_quad_iff_dvd_sub_quadRootMod hMmon hMsq hMcopA0 F, and_comm,
        crtPoly_dvd_iff hMcopS]
      have hassoc : Associated (M * monicPart S) (M * S) :=
        Associated.mul_left M (monicPart_associated hS0)
      exact hassoc.dvd_iff_dvd_left.symm
    have hcard_eq : (congrClass K γ n (M * monicPart S)
        (crtPoly M S (quadRootMod A₀ B₀ M) f₀)).card = Fintype.card K ^ (n - (j + S.natDegree)) := by
      rw [card_congrClass hγ hMS0 (by omega : (M * monicPart S).natDegree ≤ n), hMS_deg]
    rw [hfilt_eq, hcard_eq, ← div_eq_mul_inv, mul_div_assoc]
  · rw [ite_eq_right hcond]
    by_cases hMsq : Squarefree M
    · have hnotcop : ¬ IsCoprime M S := fun hc => hcond ⟨hMsq, hc⟩
      have hempty : (congrClass K γ n S f₀).filter (fun F => M ∣ (A₀ * F ^ 2 + B₀)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro F hF hMdvd
        apply hnotcop
        obtain ⟨a, b, hab⟩ := hY_cop_S F hF
        obtain ⟨q, hq⟩ := hMdvd
        exact ⟨a * q, b, by rw [hq] at hab; linear_combination hab⟩
      rw [hempty, Finset.sum_empty, mul_zero, zero_mul]
    · rw [CP20.mobius_of_not_squarefree hMsq, Int.cast_zero, zero_mul, zero_mul]

/-- **Explicit outer-range short-divisor coefficient bound at arbitrary degree `j`**
(universal constant `c = 1 / 20`, threshold `generalOuterN0 A₀ B₀`):
for any admissible boundary class `f₀ mod S` (`S ≠ 0`, `badModQuad A₀ B₀ ∣ S`,
`IsCoprime (A₀ * f₀² + B₀) S`), whenever `j + S.natDegree ≤ n - outerL0 n`,
`|generalOuterCoeffAtDeg K A₀ B₀ γ n S f₀ j| ≤ exp(-(1/20) * (log n)²)`. -/
theorem general_outer_coeff_at_deg_bound_explicit {A₀ B₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀) (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2)
    {γ : K} (hγ : γ ≠ 0) {n j : ℕ} (hn : generalOuterN0 A₀ B₀ ≤ n)
    {S f₀ : K[X]} (hS0 : S ≠ 0) (hbad : badModQuad A₀ B₀ ∣ S)
    (hadm : IsCoprime (A₀ * f₀ ^ 2 + B₀) S)
    (hj : j + S.natDegree ≤ n - outerL0 n) :
    |generalOuterCoeffAtDeg K A₀ B₀ γ n S f₀ j| ≤
      Real.exp (-((1 : ℝ) / 20) * (Real.log (n : ℝ)) ^ 2) := by
  obtain ⟨_, hA1sq, _, hfac, hUV⟩ := quad_decomp_spec (B₀ := B₀) hA₀
  have hj_le_n : j + S.natDegree ≤ n := le_trans hj (Nat.sub_le _ _)
  rw [generalOuterCoeffAtDeg_eq_avg_congrClass hA₀ hcop hγ hS0 hbad hadm hj_le_n]
  refine (abs_finAvg_le_finAvg_abs _ _).trans ?_
  have hmon_ne : (CP20.Divisor.monics K j).Nonempty := by
    rw [← Finset.card_pos, CP20.Divisor.card_monics]
    exact pow_pos Fintype.card_pos _
  have hV2_S : quadV1 A₀ B₀ ^ 2 ∣ S :=
    (dvd_mul_left (quadV1 A₀ B₀ ^ 2) (quadM0 A₀)).trans hbad
  have hf0_P : IsCoprime (quadM0 A₀ * f₀ + quadU1 A₀ B₀) (quadV1 A₀ B₀) := by
    obtain ⟨q, hq⟩ := hbad
    have hcopBad : IsCoprime (A₀ * f₀ ^ 2 + B₀) (badModQuad A₀ B₀) := by
      rw [hq] at hadm; exact hadm.of_mul_right_left
    exact (isCoprime_quad_badMod_iff hcop hfac hA1sq hUV).mp hcopBad
  have hpoint : ∀ M ∈ CP20.Divisor.monics K j,
      |if Squarefree M ∧ IsCoprime M S then
          (CP20.mobius M : ℝ) *
            finAvg (congrClass K γ n (M * monicPart S)
              (crtPoly M S (quadRootMod A₀ B₀ M) f₀))
              (fun F => (CP20.mobius (A₀ * F ^ 2 + B₀) : ℝ))
        else 0| ≤ Real.exp (-((1 : ℝ) / 20) * (Real.log (n : ℝ)) ^ 2) := by
    intro M hM
    obtain ⟨hMmon, hMdeg⟩ := CP20.Divisor.mem_monics.mp hM
    split_ifs with hcond
    · obtain ⟨hMsq, hMcopS⟩ := hcond
      rw [abs_mul]
      have hmu_abs : |(CP20.mobius M : ℝ)| = 1 := by
        rcases sq_eq_one_iff.mp (CP20.mobius_sq hMsq) with h | h <;> simp [h]
      rw [hmu_abs, one_mul]
      have hMS_mon : (M * monicPart S).Monic := hMmon.mul (monicPart_monic S)
      have hV2_MS : quadV1 A₀ B₀ ^ 2 ∣ (M * monicPart S) :=
        dvd_mul_of_dvd_right ((dvd_monicPart_iff hS0).mpr hV2_S) M
      have hMS_deg : (M * monicPart S).natDegree ≤ n - outerL0 n := by
        rw [natDegree_mul hMmon.ne_zero (monicPart_monic S).ne_zero, hMdeg, monicPart_natDegree hS0]
        exact hj
      set R_comb := crtPoly M S (quadRootMod A₀ B₀ M) f₀
      have hcop_R : IsCoprime (quadM0 A₀ * R_comb + quadU1 A₀ B₀) (quadV1 A₀ B₀) := by
        have hS_diff : S ∣ (R_comb - f₀) := (crtPoly_spec hMcopS _ _).2
        have hV1_diff : quadV1 A₀ B₀ ∣ ((quadM0 A₀ * f₀ + quadU1 A₀ B₀) -
            (quadM0 A₀ * R_comb + quadU1 A₀ B₀)) := by
          have hid : (quadM0 A₀ * f₀ + quadU1 A₀ B₀) - (quadM0 A₀ * R_comb + quadU1 A₀ B₀) =
              -(quadM0 A₀ * (R_comb - f₀)) := by ring
          rw [hid]
          exact dvd_neg.mpr (dvd_mul_of_dvd_right
            ((dvd_pow_self (quadV1 A₀ B₀) (by decide : 2 ≠ 0)).trans (hV2_S.trans hS_diff)) _)
        exact isCoprime_of_dvd_sub hf0_P hV1_diff
      exact general_congruence_mobius_bound_explicit hA₀ hnonsq hγ hn hMS_mon hV2_MS hMS_deg
        R_comb hcop_R
    · rw [abs_zero]
      exact (Real.exp_pos _).le
  exact (finAvg_le_finAvg hpoint).trans (le_of_eq (finAvg_const hmon_ne _))

/-- For `n ≥ 2 ^ 36`, `outerL0 n` is strictly positive. -/
theorem outerL0_pos {n : ℕ} (hn : 2 ^ 36 ≤ n) : 1 ≤ outerL0 n := by
  obtain ⟨hk3, _, _, _, _⟩ := outerK_props hn
  have h2k_ge8 : 8 ≤ 2 ^ outerK n :=
    le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk3)
  have hm_pos : (0 : ℝ) < ((2 ^ outerK n - 1 : ℕ) : ℝ) := by
    have : 1 ≤ 2 ^ outerK n - 1 := by omega
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  have hdiv_pos : (0 : ℝ) < 12 * (n : ℝ) / ((2 ^ outerK n - 1 : ℕ) : ℝ) := by positivity
  exact Nat.ceil_pos.mpr hdiv_pos

/-- **Explicit outer-range folding coefficient decay (`general_outer_coeff_bound_explicit`)**:
on a fixed admissible boundary class `f₀ mod S` (`badModQuad A₀ B₀ ∣ S`), for all
`outerL0 n ≤ d ≤ m` (where `m = n - S.natDegree`),
`|generalOuterCoeff K A₀ B₀ γ n S f₀ d| ≤ exp(-(1/20) * (log n)²)`. -/
theorem general_outer_coeff_bound_explicit {A₀ B₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀) (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2)
    {γ : K} (hγ : γ ≠ 0) {n d : ℕ} (hn : generalOuterN0 A₀ B₀ ≤ n)
    {S f₀ : K[X]} (hS0 : S ≠ 0) (hbad : badModQuad A₀ B₀ ∣ S)
    (hadm : IsCoprime (A₀ * f₀ ^ 2 + B₀) S)
    (hd_lo : outerL0 n ≤ d) (hd_hi : d ≤ n - S.natDegree) :
    |generalOuterCoeff K A₀ B₀ γ n S f₀ d| ≤
      Real.exp (-((1 : ℝ) / 20) * (Real.log (n : ℝ)) ^ 2) := by
  have hL0_pos : 1 ≤ outerL0 n := outerL0_pos (le_trans (le_max_left _ _) hn)
  unfold generalOuterCoeff
  exact general_outer_coeff_at_deg_bound_explicit hA₀ hcop hnonsq hγ hn hS0 hbad hadm (by omega)

/-- **Main Theorem 2: General quadratic outer-range folding coefficient decay
(`general_outer_coeff_bound`)**:
for fixed `A₀ ≠ 0`, `IsCoprime A₀ B₀`, `¬ ∃ R, A₀ * B₀ = R ^ 2`, and fixed admissible boundary
class `f₀ mod S` (`S ≠ 0`, `badModQuad A₀ B₀ ∣ S`, `IsCoprime (A₀ * f₀² + B₀) S`), there exist
`c > 0` and `N₀ : ℕ` such that for all `n ≥ N₀`, `γ ≠ 0`, and all `d` in
`outerL0 n + S.natDegree ≤ d ≤ n - S.natDegree`,
`|generalOuterCoeff K A₀ B₀ γ n S f₀ d| ≤ exp(-c * (log n)²)`. -/
theorem general_outer_coeff_bound {A₀ B₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀) (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ {γ : K}, γ ≠ 0 →
        ∀ {S f₀ : K[X]}, S ≠ 0 → badModQuad A₀ B₀ ∣ S →
          IsCoprime (A₀ * f₀ ^ 2 + B₀) S →
          ∀ d : ℕ, outerL0 n + S.natDegree ≤ d → d ≤ n - S.natDegree →
            |generalOuterCoeff K A₀ B₀ γ n S f₀ d| ≤
              Real.exp (-c * (Real.log (n : ℝ)) ^ 2) :=
  ⟨(1 : ℝ) / 20, by norm_num, generalOuterN0 A₀ B₀,
    fun _ hn _ hγ _ _ hS0 hbad hadm _ hd_lo hd_hi =>
      general_outer_coeff_bound_explicit hA₀ hcop hnonsq hγ hn hS0 hbad hadm (by omega) hd_hi⟩

/-- Specialization of `general_outer_coeff_bound` directly to `S = badModQuad A₀ B₀`. -/
theorem general_outer_coeff_bound_badMod {A₀ B₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀) (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ {γ : K}, γ ≠ 0 →
        ∀ f₀ : K[X], IsCoprime (A₀ * f₀ ^ 2 + B₀) (badModQuad A₀ B₀) →
          ∀ d : ℕ, outerL0 n + (badModQuad A₀ B₀).natDegree ≤ d →
            d ≤ n - (badModQuad A₀ B₀).natDegree →
            |generalOuterCoeff K A₀ B₀ γ n (badModQuad A₀ B₀) f₀ d| ≤
              Real.exp (-c * (Real.log (n : ℝ)) ^ 2) := by
  obtain ⟨c, hc, N₀, hbound⟩ := general_outer_coeff_bound hA₀ hcop hnonsq
  exact ⟨c, hc, N₀, fun n hn γ hγ f₀ hadm d hd_lo hd_hi =>
    hbound n hn hγ (badModQuad_ne_zero hA₀ hnonsq) dvd_rfl hadm d hd_lo hd_hi⟩

/-- Full-degree-offset variant (`j = n - d`) for `outerL0 n + S.natDegree ≤ d ≤ n`. -/
theorem general_outer_coeff_full_deg_bound {A₀ B₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀) (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ {γ : K}, γ ≠ 0 →
        ∀ {S f₀ : K[X]}, S ≠ 0 → badModQuad A₀ B₀ ∣ S →
          IsCoprime (A₀ * f₀ ^ 2 + B₀) S →
          ∀ d : ℕ, outerL0 n + S.natDegree ≤ d → d ≤ n →
            |generalOuterCoeffAtDeg K A₀ B₀ γ n S f₀ (n - d)| ≤
              Real.exp (-c * (Real.log (n : ℝ)) ^ 2) :=
  ⟨(1 : ℝ) / 20, by norm_num, generalOuterN0 A₀ B₀,
    fun _ hn _ hγ _ _ hS0 hbad hadm _ hd_lo hd_hi =>
      general_outer_coeff_at_deg_bound_explicit hA₀ hcop hnonsq hγ hn hS0 hbad hadm (by omega)⟩

end GeneralOuterCoeffDecay

end BHQ4

#print axioms BHQ4.diffOp_phiW_eq_critical
#print axioms BHQ4.mobius_high_diff_residue_W
#print axioms BHQ4.inner_sum_psi_V0_W_eq_zero
#print axioms BHQ4.congrClass_psi_W_bound_explicit
#print axioms BHQ4.card_congrClass
#print axioms BHQ4.isCoprime_quad_badMod_iff
#print axioms BHQ4.admissibleClass_eq_congrClass
#print axioms BHQ4.general_congruence_mobius_bound_of_decomp
#print axioms BHQ4.general_congruence_mobius_bound_explicit
#print axioms BHQ4.general_congruence_mobius_bound
#print axioms BHQ4.general_congruence_mobius_bound_ratFunc
#print axioms BHQ4.generalOuterCoeffAtDeg_eq_avg_congrClass
#print axioms BHQ4.general_outer_coeff_at_deg_bound_explicit
#print axioms BHQ4.general_outer_coeff_bound_explicit
#print axioms BHQ4.general_outer_coeff_bound
#print axioms BHQ4.general_outer_coeff_bound_badMod
#print axioms BHQ4.general_outer_coeff_full_deg_bound
