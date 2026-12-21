import BHQ4.KloostermanInterface
import BHQ4.SignLaw
import BHQ4.HighDiff
import BHQ4.Folding
import CP20.Monics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Outer-range Möbius exponential decay on long congruence classes (CP20-Q4 §5B, eqs. (10)–(15))

This module formalizes CP20-Q4 §5B directly in Lean:

1. **Denominator-free geometric expansion and `k`-fold differenced residue**
   (`mobius_high_diff_residue`, eqs. (12)–(14)):
   For `G ∈ polyBox K γ n` (`γ ≠ 0`), monic `M` of degree `b < n`, and same-parity
   odd-depth basis vectors `X_s = M * X^(n - b - s)`, the `k`-fold finite difference
   `diffOp k (fun F => resInf F (X * F.derivative ^ 3)) G H`
   annihilates all orders `r < 2^k - 1` (by binary popcount) and all orders
   `r ≥ 2^k` (by degree `< -1`), isolates the unique permutation `π = 1` at
   `r = 2^k - 1` via strict rearrangement, and becomes a nonzero `K`-linear
   functional `x ↦ c * x` (`c ≠ 0`) along `H_0 = C x * X_{s_0}`.
   Character orthogonality (`sum_psi_mul_eq_zero`) then forces the inner
   `V_0`-average to vanish identically.

2. **Long congruence-class Möbius decay** (`congruence_mobius_bound_explicit`,
   `congruence_mobius_bound_eq10`, eq. (10)):
   Substituting the inner cancellation into `HighDiff.iter_cauchy_schwarz_vanish_bound`
   gives the explicit finite bound
   `|𝔼_{F ∈ class(G, M)} μ(F^2 + X)| ≤ (k * |K|^(-w))^(2^(-k))`
   and, choosing `k = ⌊log_2(n^(1/3) / log n)⌋`, `L_0 = ⌈12n / (2^k - 1)⌉`,
   the unconditional super-polynomial decay `≤ exp(-c * (log n)^2)` for all
   `n ≥ 2^36` (with explicit constant `c = 1/10`).

3. **Outer-range coefficient decay** (`outer_coeff_bound_eq15`, eq. (15)):
   For `a_d = 𝔼_{F ∈ polyBox K γ n} [μ(F^2 + X) * B_{n-d}(F^2 + X)]`,
   combining short-modulus exact equidistribution (`Folding.card_polyBox_dvd_sq_add_X`)
   with `congruence_mobius_bound_eq10` yields
   `|a_d| ≤ exp(-c * (log n)^2)` for all `L_0 ≤ d ≤ n`.
-/

noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid

namespace BHQ4

/-! ### Section 1: Purely algebraic properties of `resInf` -/

section ResInfAlgebra

variable {K : Type} [Field K]

theorem resInf_C_mul {D : K[X]} (hD : D ≠ 0) (c : K) (A : K[X]) :
    resInf D (C c * A) = c * resInf D A := by
  symm
  rw [← atInfinity_iff_eq_resInf hD]
  obtain ⟨R, hd, hdeg, hc⟩ := atInfinity_resInf hD A
  refine ⟨C c * R, ?_, ?_, ?_⟩
  · rw [← mul_sub]
    exact dvd_mul_of_dvd_right hd (C c)
  · by_cases hc0 : c = 0
    · subst hc0
      simp only [map_zero, zero_mul, degree_zero]
      exact WithBot.bot_lt_coe D.natDegree
    · rw [degree_mul, degree_C hc0, zero_add]
      exact hdeg
  · rw [coeff_C_mul, hc]
    ring

theorem resInf_sum {ι : Type*} {D : K[X]} (hD : D ≠ 0) (s : Finset ι) (f : ι → K[X]) :
    resInf D (∑ i ∈ s, f i) = ∑ i ∈ s, resInf D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [resInf_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, resInf_add hD, ih]

/-- Denominator cancellation for `resInf`: multiplying numerator and denominator
by a nonzero polynomial `E` leaves the residue at infinity unchanged. -/
theorem resInf_mul_cancel {D E : K[X]} (hD : D ≠ 0) (hE : E ≠ 0) (A : K[X]) :
    resInf (E * D) (E * A) = resInf D A := by
  symm
  have hED : E * D ≠ 0 := mul_ne_zero hE hD
  rw [← atInfinity_iff_eq_resInf hED]
  obtain ⟨R, hd, hdeg, hc⟩ := atInfinity_resInf hD A
  by_cases hD0 : D.natDegree = 0
  · have hR0 : R = 0 := by
      rw [hD0] at hdeg
      by_contra hne
      have hge : (0 : WithBot ℕ) ≤ R.degree := by
        rw [degree_eq_natDegree hne]
        exact_mod_cast Nat.zero_le _
      exact (not_lt_of_ge hge) hdeg
    subst hR0
    rw [coeff_zero] at hc
    have hr0 : resInf D A = 0 := by
      have := mul_eq_zero.mp hc.symm
      exact this.resolve_left (leadingCoeff_ne_zero.mpr hD)
    refine ⟨0, ?_, ?_, ?_⟩
    · rw [sub_zero] at hd ⊢
      exact mul_dvd_mul_left E hd
    · rw [degree_zero]
      exact WithBot.bot_lt_coe (E * D).natDegree
    · rw [coeff_zero, hr0, mul_zero]
  · have hDpos : 0 < D.natDegree := Nat.pos_of_ne_zero hD0
    obtain ⟨hnat, htop⟩ := CP20.Roots.top_product (G := E) hDpos hdeg
    refine ⟨E * R, ?_, ?_, ?_⟩
    · rw [← mul_sub]
      exact mul_dvd_mul_left E hd
    · rw [natDegree_mul hE hD, Nat.add_comm E.natDegree D.natDegree]
      rw [mul_comm E R]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast hnat)
    · rw [natDegree_mul hE hD, Nat.add_comm E.natDegree D.natDegree,
        mul_comm E R, htop, hc, leadingCoeff_mul]
      ring

/-- If `A = 0` or `A.natDegree + 1 < D.natDegree` (i.e. `deg(A/D) < -1`), then `resInf D A = 0`. -/
theorem resInf_eq_zero_of_natDegree_add_one_lt {D A : K[X]} (hD : D ≠ 0)
    (h : A = 0 ∨ A.natDegree + 1 < D.natDegree) :
    resInf D A = 0 := by
  rcases h with rfl | hlt
  · exact resInf_zero D
  · symm
    rw [← atInfinity_iff_eq_resInf hD]
    refine ⟨A, by simp, ?_, ?_⟩
    · exact degree_le_natDegree.trans_lt (by exact_mod_cast (show A.natDegree < D.natDegree by omega))
    · rw [mul_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- If `A ≠ 0` and `A.natDegree + 1 = D.natDegree` (i.e. `deg(A/D) = -1`),
then `resInf D A = A.leadingCoeff / D.leadingCoeff`. -/
theorem resInf_of_natDegree_add_one_eq {D A : K[X]} (hD : D ≠ 0) (hA : A ≠ 0)
    (heq : A.natDegree + 1 = D.natDegree) :
    resInf D A = A.leadingCoeff / D.leadingCoeff := by
  symm
  rw [← atInfinity_iff_eq_resInf hD]
  refine ⟨A, by simp, ?_, ?_⟩
  · rw [degree_eq_natDegree hA]
    exact_mod_cast (show A.natDegree < D.natDegree by omega)
  · rw [show D.natDegree - 1 = A.natDegree by omega, coeff_natDegree,
      mul_div_cancel₀ _ (leadingCoeff_ne_zero.mpr hD)]

end ResInfAlgebra

/-! ### Section 2: Denominator-free expansion, odd-depth spans, and `mobius_high_diff_residue` (eqs. (12)–(14)) -/

section HighDiffResidue

variable {K : Type} [Field K] [CharP K 2]

/-- Pure polynomial geometric-series identity in characteristic two:
`G^(m+1) = (G + Y) * ∑_{r=0}^m G^(m-r) * Y^r + Y^(m+1)`. -/
theorem char2_geom_poly_id {R : Type*} [CommRing R] [CharP R 2] (G Y : R) (m : ℕ) :
    G ^ (m + 1) =
      (G + Y) * (∑ r ∈ Finset.range (m + 1), G ^ (m - r) * Y ^ r) + Y ^ (m + 1) := by
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero, pow_one,
      mul_one]
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, mul_add]
    have hsplit : ∑ r ∈ Finset.range (m + 1), G ^ (m + 1 - r) * Y ^ r =
        G * ∑ r ∈ Finset.range (m + 1), G ^ (m - r) * Y ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [show m + 1 - r = (m - r) + 1 by omega, pow_succ', mul_assoc]
    rw [hsplit]
    have hih := congrArg (G * ·) ih
    rw [← pow_succ', mul_add] at hih
    have h1 : (G + Y) * (G * ∑ r ∈ Finset.range (m + 1), G ^ (m - r) * Y ^ r) =
        G * ((G + Y) * ∑ r ∈ Finset.range (m + 1), G ^ (m - r) * Y ^ r) := by ring
    rw [h1]
    have hcancel : G * Y ^ (m + 1) + G * Y ^ (m + 1) = 0 := CharTwo.add_self_eq_zero _
    have hcancel2 : Y ^ (m + 1 + 1) + Y ^ (m + 1 + 1) = 0 := CharTwo.add_self_eq_zero _
    calc
      G ^ (m + 1 + 1)
          = G * ((G + Y) * ∑ r ∈ Finset.range (m + 1), G ^ (m - r) * Y ^ r) +
              G * Y ^ (m + 1) := hih
      _ = G * ((G + Y) * ∑ r ∈ Finset.range (m + 1), G ^ (m - r) * Y ^ r) +
            G * Y ^ (m + 1) + (Y ^ (m + 1 + 1) + Y ^ (m + 1 + 1)) := by rw [hcancel2, add_zero]
      _ = G * ((G + Y) * ∑ r ∈ Finset.range (m + 1), G ^ (m - r) * Y ^ r) +
            (G + Y) * Y ^ (m + 1) + Y ^ (m + 1 + 1) := by
              rw [pow_succ']
              ring

/-- Basis vector of odd depth `s` relative to modulus `M` and degree `n`:
`X_s = M * X^(n - deg M - s)`. -/
def oddDepthBasis (M : K[X]) (n s : ℕ) : K[X] :=
  M * X ^ (n - M.natDegree - s)

omit [CharP K 2] in
theorem oddDepthBasis_monic {M : K[X]} (hM : M.Monic) (n s : ℕ) :
    (oddDepthBasis M n s).Monic :=
  hM.mul (monic_X_pow _)

omit [CharP K 2] in
theorem oddDepthBasis_ne_zero {M : K[X]} (hM : M.Monic) (n s : ℕ) :
    oddDepthBasis M n s ≠ 0 :=
  (oddDepthBasis_monic hM n s).ne_zero

omit [CharP K 2] in
theorem oddDepthBasis_natDegree {M : K[X]} (hM : M.Monic) {n s : ℕ}
    (hMn : M.natDegree ≤ n) (hs : s ≤ n - M.natDegree) :
    (oddDepthBasis M n s).natDegree = n - s := by
  unfold oddDepthBasis
  rw [natDegree_mul hM.ne_zero (pow_ne_zero _ X_ne_zero), natDegree_X_pow]
  omega

/-- Finite `K`-linear span of `{oddDepthBasis M n s | s ∈ B}` inside `K[X]`. -/
def oddDepthSpan (K : Type) [Field K] [Fintype K] [CharP K 2]
    (M : K[X]) (n : ℕ) (B : Finset ℕ) : Finset K[X] :=
  Finset.univ.image fun c : ↥B → K => ∑ s : ↥B, C (c s) * oddDepthBasis M n s.1

theorem mem_oddDepthSpan_iff [Fintype K] {M : K[X]} {n : ℕ} {B : Finset ℕ} {H : K[X]} :
    H ∈ oddDepthSpan K M n B ↔
      ∃ c : ↥B → K, H = ∑ s : ↥B, C (c s) * oddDepthBasis M n s.1 := by
  simp only [oddDepthSpan, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

omit [CharP K 2] in
theorem oddDepthSpan_eval_injective {M : K[X]} (hM : M.Monic) {n : ℕ} {B : Finset ℕ}
    (hB : ∀ s ∈ B, s ≤ n - M.natDegree) :
    Function.Injective (fun c : ↥B → K => ∑ s : ↥B, C (c s) * oddDepthBasis M n s.1) := by
  intro c₁ c₂ heq
  dsimp only at heq
  have hfactor : ∀ c : ↥B → K,
      ∑ s : ↥B, C (c s) * oddDepthBasis M n s.1 =
        M * ∑ s : ↥B, C (c s) * X ^ (n - M.natDegree - s.1) := by
    intro c
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold oddDepthBasis
    ring
  rw [hfactor c₁, hfactor c₂] at heq
  have hpoly := mul_left_cancel₀ hM.ne_zero heq
  funext s₀
  have hcoeff := congrArg (fun P : K[X] => P.coeff (n - M.natDegree - s₀.1)) hpoly
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at hcoeff
  have hsimp : ∀ c : ↥B → K,
      (∑ s : ↥B, if n - M.natDegree - s₀.1 = n - M.natDegree - s.1 then c s else 0) = c s₀ := by
    intro c
    rw [Finset.sum_eq_single s₀]
    · simp
    · intro s _ hsne
      have hs0_le := hB s₀.1 s₀.2
      have hs_le := hB s.1 s.2
      have hneq : n - M.natDegree - s₀.1 ≠ n - M.natDegree - s.1 := by
        intro h
        apply hsne
        ext
        omega
      simp [hneq]
    · intro h; exact (h (Finset.mem_univ s₀)).elim
  rw [hsimp c₁, hsimp c₂] at hcoeff
  exact hcoeff

theorem card_oddDepthSpan [Fintype K] {M : K[X]} (hM : M.Monic) {n : ℕ} {B : Finset ℕ}
    (hB : ∀ s ∈ B, s ≤ n - M.natDegree) :
    (oddDepthSpan K M n B).card = Fintype.card K ^ B.card := by
  rw [oddDepthSpan, Finset.card_image_of_injective _ (oddDepthSpan_eval_injective hM hB),
    Finset.card_univ, Fintype.card_fun, Fintype.card_coe]

theorem zero_mem_oddDepthSpan [Fintype K] (M : K[X]) (n : ℕ) (B : Finset ℕ) :
    (0 : K[X]) ∈ oddDepthSpan K M n B := by
  rw [mem_oddDepthSpan_iff]
  exact ⟨fun _ => 0, by simp⟩

theorem oddDepthSpan_nonempty [Fintype K] (M : K[X]) (n : ℕ) (B : Finset ℕ) :
    (oddDepthSpan K M n B).Nonempty :=
  ⟨0, zero_mem_oddDepthSpan M n B⟩

theorem add_mem_oddDepthSpan [Fintype K] {M : K[X]} {n : ℕ} {B : Finset ℕ} {H₁ H₂ : K[X]}
    (h₁ : H₁ ∈ oddDepthSpan K M n B) (h₂ : H₂ ∈ oddDepthSpan K M n B) :
    H₁ + H₂ ∈ oddDepthSpan K M n B := by
  rw [mem_oddDepthSpan_iff] at h₁ h₂ ⊢
  obtain ⟨c₁, rfl⟩ := h₁
  obtain ⟨c₂, rfl⟩ := h₂
  refine ⟨fun s => c₁ s + c₂ s, ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_add, add_mul]

theorem C_mul_oddDepthBasis_mem_oddDepthSpan [Fintype K] {M : K[X]} {n : ℕ} {B : Finset ℕ}
    {s₀ : ℕ} (hs₀ : s₀ ∈ B) (x : K) :
    C x * oddDepthBasis M n s₀ ∈ oddDepthSpan K M n B := by
  rw [mem_oddDepthSpan_iff]
  refine ⟨fun s => if s.1 = s₀ then x else 0, ?_⟩
  rw [Finset.sum_eq_single (⟨s₀, hs₀⟩ : ↥B)]
  · simp
  · intro s _ hsne
    have hval : s.1 ≠ s₀ := fun h => hsne (Subtype.ext h)
    simp [hval]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem oddDepthSpan_shift_iff [Fintype K] {M : K[X]} {n : ℕ} {B : Finset ℕ}
    {H₁ : K[X]} (h₁ : H₁ ∈ oddDepthSpan K M n B) (H₂ : K[X]) :
    H₂ ∈ oddDepthSpan K M n B ↔ H₂ + H₁ ∈ oddDepthSpan K M n B := by
  constructor
  · intro h₂
    exact add_mem_oddDepthSpan h₂ h₁
  · intro hadd
    have heq : H₂ = (H₂ + H₁) + H₁ := by
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [heq]
    exact add_mem_oddDepthSpan hadd h₁

theorem dvd_of_mem_oddDepthSpan [Fintype K] {M : K[X]} {n : ℕ} {B : Finset ℕ} {H : K[X]}
    (hH : H ∈ oddDepthSpan K M n B) : M ∣ H := by
  rw [mem_oddDepthSpan_iff] at hH
  obtain ⟨c, rfl⟩ := hH
  refine Finset.dvd_sum fun s _ => ?_
  unfold oddDepthBasis
  rw [mul_left_comm]
  exact dvd_mul_right M _

/-- Every nonzero element of `oddDepthSpan K M n B` has `natDegree = n - s` for a unique `s ∈ B`
(namely the minimum depth `s ∈ B` with nonzero coefficient). -/
theorem exists_mem_natDegree_of_mem_oddDepthSpan [Fintype K] {M : K[X]} (hM : M.Monic)
    {n : ℕ} (hMn : M.natDegree ≤ n) {B : Finset ℕ} (hB : ∀ s ∈ B, s ≤ n - M.natDegree)
    {H : K[X]} (hH : H ∈ oddDepthSpan K M n B) (hH0 : H ≠ 0) :
    ∃ s ∈ B, H.natDegree = n - s := by
  rw [mem_oddDepthSpan_iff] at hH
  obtain ⟨c, rfl⟩ := hH
  let supp : Finset ℕ := B.filter fun s => ∃ hs : s ∈ B, c ⟨s, hs⟩ ≠ 0
  have hsupp_ne : supp.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hH0
    refine Finset.sum_eq_zero fun s _ => ?_
    by_contra hne
    have hcs : c s ≠ 0 := by
      intro h0; apply hne; simp [h0]
    have hmem : s.1 ∈ supp := Finset.mem_filter.mpr ⟨s.2, s.2, hcs⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty _ hmem
  set s₀ := supp.min' hsupp_ne
  have hs₀_supp : s₀ ∈ supp := Finset.min'_mem supp hsupp_ne
  have hs₀_B : s₀ ∈ B := (Finset.mem_filter.mp hs₀_supp).1
  have hcs₀ : c ⟨s₀, hs₀_B⟩ ≠ 0 := by
    obtain ⟨_, hs', hc'⟩ := Finset.mem_filter.mp hs₀_supp
    exact hc'
  refine ⟨s₀, hs₀_B, ?_⟩
  let s₀Sub : ↥B := ⟨s₀, hs₀_B⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀Sub)]
  have hdeg_lead : (C (c s₀Sub) * oddDepthBasis M n s₀).degree = ((n - s₀ : ℕ) : WithBot ℕ) := by
    have h0 : C (c s₀Sub) * oddDepthBasis M n s₀ ≠ 0 :=
      mul_ne_zero (C_ne_zero.mpr hcs₀) (oddDepthBasis_ne_zero hM n s₀)
    rw [degree_eq_natDegree h0, natDegree_C_mul hcs₀, oddDepthBasis_natDegree hM hMn (hB s₀ hs₀_B)]
  have hsum_lt : ∀ (T : Finset ↥B), (∀ s ∈ T, (C (c s) * oddDepthBasis M n s.1).degree <
      ((n - s₀ : ℕ) : WithBot ℕ)) →
      (∑ s ∈ T, C (c s) * oddDepthBasis M n s.1).degree < ((n - s₀ : ℕ) : WithBot ℕ) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, degree_zero]
      exact WithBot.bot_lt_coe _
    | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (degree_add_le _ _).trans_lt
        (max_lt (hT a (Finset.mem_insert_self a t))
          (ih fun s hs => hT s (Finset.mem_insert_of_mem hs)))
  have hdeg_rest :
      (∑ s ∈ Finset.univ.erase s₀Sub, C (c s) * oddDepthBasis M n s.1).degree <
        (C (c s₀Sub) * oddDepthBasis M n s₀).degree := by
    rw [hdeg_lead]
    refine hsum_lt _ fun s hs => ?_
    by_cases hcs : c s = 0
    · simp [hcs]
    · have hs_supp : s.1 ∈ supp := Finset.mem_filter.mpr ⟨s.2, s.2, hcs⟩
      have hle : s₀ ≤ s.1 := Finset.min'_le supp s.1 hs_supp
      have hne : s.1 ≠ s₀ := fun h => (Finset.ne_of_mem_erase hs) (Subtype.ext h)
      have hlt : s₀ < s.1 := lt_of_le_of_ne hle (Ne.symm hne)
      have h0 : C (c s) * oddDepthBasis M n s.1 ≠ 0 :=
        mul_ne_zero (C_ne_zero.mpr hcs) (oddDepthBasis_ne_zero hM n s.1)
      rw [degree_eq_natDegree h0, natDegree_C_mul hcs, oddDepthBasis_natDegree hM hMn (hB s.1 s.2)]
      have hs_le := hB s.1 s.2
      exact_mod_cast (show n - s.1 < n - s₀ by omega)
  have hdeg_total := degree_add_eq_left_of_degree_lt hdeg_rest
  rw [hdeg_lead] at hdeg_total
  exact natDegree_eq_of_degree_eq_some hdeg_total

theorem mem_lowDegPoly_of_mem_oddDepthSpan [Fintype K] {M : K[X]} (hM : M.Monic)
    {n : ℕ} (hMn : M.natDegree ≤ n) {B : Finset ℕ} (hB : ∀ s ∈ B, 1 ≤ s ∧ s ≤ n - M.natDegree)
    {H : K[X]} (hH : H ∈ oddDepthSpan K M n B) :
    H ∈ lowDegPoly K n := by
  by_cases hH0 : H = 0
  · subst hH0
    exact zero_mem_lowDegPoly n
  · obtain ⟨s, hsB, hdeg⟩ :=
      exists_mem_natDegree_of_mem_oddDepthSpan hM hMn (fun s hs => (hB s hs).2) hH hH0
    have hs1 := (hB s hsB).1
    have hsle := (hB s hsB).2
    rw [mem_lowDegPoly, degree_eq_natDegree hH0, hdeg]
    exact_mod_cast (show n - s < n by omega)

theorem deriv_rel_of_mem_oddDepthSpan [Fintype K] {M : K[X]} {n : ℕ} {B : Finset ℕ}
    (hB : ∀ s ∈ B, s % 2 = 1 ∧ s ≤ n - M.natDegree)
    {H : K[X]} (hH : H ∈ oddDepthSpan K M n B) :
    X * M * H.derivative =
      (X * M.derivative + (((n - M.natDegree - 1) % 2 : ℕ) : K[X]) * M) * H := by
  rw [mem_oddDepthSpan_iff] at hH
  obtain ⟨c, rfl⟩ := hH
  let c' : ℕ → K := fun s => if hs : s ∈ B then c ⟨s, hs⟩ else 0
  have hsum : ∑ s : ↥B, C (c s) * oddDepthBasis M n s.1 =
      ∑ s ∈ B, C (c' s) * (M * X ^ (n - M.natDegree - s)) := by
    rw [← Finset.sum_coe_sort B (fun s => C (c' s) * (M * X ^ (n - M.natDegree - s)))]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp [c', s.2, oddDepthBasis]
  rw [hsum]
  exact char2_odd_depth_basis_deriv_rel M n M.natDegree B hB c'

/-- Leading degree and leading coefficient of `U = Q_M * G' + P_M * G`
(CP20-Q4 §5B, line 178): for `G ∈ polyBox K γ n` (`γ ≠ 0`), monic `M` of degree `b < n`,
`U.natDegree = n + b` and `U.leadingCoeff = γ`. -/
theorem U_natDegree_and_leadingCoeff [Fintype K] {γ : K} (hγ : γ ≠ 0) {n : ℕ}
    {M G : K[X]} (hM : M.Monic) (hMn : M.natDegree < n) (hG : G ∈ polyBox K γ n) :
    let Q_M : K[X] := X * M
    let P_M : K[X] := X * M.derivative + (((n - M.natDegree - 1) % 2 : ℕ) : K[X]) * M
    let U : K[X] := Q_M * G.derivative + P_M * G
    U.natDegree = n + M.natDegree ∧ U.leadingCoeff = γ := by
  intro Q_M P_M U
  obtain ⟨hGdeg, hGlc⟩ := (mem_polyBox hγ).mp hG
  set b := M.natDegree
  have hG0 : G ≠ 0 := ne_zero_of_mem_polyBox hγ hG
  -- Bound the degree of each of the three summands of `U` by `n + b`.
  have h1_le : (X * M * G.derivative).degree ≤ ((n + b : ℕ) : WithBot ℕ) := by
    have hdG : G.derivative.degree ≤ ((n - 1 : ℕ) : WithBot ℕ) := by
      refine degree_le_natDegree.trans ?_
      exact_mod_cast (natDegree_derivative_le G).trans (by omega)
    have hXM : (X * M).degree = ((1 + b : ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_X, degree_eq_natDegree hM.ne_zero]
      exact_mod_cast rfl
    calc
      (X * M * G.derivative).degree ≤ (X * M).degree + G.derivative.degree := degree_mul_le _ _
      _ ≤ ((1 + b : ℕ) : WithBot ℕ) + ((n - 1 : ℕ) : WithBot ℕ) := by
            rw [hXM]; exact add_le_add le_rfl hdG
      _ = ((n + b : ℕ) : WithBot ℕ) := by exact_mod_cast (show 1 + b + (n - 1) = n + b by omega)
  have h2_le : (X * M.derivative * G).degree ≤ ((n + b : ℕ) : WithBot ℕ) := by
    have hdM : (X * M.derivative).degree ≤ (b : WithBot ℕ) := by
      by_cases hb0 : b = 0
      · have hM1 : M = 1 := hM.natDegree_eq_zero.mp hb0
        rw [hM1, derivative_one, mul_zero, degree_zero]
        exact bot_le
      · have hd' : M.derivative.degree ≤ ((b - 1 : ℕ) : WithBot ℕ) :=
          degree_le_natDegree.trans (by exact_mod_cast (natDegree_derivative_le M).trans (by omega))
        calc
          (X * M.derivative).degree ≤ X.degree + M.derivative.degree := degree_mul_le _ _
          _ ≤ (1 : WithBot ℕ) + ((b - 1 : ℕ) : WithBot ℕ) := by
                rw [degree_X]; exact add_le_add le_rfl hd'
          _ = (b : WithBot ℕ) := by exact_mod_cast (show 1 + (b - 1) = b by omega)
    calc
      (X * M.derivative * G).degree ≤ (X * M.derivative).degree + G.degree := degree_mul_le _ _
      _ ≤ (b : WithBot ℕ) + (n : WithBot ℕ) := by
            rw [degree_eq_natDegree hG0, hGdeg]; exact add_le_add hdM le_rfl
      _ = ((n + b : ℕ) : WithBot ℕ) := by exact_mod_cast (show b + n = n + b by omega)
  have h3_le : ((((n - b - 1) % 2 : ℕ) : K[X]) * M * G).degree ≤ ((n + b : ℕ) : WithBot ℕ) := by
    have hMG : (M * G).degree = ((n + b : ℕ) : WithBot ℕ) := by
      rw [degree_mul, degree_eq_natDegree hM.ne_zero, degree_eq_natDegree hG0, hGdeg]
      exact_mod_cast (show b + n = n + b by omega)
    have hC : ((((n - b - 1) % 2 : ℕ) : K[X])).degree ≤ (0 : WithBot ℕ) := by
      rw [← C_eq_natCast]
      exact degree_C_le
    calc
      ((((n - b - 1) % 2 : ℕ) : K[X]) * M * G).degree
          = ((((n - b - 1) % 2 : ℕ) : K[X]) * (M * G)).degree := by rw [mul_assoc]
      _ ≤ ((((n - b - 1) % 2 : ℕ) : K[X])).degree + (M * G).degree := degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + ((n + b : ℕ) : WithBot ℕ) := by
            rw [hMG]; exact add_le_add hC le_rfl
      _ = ((n + b : ℕ) : WithBot ℕ) := zero_add _
  have hU_eq : U = X * M * G.derivative + X * M.derivative * G +
      (((n - b - 1) % 2 : ℕ) : K[X]) * M * G := by
    dsimp only [U, Q_M, P_M, b]
    ring
  have hU_le : U.degree ≤ ((n + b : ℕ) : WithBot ℕ) := by
    rw [hU_eq]
    exact (degree_add_le _ _).trans (max_le ((degree_add_le _ _).trans (max_le h1_le h2_le)) h3_le)
  -- Compute the coefficient of `X^(n + b)` in each summand.
  have hc1 : (X * M * G.derivative).coeff (n + b) = (n : K) * γ := by
    have hidx : n + b = (n + b - 1) + 1 := by omega
    rw [mul_assoc, hidx, coeff_X_mul]
    have hidx2 : n + b - 1 = b + (n - 1) := by omega
    rw [hidx2, coeff_mul]
    rw [Finset.sum_eq_single (b, n - 1)]
    · rw [show M.coeff b = 1 from by simpa [b] using hM.coeff_natDegree, one_mul,
        coeff_derivative, show n - 1 + 1 = n by omega, ← hGdeg, coeff_natDegree, hGlc]
      dsimp only
      rw [← Nat.cast_add_one, show G.natDegree - 1 + 1 = G.natDegree by omega]
      ring
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp1 : b < p.1
      · rw [coeff_eq_zero_of_natDegree_lt hp1, zero_mul]
      · have hp2 : n - 1 < p.2 := by
          by_contra hle
          apply hne
          ext <;> dsimp <;> omega
        have hd_lt : G.derivative.natDegree < p.2 :=
          lt_of_le_of_lt ((natDegree_derivative_le G).trans (by omega)) hp2
        rw [coeff_eq_zero_of_natDegree_lt hd_lt, mul_zero]
    · intro h
      exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
  have hc2 : (X * M.derivative * G).coeff (n + b) = (b : K) * γ := by
    by_cases hb0 : b = 0
    · have hM1 : M = 1 := hM.natDegree_eq_zero.mp hb0
      rw [hM1, derivative_one, mul_zero, zero_mul, coeff_zero, hb0, Nat.cast_zero, zero_mul]
    · have hidx : n + b = (n + b - 1) + 1 := by omega
      rw [mul_assoc, hidx, coeff_X_mul]
      have hidx2 : n + b - 1 = (b - 1) + n := by omega
      rw [hidx2, coeff_mul]
      rw [Finset.sum_eq_single (b - 1, n)]
      · rw [coeff_derivative, show b - 1 + 1 = b by omega,
          show M.coeff b = 1 from by simpa [b] using hM.coeff_natDegree, one_mul,
          ← hGdeg, coeff_natDegree, hGlc]
        dsimp only
        rw [← Nat.cast_add_one, show b - 1 + 1 = b by omega]
      · intro p hp hne
        rw [Finset.mem_antidiagonal] at hp
        by_cases hp2 : n < p.2
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : G.natDegree < p.2), mul_zero]
        · have hp1 : b - 1 < p.1 := by
            by_contra hle
            apply hne
            ext <;> dsimp <;> omega
          have hd_lt : M.derivative.natDegree < p.1 :=
            lt_of_le_of_lt ((natDegree_derivative_le M).trans (by omega)) hp1
          rw [coeff_eq_zero_of_natDegree_lt hd_lt, zero_mul]
      · intro h
        exact (h (Finset.mem_antidiagonal.mpr rfl)).elim
  have hc3 : ((((n - b - 1) % 2 : ℕ) : K[X]) * M * G).coeff (n + b) =
      (((n - b - 1) % 2 : ℕ) : K) * γ := by
    rw [mul_assoc, ← C_eq_natCast, coeff_C_mul]
    have hMG : (M * G).coeff (n + b) = γ := by
      have hdegMG : (M * G).natDegree = n + b := by
        rw [natDegree_mul hM.ne_zero hG0, hGdeg]; omega
      rw [← hdegMG, coeff_natDegree, leadingCoeff_mul, hM.leadingCoeff, one_mul, hGlc]
    rw [hMG]
  have hU_coeff : U.coeff (n + b) = γ := by
    rw [hU_eq, coeff_add, coeff_add, hc1, hc2, hc3, ← add_mul, ← add_mul]
    have hsum_one : ((n : K) + (b : K) + (((n - b - 1) % 2 : ℕ) : K)) = 1 := by
      rw [← CharTwo.natCast_eq_mod (n - b - 1), ← Nat.cast_add, ← Nat.cast_add,
        show n + b + (n - b - 1) = 2 * n - 1 by omega,
        CharTwo.natCast_eq_mod, show (2 * n - 1) % 2 = 1 by omega, Nat.cast_one]
    rw [hsum_one, one_mul]
  have hU_ge : ((n + b : ℕ) : WithBot ℕ) ≤ U.degree :=
    le_degree_of_ne_zero (by rw [hU_coeff]; exact hγ)
  have hU_deg : U.degree = ((n + b : ℕ) : WithBot ℕ) := le_antisymm hU_le hU_ge
  have hU_nat : U.natDegree = n + b := natDegree_eq_of_degree_eq_some hU_deg
  refine ⟨hU_nat, ?_⟩
  rw [leadingCoeff, hU_nat, hU_coeff]

/-- Denominator-free polynomial expansion of `resInf (G + Y) (X * ((G + Y)')^3)`
when `Y` satisfies the shared logarithmic-derivative relation `Q_M * Y' = P_M * Y`
and `deg Y < n = deg G`. -/
theorem resInf_phi_expansion [Fintype K] {γ : K} (hγ : γ ≠ 0) {n m : ℕ}
    {M G Y : K[X]} (hM : M.Monic) (hG : G ∈ polyBox K γ n)
    (hYdeg : Y ∈ lowDegPoly K n)
    (hYrel : X * M * Y.derivative =
      (X * M.derivative + (((n - M.natDegree - 1) % 2 : ℕ) : K[X]) * M) * Y) :
    let Q_M : K[X] := X * M
    let P_M : K[X] := X * M.derivative + (((n - M.natDegree - 1) % 2 : ℕ) : K[X]) * M
    let U : K[X] := Q_M * G.derivative + P_M * G
    resInf (G + Y) (X * (G + Y).derivative ^ 3) =
      (∑ r ∈ Finset.range (m + 1),
        resInf (Q_M ^ 3 * G ^ (m + 1)) (X * U ^ 3 * G ^ (m - r) * Y ^ r)) +
      resInf (Q_M ^ 3 * G ^ (m + 1) * (G + Y)) (X * U ^ 3 * Y ^ (m + 1)) +
      resInf (Q_M ^ 3)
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
  -- Key characteristic-2 derivative identity: `Q_M * (G + Y)' = U + P_M * (G + Y)`.
  have hQF' : Q_M * (G + Y).derivative = U + P_M * (G + Y) := by
    rw [derivative_add, mul_add, hYrel]
    have hcancel : P_M * G + P_M * G = 0 := CharTwo.add_self_eq_zero _
    calc
      Q_M * G.derivative + P_M * Y
          = Q_M * G.derivative + P_M * Y + (P_M * G + P_M * G) := by rw [hcancel, add_zero]
      _ = (Q_M * G.derivative + P_M * G) + P_M * (G + Y) := by ring
  -- Expand `Q_M^3 * X * ((G+Y)')^3` in characteristic 2.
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
  have hstep1 : resInf (G + Y) (X * (G + Y).derivative ^ 3) =
      resInf (Q_M ^ 3 * (G + Y)) (X * U ^ 3) +
      resInf (Q_M ^ 3)
        (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2)) := by
    rw [← resInf_mul_cancel hF0 hQM30, hcube, resInf_add (mul_ne_zero hQM30 hF0)]
    have hsecond : resInf (Q_M ^ 3 * (G + Y))
        ((G + Y) * (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2))) =
        resInf (Q_M ^ 3)
          (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2)) := by
      rw [mul_comm (Q_M ^ 3) (G + Y), resInf_mul_cancel hQM30 hF0]
    rw [hsecond]
  -- Step 2: expand `resInf (Q_M^3 * (G + Y)) (X * U^3)` via `char2_geom_poly_id`.
  have hstep2 : resInf (Q_M ^ 3 * (G + Y)) (X * U ^ 3) =
      (∑ r ∈ Finset.range (m + 1),
        resInf (Q_M ^ 3 * G ^ (m + 1)) (X * U ^ 3 * G ^ (m - r) * Y ^ r)) +
      resInf (Q_M ^ 3 * G ^ (m + 1) * (G + Y)) (X * U ^ 3 * Y ^ (m + 1)) := by
    have hD1 : Q_M ^ 3 * (G + Y) ≠ 0 := mul_ne_zero hQM30 hF0
    have hD2 : Q_M ^ 3 * G ^ (m + 1) ≠ 0 := mul_ne_zero hQM30 hGm0
    rw [← resInf_mul_cancel hD1 hGm0]
    have hden : G ^ (m + 1) * (Q_M ^ 3 * (G + Y)) = Q_M ^ 3 * G ^ (m + 1) * (G + Y) := by ring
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
    rw [hden, hnum, resInf_add (mul_ne_zero hD2 hF0)]
    have hfirst : resInf (Q_M ^ 3 * G ^ (m + 1) * (G + Y))
        ((G + Y) * ∑ r ∈ Finset.range (m + 1), X * U ^ 3 * G ^ (m - r) * Y ^ r) =
        ∑ r ∈ Finset.range (m + 1),
          resInf (Q_M ^ 3 * G ^ (m + 1)) (X * U ^ 3 * G ^ (m - r) * Y ^ r) := by
      rw [mul_comm (Q_M ^ 3 * G ^ (m + 1)) (G + Y), resInf_mul_cancel hD2 hF0, resInf_sum hD2]
    rw [hfirst]
  rw [hstep1, hstep2]

/-- In characteristic 2, `diffOp k` annihilates constants whenever `1 ≤ k`. -/
theorem diffOp_const_eq_zero {G R : Type*} [AddCommMonoid G] [CommRing R] [CharP R 2]
    {k : ℕ} (hk : 1 ≤ k) (c : R) (x : G) (h : Fin k → G) :
    diffOp k (fun _ => c) x h = 0 := by
  unfold diffOp
  exact char2_sum_finset_eq_zero_of_indep ⟨0, hk⟩ (fun _ => c) (fun _ _ => rfl)

/-- In characteristic 2, `diffOp k` annihilates every additive map `Λ : G → R` whenever `2 ≤ k`. -/
theorem diffOp_additive_eq_zero {G R : Type*} [AddCommMonoid G] [CommRing R] [CharP R 2]
    {k : ℕ} (hk : 2 ≤ k) (Λ : G → R) (hΛ : ∀ a b, Λ (a + b) = Λ a + Λ b)
    (hΛ0 : Λ 0 = 0) (x : G) (h : Fin k → G) :
    diffOp k Λ x h = 0 := by
  unfold diffOp
  have hsum_map : ∀ S : Finset (Fin k),
      Λ (x + ∑ i ∈ S, h i) = Λ x + ∑ i ∈ S, Λ (h i) := by
    intro S
    rw [hΛ]
    congr 1
    induction S using Finset.induction_on with
    | empty => simp [hΛ0]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hΛ, ih]
  simp_rw [hsum_map, Finset.sum_add_distrib]
  have hconst : ∑ _S : Finset (Fin k), Λ x = 0 :=
    char2_sum_finset_eq_zero_of_indep ⟨0, by omega⟩ (fun _ => Λ x) (fun _ _ => rfl)
  rw [hconst, zero_add]
  have hswap : (∑ S : Finset (Fin k), ∑ i ∈ S, Λ (h i)) =
      ∑ i : Fin k, ∑ S : Finset (Fin k), if i ∈ S then Λ (h i) else 0 := by
    calc
      (∑ S : Finset (Fin k), ∑ i ∈ S, Λ (h i))
          = ∑ S : Finset (Fin k), ∑ i : Fin k, if i ∈ S then Λ (h i) else 0 := by
              refine Finset.sum_congr rfl fun S _ => ?_
              rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ i : Fin k, ∑ S : Finset (Fin k), if i ∈ S then Λ (h i) else 0 := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_eq_zero fun i _ => ?_
  -- Pick `j ≠ i` (exists since `2 ≤ k`).
  let j : Fin k := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hji : j ≠ i := by
    dsimp only [j]
    split_ifs with hi0
    · intro heq
      have := congrArg Fin.val heq
      dsimp at this; omega
    · intro heq
      have := congrArg Fin.val heq
      dsimp at this; omega
  refine char2_sum_finset_eq_zero_of_indep j _ fun S _ => ?_
  have hmem : i ∈ insert j S ↔ i ∈ S := by
    simp [hji.symm]
  exact if_congr hmem rfl rfl

/-- Additivity of `diffOp k` in the function argument. -/
theorem diffOp_add {G R : Type*} [AddCommMonoid G] [AddCommMonoid R]
    (k : ℕ) (f g : G → R) (x : G) (h : Fin k → G) :
    diffOp k (fun y => f y + g y) x h = diffOp k f x h + diffOp k g x h := by
  unfold diffOp
  rw [Finset.sum_add_distrib]

/-- Commuting `diffOp k` with a finite sum of functions. -/
theorem diffOp_finset_sum {ι G R : Type*} [AddCommMonoid G] [AddCommMonoid R]
    (k : ℕ) (s : Finset ι) (f : ι → G → R) (x : G) (h : Fin k → G) :
    diffOp k (fun y => ∑ i ∈ s, f i y) x h = ∑ i ∈ s, diffOp k (f i) x h := by
  unfold diffOp
  rw [Finset.sum_comm]

omit [CharP K 2] in
/-- Commuting `diffOp k` with a linear residue functional `P ↦ resInf D (A * P)`. -/
theorem diffOp_resInf_mul {G : Type*} [AddCommMonoid G]
    (k : ℕ) {D : K[X]} (hD : D ≠ 0) (A : K[X]) (f : G → K[X]) (x : G) (h : Fin k → G) :
    diffOp k (fun y => resInf D (A * f y)) x h =
      resInf D (A * diffOp k f x h) := by
  unfold diffOp
  rw [Finset.mul_sum, resInf_sum hD]

/-- **Critical permanent reduction of the `k`-fold differenced Möbius phase (CP20-Q4 §5B, eqs. (13)–(14))**:
When `k ≥ 2`, `G ∈ polyBox K γ n` (`γ ≠ 0`), `M` is monic of degree `b < n`, and each
increment `H i` lies in `oddDepthSpan K M n (B i)` where every `s ∈ B i` is odd, `s ≤ n - b`,
and `2 * n - 1 < 2 ^ k * s`, then all terms `r < 2^k - 1`, all quadratic/lower terms, and all
tail terms `r ≥ 2^k` vanish identically, leaving the exact critical permanent sum at `r = 2^k - 1`. -/
theorem diffOp_phi_eq_critical [Fintype K] {γ : K} (hγ : γ ≠ 0) {n k : ℕ} (hk : 2 ≤ k)
    {M G : K[X]} (hM : M.Monic) (hMn : M.natDegree < n) (hG : G ∈ polyBox K γ n)
    (B : Fin k → Finset ℕ)
    (hB : ∀ i, ∀ s ∈ B i, s % 2 = 1 ∧ s ≤ n - M.natDegree ∧ 2 * n - 1 < 2 ^ k * s)
    (H : Fin k → K[X]) (hH : ∀ i, H i ∈ oddDepthSpan K M n (B i)) :
    let Q_M : K[X] := X * M
    let P_M : K[X] := X * M.derivative + (((n - M.natDegree - 1) % 2 : ℕ) : K[X]) * M
    let U : K[X] := Q_M * G.derivative + P_M * G
    diffOp k (fun F => resInf F (X * F.derivative ^ 3)) G H =
      ∑ π : Equiv.Perm (Fin k),
        resInf (Q_M ^ 3 * G ^ (2 ^ k))
          (X * U ^ 3 * ∏ i : Fin k, (H (π i)) ^ (2 ^ (i : ℕ))) := by
  intro Q_M P_M U
  set m : ℕ := 2 ^ k - 1 with hm_def
  have hm_succ : m + 1 = 2 ^ k := Nat.sub_add_cancel (Nat.one_le_two_pow)
  set B_all : Finset ℕ := Finset.univ.biUnion B
  have hB_all : ∀ s ∈ B_all, s % 2 = 1 ∧ s ≤ n - M.natDegree ∧ 2 * n - 1 < 2 ^ k * s := by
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
  -- Basic nonvanishing and degree facts for `G`, `Q_M`, `U`.
  have hG0 : G ≠ 0 := ne_zero_of_mem_polyBox hγ hG
  have hGdeg : G.natDegree = n := ((mem_polyBox hγ).mp hG).1
  have hQM0 : Q_M ≠ 0 := mul_ne_zero X_ne_zero hM.ne_zero
  have hQM30 : Q_M ^ 3 ≠ 0 := pow_ne_zero 3 hQM0
  have hQM_deg : Q_M.natDegree = M.natDegree + 1 := by
    dsimp only [Q_M]
    rw [natDegree_mul X_ne_zero hM.ne_zero, natDegree_X, add_comm]
  have hU_props := U_natDegree_and_leadingCoeff hγ hM hMn hG
  have hUdeg : U.natDegree = n + M.natDegree := hU_props.1
  have hUlc : U.leadingCoeff = γ := hU_props.2
  have hU0 : U ≠ 0 := by
    intro h0
    rw [h0, leadingCoeff_zero] at hUlc
    exact hγ hUlc.symm
  have hD_ne : Q_M ^ 3 * G ^ (m + 1) ≠ 0 := mul_ne_zero hQM30 (pow_ne_zero _ hG0)
  -- Expand every summand `I ⊆ Fin k` using `resInf_phi_expansion`, showing the tail vanishes.
  have hterm_eq : ∀ I : Finset (Fin k),
      let Y := ∑ i ∈ I, H i
      resInf (G + Y) (X * (G + Y).derivative ^ 3) =
        (∑ r ∈ Finset.range (m + 1),
          resInf (Q_M ^ 3 * G ^ (m + 1)) (X * U ^ 3 * G ^ (m - r) * Y ^ r)) +
        resInf (Q_M ^ 3)
          (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2)) := by
    intro I
    dsimp only
    set Y := ∑ i ∈ I, H i
    have hYspan : Y ∈ oddDepthSpan K M n B_all := hYI_mem I
    have hYlow : Y ∈ lowDegPoly K n :=
      mem_lowDegPoly_of_mem_oddDepthSpan hM hMn.le hB_all_ge1 hYspan
    have hYrel : Q_M * Y.derivative = P_M * Y :=
      deriv_rel_of_mem_oddDepthSpan (fun s hs => ⟨(hB_all s hs).1, (hB_all s hs).2.1⟩) hYspan
    rw [resInf_phi_expansion (m := m) hγ hM hG hYlow hYrel]
    -- Show the tail `resInf (Q_M^3 * G^(m+1) * (G + Y)) (X * U^3 * Y^(m+1))` vanishes.
    have hGY_mem : G + Y ∈ polyBox K γ n := by
      rw [mem_polyBox_iff_sub] at hG ⊢
      rw [show G + Y - C γ * X ^ n = (G - C γ * X ^ n) + Y by ring]
      exact lowDegPoly_add hG hYlow
    have hGY0 : G + Y ≠ 0 := ne_zero_of_mem_polyBox hγ hGY_mem
    have hGYdeg : (G + Y).natDegree = n := ((mem_polyBox hγ).mp hGY_mem).1
    have htail : resInf (Q_M ^ 3 * G ^ (m + 1) * (G + Y)) (X * U ^ 3 * Y ^ (m + 1)) = 0 := by
      refine resInf_eq_zero_of_natDegree_add_one_lt (mul_ne_zero hD_ne hGY0) ?_
      by_cases hY0 : Y = 0
      · left
        rw [hY0, zero_pow (Nat.succ_ne_zero m), mul_zero]
      · right
        obtain ⟨s, hsB, hYdeg_eq⟩ := exists_mem_natDegree_of_mem_oddDepthSpan hM hMn.le
          (fun s hs => (hB_all s hs).2.1) hYspan hY0
        have hs_cond := hB_all s hsB
        have hden_deg : (Q_M ^ 3 * G ^ (m + 1) * (G + Y)).natDegree =
            3 * (M.natDegree + 1) + (m + 1) * n + n := by
          rw [natDegree_mul hD_ne hGY0, natDegree_mul hQM30 (pow_ne_zero _ hG0),
            natDegree_pow, natDegree_pow, hQM_deg, hGdeg, hGYdeg]
        have hnum_deg : (X * U ^ 3 * Y ^ (m + 1)).natDegree ≤
            1 + 3 * (n + M.natDegree) + (m + 1) * (n - s) := by
          calc
            (X * U ^ 3 * Y ^ (m + 1)).natDegree
                ≤ (X * U ^ 3).natDegree + (Y ^ (m + 1)).natDegree := natDegree_mul_le
            _ ≤ (X.natDegree + (U ^ 3).natDegree) + (m + 1) * Y.natDegree := by
                  exact Nat.add_le_add natDegree_mul_le natDegree_pow_le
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
  -- Rewrite the LHS `diffOp` as a `diffOp` at base `0` of the expanded expression.
  have hdiff_split :
      diffOp k (fun F => resInf F (X * F.derivative ^ 3)) G H =
        (∑ r ∈ Finset.range (m + 1),
          diffOp k (fun Y => resInf (Q_M ^ 3 * G ^ (m + 1)) (X * U ^ 3 * G ^ (m - r) * Y ^ r)) 0 H) +
        diffOp k (fun Y =>
          resInf (Q_M ^ 3)
            (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2))) 0 H := by
    have h1 : diffOp k (fun F => resInf F (X * F.derivative ^ 3)) G H =
        diffOp k (fun Y =>
          (∑ r ∈ Finset.range (m + 1),
            resInf (Q_M ^ 3 * G ^ (m + 1)) (X * U ^ 3 * G ^ (m - r) * Y ^ r)) +
          resInf (Q_M ^ 3)
            (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2))) 0 H := by
      unfold diffOp
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [zero_add]
      exact hterm_eq I
    rw [h1, diffOp_add, diffOp_finset_sum]
  rw [hdiff_split]
  -- Part A: the quadratic/lower polynomial term vanishes under `diffOp k` (`k ≥ 2`).
  have hquad_zero :
      diffOp k (fun Y =>
        resInf (Q_M ^ 3)
          (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2))) 0 H = 0 := by
    have hdecomp : ∀ Y : K[X],
        resInf (Q_M ^ 3)
          (X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G + Y) ^ 2)) =
          resInf (Q_M ^ 3) (X * (U ^ 2 * P_M + U * P_M ^ 2 * G + P_M ^ 3 * G ^ 2)) +
            (resInf (Q_M ^ 3) (X * U * P_M ^ 2 * Y) +
              resInf (Q_M ^ 3) (X * P_M ^ 3 * Y ^ 2)) := by
      intro Y
      rw [CharTwo.add_sq G Y]
      have hpoly : X * (U ^ 2 * P_M + U * P_M ^ 2 * (G + Y) + P_M ^ 3 * (G ^ 2 + Y ^ 2)) =
          X * (U ^ 2 * P_M + U * P_M ^ 2 * G + P_M ^ 3 * G ^ 2) +
            (X * U * P_M ^ 2 * Y + X * P_M ^ 3 * Y ^ 2) := by ring
      rw [hpoly, resInf_add hQM30, resInf_add hQM30]
    simp_rw [hdecomp]
    rw [diffOp_add, diffOp_add]
    have h0 : diffOp k (fun _ : K[X] =>
        resInf (Q_M ^ 3) (X * (U ^ 2 * P_M + U * P_M ^ 2 * G + P_M ^ 3 * G ^ 2))) 0 H = 0 :=
      diffOp_const_eq_zero (by omega) _ 0 H
    have h1 : diffOp k (fun Y : K[X] => resInf (Q_M ^ 3) (X * U * P_M ^ 2 * Y)) 0 H = 0 :=
      diffOp_additive_eq_zero hk _
        (fun a b => by rw [mul_add, resInf_add hQM30])
        (by rw [mul_zero, resInf_zero]) 0 H
    have h2 : diffOp k (fun Y : K[X] => resInf (Q_M ^ 3) (X * P_M ^ 3 * Y ^ 2)) 0 H = 0 :=
      diffOp_additive_eq_zero hk _
        (fun a b => by rw [CharTwo.add_sq, mul_add, resInf_add hQM30])
        (by rw [zero_pow (by decide), mul_zero, resInf_zero]) 0 H
    rw [h0, h1, h2, add_zero, add_zero]
  rw [hquad_zero, add_zero]
  -- Part B: split `range (m + 1)` into `r < m` (killed by popCount) and `r = m` (critical permanent).
  rw [Finset.sum_range_succ]
  have hlt_zero : ∑ r ∈ Finset.range m,
      diffOp k (fun Y => resInf (Q_M ^ 3 * G ^ (m + 1)) (X * U ^ 3 * G ^ (m - r) * Y ^ r)) 0 H = 0 := by
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrm : r < 2 ^ k - 1 := Finset.mem_range.mp hr
    rw [diffOp_resInf_mul k hD_ne (X * U ^ 3 * G ^ (m - r)) (fun Y => Y ^ r) 0 H,
      char2_pow_diff_eq_zero_of_lt_two_pow_sub_one hrm 0 H, mul_zero, resInf_zero]
  rw [hlt_zero, zero_add, Nat.sub_self, pow_zero, mul_one,
    diffOp_resInf_mul k hD_ne (X * U ^ 3) (fun Y => Y ^ m) 0 H,
    hm_def, char2_pow_diff_critical k 0 H, Finset.mul_sum, resInf_sum hD_ne]
  simp only [hm_succ]

/-- **CP20-Q4 eqs. (12)–(14) — Exact nonzero linear functional along `H_0 = C x * X_{s_0}`**:
Given `k ≥ 2`, `G ∈ polyBox K γ n` (`γ ≠ 0`), monic `M` (`deg M < n`), nonzero increments
`H' : Fin (k - 1) → K[X]` in odd-depth spans with strictly decreasing depths `s_1 > ⋯ > s_{k-1}`,
and `s_0 = (2n - 1) - ∑_{i=1}^{k-1} 2^i s_i > s_1` (odd, `s_0 ≤ n - deg M`, `2n - 1 < 2^k s_0`),
the `k`-fold differenced residue at `H_0 = C x * X_{s_0}` is `c * x` with `c ≠ 0` independent of `x`. -/
theorem mobius_high_diff_residue [Fintype K] {γ : K} (hγ : γ ≠ 0) {n k : ℕ} (hk : 1 ≤ k)
    {M G : K[X]} (hM : M.Monic) (hMn : M.natDegree < n) (hG : G ∈ polyBox K γ n)
    (B' : Fin k → Finset ℕ)
    (hB' : ∀ i, ∀ s ∈ B' i, s % 2 = 1 ∧ s ≤ n - M.natDegree ∧ 2 * n - 1 < 2 ^ (k + 1) * s)
    (H' : Fin k → K[X]) (hH' : ∀ i, H' i ∈ oddDepthSpan K M n (B' i)) (hH'nz : ∀ i, H' i ≠ 0)
    (s : Fin (k + 1) → ℕ)
    (hs_deg : ∀ i : Fin k, (H' i).natDegree = n - s i.succ)
    (hs_dec : ∀ i j : Fin (k + 1), i < j → s j < s i)
    (hs0_props : s 0 % 2 = 1 ∧ s 0 ≤ n - M.natDegree ∧ 2 * n - 1 < 2 ^ (k + 1) * s 0)
    (hs_eq12 : ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * s i = 2 * n - 1) :
    let c : K := γ ^ 3 * (γ ^ (2 ^ (k + 1)))⁻¹ *
      ∏ i : Fin k, (H' i).leadingCoeff ^ (2 ^ (i.val + 1))
    c ≠ 0 ∧ ∀ x : K,
      diffOp (k + 1) (fun F => resInf F (X * F.derivative ^ 3)) G
        (Fin.cons (C x * oddDepthBasis M n (s 0)) H') = c * x := by
  intro c
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hγ) (inv_ne_zero (pow_ne_zero _ hγ))) ?_
    exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (leadingCoeff_ne_zero.mpr (hH'nz i))
  refine ⟨hc_ne, fun x => ?_⟩
  let B : Fin (k + 1) → Finset ℕ := Fin.cons {s 0} B'
  let H : Fin (k + 1) → K[X] := Fin.cons (C x * oddDepthBasis M n (s 0)) H'
  have hB : ∀ i, ∀ t ∈ B i, t % 2 = 1 ∧ t ≤ n - M.natDegree ∧ 2 * n - 1 < 2 ^ (k + 1) * t := by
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
  rw [diffOp_phi_eq_critical hγ (by omega : 2 ≤ k + 1) hM hMn hG B hB H hH]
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
  have hD0 : Q_M ^ 3 * G ^ (2 ^ (k + 1)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hQM0) (pow_ne_zero _ hG0)
  by_cases hx : x = 0
  · subst hx
    rw [mul_zero]
    refine Finset.sum_eq_zero fun π _ => ?_
    have hprod0 : ∏ i : Fin (k + 1), (H (π i)) ^ (2 ^ (i : ℕ)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (π.symm 0)) ?_
      rw [π.apply_symm_apply]
      simp [H, zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]
    rw [hprod0, mul_zero, resInf_zero]
  · -- When `x ≠ 0`, every `H j ≠ 0` and has exact `natDegree = n - s j`.
    have hH_nz : ∀ j : Fin (k + 1), H j ≠ 0 := by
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
    have hD_deg : (Q_M ^ 3 * G ^ (2 ^ (k + 1))).natDegree =
        3 * (M.natDegree + 1) + 2 ^ (k + 1) * n := by
      rw [natDegree_mul (pow_ne_zero 3 hQM0) (pow_ne_zero _ hG0),
        natDegree_pow, natDegree_pow, hQM_deg, hGdeg]
    have hD_lc : (Q_M ^ 3 * G ^ (2 ^ (k + 1))).leadingCoeff = γ ^ (2 ^ (k + 1)) := by
      rw [leadingCoeff_mul, leadingCoeff_pow, leadingCoeff_pow, hQM_monic.leadingCoeff,
        one_pow, one_mul, hGlc]
    have hsum_two_pow : ∑ i : Fin (k + 1), 2 ^ (i : ℕ) = 2 ^ (k + 1) - 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) (k + 1)]
      exact sum_two_pow_range (k + 1)
    -- Compute the exact degree of the numerator for each permutation `π`.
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
    -- Isolate `π = 1`: all `π ≠ 1` vanish by strict rearrangement!
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (k + 1)))]
    · -- `π = 1` term: exact degree `-1` residue.
      have hdeg1 :
          (X * U ^ 3 * ∏ i : Fin (k + 1), (H ((1 : Equiv.Perm (Fin (k + 1))) i)) ^ (2 ^ (i : ℕ))).natDegree + 1 =
            (Q_M ^ 3 * G ^ (2 ^ (k + 1))).natDegree := by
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
    · -- `π ≠ 1`: strictly lower degree ⇒ residue is `0`.
      intro π _ hπne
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

/-- **Line orthogonality**: summing `ψ(diffOp (k+1) Φ G (H_0, H'))` over `x : K`
with `H_0 = C x * X_{s_0}` vanishes identically. -/
theorem inner_sum_psi_line_eq_zero [Fintype K] {γ : K} (hγ : γ ≠ 0) {n k : ℕ} (hk : 1 ≤ k)
    {M G : K[X]} (hM : M.Monic) (hMn : M.natDegree < n) (hG : G ∈ polyBox K γ n)
    (B' : Fin k → Finset ℕ)
    (hB' : ∀ i, ∀ s ∈ B' i, s % 2 = 1 ∧ s ≤ n - M.natDegree ∧ 2 * n - 1 < 2 ^ (k + 1) * s)
    (H' : Fin k → K[X]) (hH' : ∀ i, H' i ∈ oddDepthSpan K M n (B' i)) (hH'nz : ∀ i, H' i ≠ 0)
    (s : Fin (k + 1) → ℕ)
    (hs_deg : ∀ i : Fin k, (H' i).natDegree = n - s i.succ)
    (hs_dec : ∀ i j : Fin (k + 1), i < j → s j < s i)
    (hs0_props : s 0 % 2 = 1 ∧ s 0 ≤ n - M.natDegree ∧ 2 * n - 1 < 2 ^ (k + 1) * s 0)
    (hs_eq12 : ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * s i = 2 * n - 1) :
    ∑ x : K, psi (diffOp (k + 1) (fun F => resInf F (X * F.derivative ^ 3)) G
      (Fin.cons (C x * oddDepthBasis M n (s 0)) H')) = 0 := by
  obtain ⟨hc_ne, hlin⟩ := mobius_high_diff_residue hγ hk hM hMn hG B' hB' H' hH' hH'nz
    s hs_deg hs_dec hs0_props hs_eq12
  simp_rw [hlin]
  exact sum_psi_mul_eq_zero hc_ne

/-- **Full `V_0` inner vanishing**: summing `ψ(diffOp (k+1) Φ G (H_0, H'))` over the entire
odd-depth subspace `V_0 = oddDepthSpan K M n B₀` (containing `X_{s_0}`) vanishes identically
for every base point `G ∈ polyBox K γ n`. -/
theorem inner_sum_psi_V0_eq_zero [Fintype K] {γ : K} (hγ : γ ≠ 0) {n k : ℕ} (hk : 1 ≤ k)
    {M G : K[X]} (hM : M.Monic) (hMn : M.natDegree < n) (hG : G ∈ polyBox K γ n)
    (B₀ : Finset ℕ) (hB₀ : ∀ s ∈ B₀, s % 2 = 1 ∧ s ≤ n - M.natDegree ∧ 2 * n - 1 < 2 ^ (k + 1) * s)
    (B' : Fin k → Finset ℕ)
    (hB' : ∀ i, ∀ s ∈ B' i, s % 2 = 1 ∧ s ≤ n - M.natDegree ∧ 2 * n - 1 < 2 ^ (k + 1) * s)
    (H' : Fin k → K[X]) (hH' : ∀ i, H' i ∈ oddDepthSpan K M n (B' i)) (hH'nz : ∀ i, H' i ≠ 0)
    (s : Fin (k + 1) → ℕ)
    (hs_deg : ∀ i : Fin k, (H' i).natDegree = n - s i.succ)
    (hs_dec : ∀ i j : Fin (k + 1), i < j → s j < s i)
    (hs0_mem : s 0 ∈ B₀)
    (hs_eq12 : ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * s i = 2 * n - 1) :
    ∑ H₀ ∈ oddDepthSpan K M n B₀,
      psi (diffOp (k + 1) (fun F => resInf F (X * F.derivative ^ 3)) G (Fin.cons H₀ H')) = 0 := by
  set Φ : K[X] → K := fun F => resInf F (X * F.derivative ^ 3)
  set V₀ : Finset K[X] := oddDepthSpan K M n B₀
  -- Additivity of `H₀ ↦ diffOp (k+1) Φ G (Fin.cons H₀ H')` on `V₀`.
  have hadd_V₀ : ∀ H₁ ∈ V₀, ∀ H₂ ∈ V₀,
      diffOp (k + 1) Φ G (Fin.cons (H₁ + H₂) H') =
        diffOp (k + 1) Φ G (Fin.cons H₁ H') + diffOp (k + 1) Φ G (Fin.cons H₂ H') := by
    intro H₁ h₁ H₂ h₂
    let B : Fin (k + 1) → Finset ℕ := Fin.cons B₀ B'
    have hB : ∀ i, ∀ t ∈ B i, t % 2 = 1 ∧ t ≤ n - M.natDegree ∧ 2 * n - 1 < 2 ^ (k + 1) * t := by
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
    rw [diffOp_phi_eq_critical hγ (by omega) hM hMn hG B hB _ (hmem (H₁ + H₂) (add_mem_oddDepthSpan h₁ h₂)),
      diffOp_phi_eq_critical hγ (by omega) hM hMn hG B hB _ (hmem H₁ h₁),
      diffOp_phi_eq_critical hγ (by omega) hM hMn hG B hB _ (hmem H₂ h₂)]
    set Q_M : K[X] := X * M
    set P_M : K[X] := X * M.derivative + (((n - M.natDegree - 1) % 2 : ℕ) : K[X]) * M
    set U : K[X] := Q_M * G.derivative + P_M * G
    have hD0 : Q_M ^ 3 * G ^ (2 ^ (k + 1)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 (mul_ne_zero X_ne_zero hM.ne_zero))
        (pow_ne_zero _ (ne_zero_of_mem_polyBox hγ hG))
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
  -- Average over shifts `H₀ ↦ H₀ + C x * X_{s_0}` (`x : K`).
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
            rw [inner_sum_psi_line_eq_zero hγ hk hM hMn hG B' hB' H' hH' hH'nz s
              hs_deg hs_dec (hB₀ (s 0) hs0_mem) hs_eq12, mul_zero]
      _ = 0 := Finset.sum_const_zero
  have hcard_ne : (Fintype.card K : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact (mul_eq_zero.mp hdouble).resolve_left hcard_ne

end HighDiffResidue

/-! ### Section 3: Long congruence-class Möbius decay (CP20-Q4 §5B, eq. (10)) -/

section CongruenceClassDecay

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- Congruence class of polynomials `F ∈ polyBox K γ n` satisfying `F ≡ R (mod M)`. -/
def congrClass (K : Type) [Field K] [Fintype K] (γ : K) (n : ℕ) (M R : K[X]) : Finset K[X] :=
  (polyBox K γ n).filter fun F => M ∣ (F - R)

omit [CharP K 2] in
theorem congrClass_subset_polyBox (γ : K) (n : ℕ) (M R : K[X]) :
    congrClass K γ n M R ⊆ polyBox K γ n :=
  Finset.filter_subset _ _

omit [CharP K 2] in
theorem congrClass_shift_iff {γ : K} {n : ℕ} {M R H : K[X]}
    (hHdeg : H ∈ lowDegPoly K n) (hHdvd : M ∣ H) (F : K[X]) :
    F ∈ congrClass K γ n M R ↔ F + H ∈ congrClass K γ n M R := by
  simp only [congrClass, Finset.mem_filter, mem_polyBox_iff_sub]
  constructor
  · rintro ⟨hFbox, hFdvd⟩
    refine ⟨?_, ?_⟩
    · rw [show F + H - C γ * X ^ n = (F - C γ * X ^ n) + H by ring]
      exact lowDegPoly_add hFbox hHdeg
    · rw [show F + H - R = (F - R) + H by ring]
      exact dvd_add hFdvd hHdvd
  · rintro ⟨hFHbox, hFHdvd⟩
    refine ⟨?_, ?_⟩
    · rw [show F - C γ * X ^ n = (F + H - C γ * X ^ n) - H by ring]
      exact lowDegPoly_sub hFHbox hHdeg
    · rw [show F - R = (F + H - R) - H by ring]
      exact dvd_sub hFHdvd hHdvd

/-- Sign-law reduction on any subset `A ⊆ polyBox K γ n` (`γ ≠ 0, 1 ≤ n`):
`|𝔼_{F ∈ A} μ(F^2 + X)| = |𝔼_{F ∈ A} ψ(resInf F (X * F'^3))|`. -/
theorem abs_finAvg_mobius_eq_abs_finAvg_psi {γ : K} (hγ : γ ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    {A : Finset K[X]} (hA : A ⊆ polyBox K γ n) :
    |finAvg A (fun F => (CP20.mobius (F ^ 2 + X) : ℝ))| =
      |finAvg A (fun F => (psi (resInf F (X * F.derivative ^ 3)) : ℝ))| := by
  have hcongr : finAvg A (fun F => (CP20.mobius (F ^ 2 + X) : ℝ)) =
      (sigmaSign K n : ℝ) * finAvg A (fun F => (psi (resInf F (X * F.derivative ^ 3)) : ℝ)) := by
    unfold finAvg
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun F hF => ?_
    have hFdeg : F.natDegree = n := ((mem_polyBox hγ).mp (hA hF)).1
    have hpos : 0 < F.natDegree := by omega
    dsimp only
    rw [mobius_F_sq_add_X hpos, hFdeg]
    push_cast
    rfl
  rw [hcongr, abs_mul]
  have hsig : |(sigmaSign K n : ℝ)| = 1 := by
    unfold sigmaSign
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow]
  rw [hsig, one_mul]

/-- The odd depths `s` strictly inside `(R_0 / (m + 1), R_0 / m)` where
`R_0 = 2n - 1` and `m = 2^k - 1` (CP20-Q4 §5B, eq. (11)). -/
def oddDepthInterval (n k : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun s =>
    s % 2 = 1 ∧ 2 * n - 1 < 2 ^ k * s ∧ (2 ^ k - 1) * s < 2 * n - 1

/-- The odd depths for the final averaging subspace `V_0` (CP20-Q4 §5B):
odd `s ≤ n - b` with `R_0 / m < s < 2 R_0 / (m + 1)`. -/
def oddDepthBlock0 (n b k : ℕ) : Finset ℕ :=
  (Finset.range (n - b + 1)).filter fun s =>
    s % 2 = 1 ∧ 2 * n - 1 < (2 ^ k - 1) * s ∧ 2 ^ k * s < 2 * (2 * n - 1)

/-- Partitioning the top `k * w` elements of `oddDepthInterval n (k + 1)` into `k`
strictly descending disjoint blocks of exact size `w`. -/
def oddDepthBlocks (n k w : ℕ) (_hcard : k * w ≤ (oddDepthInterval n (k + 1)).card) :
    Fin k → Finset ℕ := fun i =>
  let S := oddDepthInterval n (k + 1)
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  (Finset.range w).image fun j =>
    if h : (k - 1 - i.val) * w + j < S.card then e ⟨(k - 1 - i.val) * w + j, h⟩ else 0

theorem oddDepthBlocks_subset (n k w : ℕ) (hcard : k * w ≤ (oddDepthInterval n (k + 1)).card)
    (i : Fin k) {s : ℕ} (hs : s ∈ oddDepthBlocks n k w hcard i) :
    s ∈ oddDepthInterval n (k + 1) := by
  unfold oddDepthBlocks at hs
  rw [Finset.mem_image] at hs
  obtain ⟨j, hj, rfl⟩ := hs
  have hjw : j < w := Finset.mem_range.mp hj
  have hlt : (k - 1 - i.val) * w + j < (oddDepthInterval n (k + 1)).card := by
    have h1 : (k - 1 - i.val) + 1 ≤ k := by omega
    have h2 : (k - 1 - i.val) * w + w = ((k - 1 - i.val) + 1) * w := by ring
    have h3 : ((k - 1 - i.val) + 1) * w ≤ k * w := Nat.mul_le_mul_right w h1
    omega
  rw [dite_eq_left hlt]
  exact Finset.orderEmbOfFin_mem (oddDepthInterval n (k + 1)) rfl _

theorem oddDepthBlocks_card (n k w : ℕ) (hcard : k * w ≤ (oddDepthInterval n (k + 1)).card)
    (i : Fin k) :
    (oddDepthBlocks n k w hcard i).card = w := by
  unfold oddDepthBlocks
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ heq
  dsimp only at heq
  have hj₁w : j₁ < w := Finset.mem_range.mp hj₁
  have hj₂w : j₂ < w := Finset.mem_range.mp hj₂
  have hbound : ∀ j < w, (k - 1 - i.val) * w + j < (oddDepthInterval n (k + 1)).card := by
    intro j hj
    have h1 : (k - 1 - i.val) + 1 ≤ k := by omega
    have h2 : (k - 1 - i.val) * w + w = ((k - 1 - i.val) + 1) * w := by ring
    have h3 : ((k - 1 - i.val) + 1) * w ≤ k * w := Nat.mul_le_mul_right w h1
    omega
  rw [dite_eq_left (hbound j₁ hj₁w), dite_eq_left (hbound j₂ hj₂w)] at heq
  have hfin := ((oddDepthInterval n (k + 1)).orderEmbOfFin rfl).injective heq
  have hval := congrArg Fin.val hfin
  dsimp at hval
  omega

theorem oddDepthBlocks_desc (n k w : ℕ) (hcard : k * w ≤ (oddDepthInterval n (k + 1)).card)
    {i₁ i₂ : Fin k} (hij : i₁ < i₂)
    {s₁ s₂ : ℕ} (hs₁ : s₁ ∈ oddDepthBlocks n k w hcard i₁)
    (hs₂ : s₂ ∈ oddDepthBlocks n k w hcard i₂) :
    s₂ < s₁ := by
  unfold oddDepthBlocks at hs₁ hs₂
  rw [Finset.mem_image] at hs₁ hs₂
  obtain ⟨j₁, hj₁, rfl⟩ := hs₁
  obtain ⟨j₂, hj₂, rfl⟩ := hs₂
  have hj₁w : j₁ < w := Finset.mem_range.mp hj₁
  have hj₂w : j₂ < w := Finset.mem_range.mp hj₂
  have hbound : ∀ (i : Fin k) (j : ℕ), j < w →
      (k - 1 - i.val) * w + j < (oddDepthInterval n (k + 1)).card := by
    intro i j hj
    have h1 : (k - 1 - i.val) + 1 ≤ k := by omega
    have h2 : (k - 1 - i.val) * w + w = ((k - 1 - i.val) + 1) * w := by ring
    have h3 : ((k - 1 - i.val) + 1) * w ≤ k * w := Nat.mul_le_mul_right w h1
    omega
  rw [dite_eq_left (hbound i₁ j₁ hj₁w), dite_eq_left (hbound i₂ j₂ hj₂w)]
  apply ((oddDepthInterval n (k + 1)).orderEmbOfFin rfl).strictMono
  show (k - 1 - i₂.val) * w + j₂ < (k - 1 - i₁.val) * w + j₁
  have hstep : (k - 1 - i₂.val) + 1 ≤ k - 1 - i₁.val := by
    have : i₁.val < i₂.val := hij
    omega
  have hmul : ((k - 1 - i₂.val) + 1) * w ≤ (k - 1 - i₁.val) * w := Nat.mul_le_mul_right w hstep
  have hadd : (k - 1 - i₂.val) * w + w = ((k - 1 - i₂.val) + 1) * w := by ring
  omega

/-- Equation (12) depth alignment: given strictly decreasing `s' : Fin k → ℕ` in
`oddDepthInterval n (k + 1)`, the integer `s₀ = (2n - 1) - ∑_{i=1}^k 2^i s'_i`
belongs to `oddDepthBlock0 n b (k + 1)`, exceeds `s' 0`, and satisfies eq. (12). -/
theorem exists_eq12_depth {n b k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hb : 2 * (2 * n - 1) ≤ 2 ^ (k + 1) * (n - b))
    (s' : Fin k → ℕ)
    (hs'_mem : ∀ i, s' i ∈ oddDepthInterval n (k + 1))
    (hs'_dec : ∀ i j : Fin k, i < j → s' j < s' i) :
    ∃ s₀ ∈ oddDepthBlock0 n b (k + 1),
      (∀ i j : Fin (k + 1), i < j →
        Fin.cons (α := fun _ => ℕ) s₀ s' j < Fin.cons (α := fun _ => ℕ) s₀ s' i) ∧
      ∑ i : Fin (k + 1), 2 ^ (i : ℕ) * Fin.cons (α := fun _ => ℕ) s₀ s' i = 2 * n - 1 := by
  set R₀ := 2 * n - 1
  set m := 2 ^ (k + 1) - 1
  have hm_ge3 : 3 ≤ m := by
    have : 4 ≤ 2 ^ (k + 1) := by
      have h2 : 2 ≤ k + 1 := by omega
      exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) h2)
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
  -- Strict upper bound `m * S_tail < (m - 1) * R₀`.
  have hupper : m * S_tail < (m - 1) * R₀ := by
    rw [Finset.mul_sum, ← hsum_w, Finset.sum_mul]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨0, hk⟩, hi0, ?_⟩
    · have hmem := (Finset.mem_filter.mp (hs'_mem i)).2
      have hlt : m * s' i < R₀ := hmem.2.2
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ hlt.le
    · have hmem := (Finset.mem_filter.mp (hs'_mem ⟨0, hk⟩)).2
      have hlt : m * s' ⟨0, hk⟩ < R₀ := hmem.2.2
      rw [mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left hlt (by positivity)
  -- Strict lower bound `(m - 1) * R₀ < (m + 1) * S_tail`.
  have hlower : (m - 1) * R₀ < (m + 1) * S_tail := by
    rw [Finset.mul_sum, ← hsum_w, Finset.sum_mul]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨⟨0, hk⟩, hi0, ?_⟩
    · have hmem := (Finset.mem_filter.mp (hs'_mem i)).2
      have hgt : R₀ < (m + 1) * s' i := by rw [hm_succ]; exact hmem.2.1
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ hgt.le
    · have hmem := (Finset.mem_filter.mp (hs'_mem ⟨0, hk⟩)).2
      have hgt : R₀ < (m + 1) * s' ⟨0, hk⟩ := by rw [hm_succ]; exact hmem.2.1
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
    have hmul : m * s₀ + m * S_tail = m * R₀ := by
      rw [← Nat.mul_add, hs0_add]
    have hsub : (m - 1) * R₀ + R₀ = m * R₀ := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  have h2k_s0 : 2 ^ (k + 1) * s₀ < 2 * R₀ := by
    have hmul : (m + 1) * s₀ + (m + 1) * S_tail = (m + 1) * R₀ := by
      rw [← Nat.mul_add, hs0_add]
    have hsub : (m - 1) * R₀ + 2 * R₀ = (m + 1) * R₀ := by
      rw [← Nat.add_mul, show m - 1 + 2 = m + 1 by omega]
    rw [← hm_succ]
    omega
  have hs0_le : s₀ ≤ n - b := by
    have hlt : 2 ^ (k + 1) * s₀ < 2 ^ (k + 1) * (n - b) := lt_of_lt_of_le h2k_s0 hb
    exact (Nat.lt_of_mul_lt_mul_left hlt).le
  have hs0_mem : s₀ ∈ oddDepthBlock0 n b (k + 1) := by
    rw [oddDepthBlock0, Finset.mem_filter, Finset.mem_range]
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

/-- **Explicit finite-parameter congruence-class Möbius bound (CP20-Q4 §5B)**:
For any `k ≥ 2`, `w ≥ 1`, monic `M` of degree `b` satisfying `2 * (2n - 1) ≤ 2^k * (n - b)`
and `(k - 1) * w ≤ |oddDepthInterval n k|`,
`|𝔼_{F ∈ class(M, R)} μ(F^2 + X)| ≤ (k * |K|^(-w))^(2^(-k))`. -/
theorem congruence_mobius_bound_explicit {γ : K} (hγ : γ ≠ 0) {n k w : ℕ}
    (hn : 1 ≤ n) (hk : 2 ≤ k) (_hw : 1 ≤ w)
    {M : K[X]} (hM : M.Monic) (R : K[X])
    (hb : 2 * (2 * n - 1) ≤ 2 ^ k * (n - M.natDegree))
    (hcard : (k - 1) * w ≤ (oddDepthInterval n k).card) :
    |finAvg (congrClass K γ n M R) (fun F => (CP20.mobius (F ^ 2 + X) : ℝ))| ≤
      ((k : ℝ) * (Fintype.card K : ℝ) ^ (-(w : ℤ))) ^ ((2 : ℝ) ^ (-(k : ℤ))) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk' : 1 ≤ k' := by omega
  have hcard' : k' * w ≤ (oddDepthInterval n (k' + 1)).card := by simpa using hcard
  have hMn : M.natDegree < n := by
    by_contra hge
    have h0 : n - M.natDegree = 0 := by omega
    rw [h0, mul_zero] at hb
    omega
  let B₀ : Finset ℕ := oddDepthBlock0 n M.natDegree (k' + 1)
  let B' : Fin k' → Finset ℕ := oddDepthBlocks n k' w hcard'
  let B : Fin (k' + 1) → Finset ℕ := Fin.cons B₀ B'
  let S : Fin (k' + 1) → Finset K[X] := fun i => oddDepthSpan K M n (B i)
  have hB₀_props : ∀ s ∈ B₀,
      s % 2 = 1 ∧ s ≤ n - M.natDegree ∧ 2 * n - 1 < 2 ^ (k' + 1) * s := by
    intro s hs
    dsimp only [B₀] at hs
    rw [oddDepthBlock0, Finset.mem_filter, Finset.mem_range] at hs
    refine ⟨hs.2.1, by omega, ?_⟩
    have hle : (2 ^ (k' + 1) - 1) * s ≤ 2 ^ (k' + 1) * s := Nat.mul_le_mul_right s (Nat.sub_le _ _)
    omega
  have hB'_props : ∀ i, ∀ s ∈ B' i,
      s % 2 = 1 ∧ s ≤ n - M.natDegree ∧ 2 * n - 1 < 2 ^ (k' + 1) * s := by
    intro i s hs
    have hmem := oddDepthBlocks_subset n k' w hcard' i hs
    rw [oddDepthInterval, Finset.mem_filter] at hmem
    refine ⟨hmem.2.1, ?_, hmem.2.2.1⟩
    have hm_ge3 : 3 ≤ 2 ^ (k' + 1) - 1 := by
      have : 4 ≤ 2 ^ (k' + 1) := le_trans (by decide : 4 ≤ 2 ^ 2)
        (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have h1 : 2 ^ (k' + 1) * s ≤ 2 * ((2 ^ (k' + 1) - 1) * s) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right s (by omega)
    have h2 : 2 ^ (k' + 1) * s < 2 ^ (k' + 1) * (n - M.natDegree) :=
      lt_of_le_of_lt h1 (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hmem.2.2.2 (by decide)) hb)
    exact (Nat.lt_of_mul_lt_mul_left h2).le
  have hB_all : ∀ i, ∀ s ∈ B i,
      s % 2 = 1 ∧ s ≤ n - M.natDegree ∧ 2 * n - 1 < 2 ^ (k' + 1) * s := by
    intro i s hs
    refine Fin.cases (fun h0 => hB₀_props s (by simpa [B] using h0))
      (fun j hj => hB'_props j s (by simpa [B] using hj)) i hs
  -- Apply `iter_cauchy_schwarz_vanish_bound` to `φ F = psi (resInf F (X * F'^3))`.
  set Φ : K[X] → K := fun F => resInf F (X * F.derivative ^ 3)
  set A : Finset K[X] := congrClass K γ n M R
  have hpow_bound : |finAvg A (fun F => (psi (Φ F) : ℝ))| ^ (2 ^ (k' + 1)) ≤
      ∑ i : Fin k', (1 : ℝ) / ((S i.succ).card : ℝ) := by
    refine iter_cauchy_schwarz_vanish_bound S
      (fun i => oddDepthSpan_nonempty M n (B i))
      (fun i H hH F => congrClass_shift_iff
        (mem_lowDegPoly_of_mem_oddDepthSpan hM hMn.le
          (fun s hs => ⟨by have := (hB_all i s hs).1; omega, (hB_all i s hs).2.1⟩) hH)
        (dvd_of_mem_oddDepthSpan hH) F)
      (fun i H₁ hH₁ H₂ => oddDepthSpan_shift_iff hH₁ H₂)
      (fun F => (psi (Φ F) : ℝ))
      (fun F => by
        rcases psi_eq_one_or_neg_one (Φ F) with h | h <;> simp [h])
      ?_
    -- Inner vanishing: when all `H' i ∈ S i.succ` are nonzero, the `S 0` average vanishes.
    intro H' hH' hH'nz
    have hmul_psi : ∀ H₀ G,
        mulDiffOp (k' + 1) (fun F => (psi (Φ F) : ℝ)) G (Fin.cons H₀ H') =
          (psi (diffOp (k' + 1) Φ G (Fin.cons H₀ H')) : ℝ) :=
      fun H₀ G => mulDiffOp_psi_eq (k' + 1) Φ G (Fin.cons H₀ H')
    simp_rw [hmul_psi]
    rw [finAvg_comm]
    unfold finAvg
    rw [div_eq_zero_iff]
    left
    refine Finset.sum_eq_zero fun G hG => ?_
    have hGbox : G ∈ polyBox K γ n := congrClass_subset_polyBox γ n M R hG
    rw [div_eq_zero_iff]
    left
    -- Extract the exact depth `s' i ∈ B' i` of each nonzero `H' i`.
    have hex_s' : ∀ i : Fin k', ∃ s ∈ B' i, (H' i).natDegree = n - s := fun i =>
      exists_mem_natDegree_of_mem_oddDepthSpan hM hMn.le
        (fun s hs => (hB'_props i s hs).2.1) (by simpa [S, B] using hH' i) (hH'nz i)
    choose s' hs'_mem hs'_deg using hex_s'
    have hs'_int : ∀ i, s' i ∈ oddDepthInterval n (k' + 1) :=
      fun i => oddDepthBlocks_subset n k' w hcard' i (hs'_mem i)
    have hs'_dec : ∀ i j : Fin k', i < j → s' j < s' i :=
      fun i j hij => oddDepthBlocks_desc n k' w hcard' hij (hs'_mem i) (hs'_mem j)
    obtain ⟨s₀, hs₀_mem, hs_dec, hs_eq12⟩ :=
      exists_eq12_depth hn hk' hb s' hs'_int hs'_dec
    have hsum_int :
        ∑ H₀ ∈ oddDepthSpan K M n B₀, psi (diffOp (k' + 1) Φ G (Fin.cons H₀ H')) = 0 :=
      inner_sum_psi_V0_eq_zero hγ hk' hM hMn hGbox B₀ hB₀_props B' hB'_props
        H' (fun i => by simpa [S, B] using hH' i) hH'nz
        (Fin.cons s₀ s') hs'_deg hs_dec hs₀_mem hs_eq12
    have hcast : (∑ H₀ ∈ S 0, (psi (diffOp (k' + 1) Φ G (Fin.cons H₀ H')) : ℝ)) =
        ((∑ H₀ ∈ oddDepthSpan K M n B₀, psi (diffOp (k' + 1) Φ G (Fin.cons H₀ H')) : ℤ) : ℝ) := by
      simp [S, B]
    rw [hcast, hsum_int, Int.cast_zero]
  -- Evaluate the RHS `∑_{i : Fin k'} 1 / |S i.succ| = k' / |K|^w ≤ (k'+1) * |K|^(-w)`.
  have hcard_S : ∀ i : Fin k', (S i.succ).card = Fintype.card K ^ w := by
    intro i
    change (oddDepthSpan K M n (B' i)).card = Fintype.card K ^ w
    rw [card_oddDepthSpan hM (fun s hs => (hB'_props i s hs).2.1),
      oddDepthBlocks_card n k' w hcard' i]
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
  -- Take the `2^(-(k'+1))`-th root on both sides.
  rw [abs_finAvg_mobius_eq_abs_finAvg_psi hγ hn (congrClass_subset_polyBox γ n M R)]
  set x : ℝ := |finAvg A (fun F => (psi (Φ F) : ℝ))|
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

/-- Purely arithmetic lower bound on the number of odd depths in `(R_0/(m+1), R_0/m)`:
for `k ≥ 2` and `n ≥ 2 * 4^k + 1`, `n ≤ 4 * |oddDepthInterval n k| * 4^k`. -/
theorem oddDepthInterval_card_lower {n k : ℕ} (hk : 2 ≤ k) (hn : 2 * 4 ^ k + 1 ≤ n) :
    n ≤ 4 * (oddDepthInterval n k).card * 4 ^ k := by
  set R₀ := 2 * n - 1
  set m := 2 ^ k - 1
  have h2k_ge4 : 4 ≤ 2 ^ k :=
    le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
  have hm_ge3 : 3 ≤ m := by omega
  have hm_succ : m + 1 = 2 ^ k := by omega
  have h4k_eq : 2 ^ k * 2 ^ k = 4 ^ k := by
    rw [← mul_pow]; norm_num
  have hmm1_lt : m * (m + 1) < 4 ^ k := by
    rw [← h4k_eq, hm_succ]
    exact Nat.mul_lt_mul_of_pos_right (by omega : m < 2 ^ k) (by omega)
  set a := R₀ / (m + 1) + 1
  set c := (R₀ - 1) / m
  have ha_ge1 : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le _)
  have ha_le : (a - 1) * (m + 1) ≤ R₀ := by
    dsimp only [a]
    rw [Nat.add_sub_cancel]
    exact Nat.div_mul_le_self R₀ (m + 1)
  have hc_ge : R₀ ≤ (c + 1) * m := by
    have hdiv := Nat.div_add_mod (R₀ - 1) m
    have hmod : (R₀ - 1) % m < m := Nat.mod_lt _ (by omega)
    have hmul : (c + 1) * m = m * ((R₀ - 1) / m) + m := by dsimp only [c]; ring
    omega
  have hR₀_ge : 4 * (m * (m + 1)) ≤ R₀ := by
    have h1 : 4 * (m * (m + 1)) ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 hmm1_lt.le
    omega
  have hgap : R₀ ≤ (c + 2 - a) * (m * (m + 1)) := by
    have h1 : (m + 1) * R₀ ≤ (c + 1) * (m * (m + 1)) := by
      have := Nat.mul_le_mul_left (m + 1) hc_ge
      linarith
    have h2 : (a - 1) * (m * (m + 1)) ≤ m * R₀ := by
      have := Nat.mul_le_mul_left m ha_le
      linarith
    have ha_le_c2 : a ≤ c + 2 := by
      by_contra hgt
      have : (c + 1) * (m * (m + 1)) ≤ (a - 1) * (m * (m + 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have hsub : (c + 2 - a) * (m * (m + 1)) + (a - 1) * (m * (m + 1)) =
        (c + 1) * (m * (m + 1)) := by
      rw [← Nat.add_mul, show c + 2 - a + (a - 1) = c + 1 by omega]
    nlinarith
  set L := c + 1 - a
  have hL_ge3 : 3 ≤ L := by
    have h4 : 4 * (m * (m + 1)) ≤ (c + 2 - a) * (m * (m + 1)) := le_trans hR₀_ge hgap
    have hpos : 0 < m * (m + 1) := by positivity
    have hca : 4 ≤ c + 2 - a := Nat.le_of_mul_le_mul_right h4 hpos
    omega
  have hL_succ : c + 2 - a = L + 1 := by omega
  -- Construct `L / 2` distinct odd integers in `oddDepthInterval n k`.
  let f : ℕ → ℕ := fun t => if (a + 2 * t) % 2 = 1 then a + 2 * t else a + 2 * t + 1
  have hf_mem : ∀ t ∈ Finset.range (L / 2), f t ∈ oddDepthInterval n k := by
    intro t ht
    have htl : t < L / 2 := Finset.mem_range.mp ht
    rw [oddDepthInterval, Finset.mem_filter, Finset.mem_range]
    have hf_ge_a : a ≤ f t := by dsimp only [f]; split_ifs <;> omega
    have hf_le_c : f t ≤ c := by dsimp only [f]; split_ifs <;> omega
    have hf_odd : f t % 2 = 1 := by dsimp only [f]; split_ifs <;> omega
    have hlow : R₀ < 2 ^ k * f t := by
      rw [← hm_succ]
      have hdiv := Nat.lt_div_mul_add (a := R₀) (b := m + 1) (by omega)
      have ha_mul : R₀ < (m + 1) * a := by
        dsimp only [a]; nlinarith
      exact lt_of_lt_of_le ha_mul (Nat.mul_le_mul_left (m + 1) hf_ge_a)
    have hhigh : m * f t < R₀ := by
      have hc_mul : m * c ≤ R₀ - 1 := Nat.mul_div_le (R₀ - 1) m
      have hle : m * f t ≤ m * c := Nat.mul_le_mul_left m hf_le_c
      omega
    have hf_lt_n1 : f t < n + 1 := by
      have : 3 * f t ≤ m * f t := Nat.mul_le_mul_right (f t) hm_ge3
      omega
    exact ⟨hf_lt_n1, hf_odd, hlow, hhigh⟩
  have hf_inj : Set.InjOn f (Finset.range (L / 2) : Set ℕ) := by
    intro t₁ _ t₂ _ heq
    dsimp only [f] at heq
    split_ifs at heq <;> omega
  have hcard_ge : L / 2 ≤ (oddDepthInterval n k).card := by
    have hsub : (Finset.range (L / 2)).image f ⊆ oddDepthInterval n k := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      exact hf_mem t ht
    calc
      L / 2 = (Finset.range (L / 2)).card := (Finset.card_range _).symm
      _ = ((Finset.range (L / 2)).image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (oddDepthInterval n k).card := Finset.card_le_card hsub
  have h4half : L + 1 ≤ 4 * (L / 2) := by omega
  calc
    n ≤ R₀ := by omega
    _ ≤ (L + 1) * (m * (m + 1)) := by rwa [← hL_succ]
    _ ≤ 4 * (L / 2) * (m * (m + 1)) := Nat.mul_le_mul_right _ h4half
    _ ≤ 4 * (oddDepthInterval n k).card * 4 ^ k :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 hcard_ge) hmm1_lt.le

/-- Elementary unconditional lower bound `1/2 ≤ log 2` from `exp(-1/2) ≥ 1/2`. -/
theorem one_half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
  have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
  rw [Real.exp_neg] at h
  have hpos : (0 : ℝ) < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  have h1 : (1 : ℝ) / 2 ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
  rw [mul_inv_cancel₀ hpos.ne'] at h2
  linarith

/-- Optimal differencing order `k = ⌊log_2(n^(1/3) / log n)⌋` (CP20-Q4 §5B). -/
def outerK (n : ℕ) : ℕ :=
  Nat.floor (Real.log ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) / Real.log 2)

/-- Outer-range cutoff `L_0 = ⌈12 n / (2^k - 1)⌉` (CP20-Q4 §5B). -/
def outerL0 (n : ℕ) : ℕ :=
  Nat.ceil (12 * (n : ℝ) / ((2 ^ outerK n - 1 : ℕ) : ℝ))

/-- Key analytic properties of `outerK n` for `n ≥ 2 ^ 36`. -/
theorem outerK_props {n : ℕ} (hn : 2 ^ 36 ≤ n) :
    3 ≤ outerK n ∧
    (2 : ℝ) ^ outerK n ≤ (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) ∧
    (outerK n : ℝ) ≤ Real.log (n : ℝ) ∧
    2 * 4 ^ outerK n + 1 ≤ n ∧
    (18 : ℝ) ≤ Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := lt_of_lt_of_le (by positivity) hn
    exact Nat.cast_pos.mpr this
  have hn_ge : ((2 : ℝ) ^ 36) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := one_half_le_log_two
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hlogn_ge18 : (18 : ℝ) ≤ Real.log (n : ℝ) := by
    have hmono : Real.log ((2 : ℝ) ^ 36) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) hn_ge
    rw [Real.log_pow] at hmono
    norm_num at hmono
    linarith
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  -- Show `8 ≤ n^(1/3) / log n` via `t = n^(1/6) ≥ 64` and `log t ≤ t - 1`.
  set t : ℝ := (n : ℝ) ^ ((1 : ℝ) / 6)
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hn_pos _
  have ht_ge64 : (64 : ℝ) ≤ t := by
    have h64 : ((64 : ℝ) ^ (6 : ℕ)) = (2 : ℝ) ^ 36 := by norm_num
    have hpow : (64 : ℝ) ^ (6 : ℕ) ≤ (n : ℝ) := h64.symm ▸ hn_ge
    have hr := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast (64 : ℝ) 6, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)] at hr
    norm_num at hr
    exact hr
  have ht_sq : t ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 3) := by
    dsimp only [t]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
    norm_num
  have hlogn_eq : Real.log (n : ℝ) = 6 * Real.log t := by
    dsimp only [t]
    rw [Real.log_rpow hn_pos]
    ring
  have hlogt_le : Real.log t ≤ t := by
    have := Real.log_le_sub_one_of_pos ht_pos
    linarith
  have hratio_ge8 : (8 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogn_pos, ← ht_sq]
    nlinarith
  have hratio_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) := by linarith
  -- Hence `3 ≤ log(ratio) / log 2`, giving `3 ≤ outerK n`.
  set qx : ℝ := Real.log ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) / Real.log 2
  have hqx_ge3 : (3 : ℝ) ≤ qx := by
    dsimp only [qx]
    rw [le_div_iff₀ hlog2_pos]
    have h8 : Real.log ((2 : ℝ) ^ 3) ≤ Real.log ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) :=
      Real.log_le_log (by positivity) (by norm_num; exact hratio_ge8)
    rw [Real.log_pow] at h8
    norm_num at h8 ⊢
    linarith
  have hk_ge3 : 3 ≤ outerK n := Nat.le_floor (by exact_mod_cast hqx_ge3)
  have hk_le_qx : (outerK n : ℝ) ≤ qx := Nat.floor_le (by linarith)
  -- `2^(outerK n) ≤ n^(1/3) / log n`.
  have h2k_le : (2 : ℝ) ^ outerK n ≤ (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) := by
    have hmul : (outerK n : ℝ) * Real.log 2 ≤ Real.log ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) :=
      (le_div_iff₀ hlog2_pos).mp hk_le_qx
    rw [← Real.log_pow] at hmul
    exact (Real.log_le_log_iff (by positivity) hratio_pos).mp hmul
  -- `outerK n ≤ log n`.
  have hk_le_logn : (outerK n : ℝ) ≤ Real.log (n : ℝ) := by
    have hdiv_le : (n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
      div_le_self (Real.rpow_nonneg hn_pos.le _) (by linarith)
    have hlog_le : Real.log ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) ≤
        Real.log ((n : ℝ) ^ ((1 : ℝ) / 3)) :=
      Real.log_le_log hratio_pos hdiv_le
    rw [Real.log_rpow hn_pos] at hlog_le
    have hqx_le : qx ≤ Real.log (n : ℝ) := by
      dsimp only [qx]
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    exact hk_le_qx.trans hqx_le
  -- `2 * 4^(outerK n) + 1 ≤ n`.
  have h4k_bound : 2 * 4 ^ outerK n + 1 ≤ n := by
    have h2k_le_n13 : (2 : ℝ) ^ outerK n ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
      h2k_le.trans (div_le_self (Real.rpow_nonneg hn_pos.le _) (by linarith))
    have h4k_le : ((4 : ℝ) ^ outerK n) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      have hsq : ((2 : ℝ) ^ outerK n) ^ 2 ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2k_le_n13 2
      have hlhs : ((2 : ℝ) ^ outerK n) ^ 2 = (4 : ℝ) ^ outerK n := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hrhs : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]; norm_num
      rwa [hlhs, hrhs] at hsq
    have hn13_ge : (3 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← ht_sq]; nlinarith
    have hprod : (3 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hn13_ge (Real.rpow_nonneg hn_pos.le ((2 : ℝ) / 3))
      rw [← Real.rpow_add hn_pos] at h1
      norm_num at h1
      exact h1
    have hreal : (2 * (4 : ℝ) ^ outerK n + 1) ≤ (n : ℝ) := by
      have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ outerK n := one_le_pow₀ (by norm_num)
      linarith
    exact_mod_cast hreal
  exact ⟨hk_ge3, h2k_le, hk_le_logn, h4k_bound, hlogn_ge18⟩

/-- **CP20-Q4 Equation (10) — Super-polynomial Möbius decay on long congruence classes**
(explicit universal constant `c = 1/10` and threshold `N_0 = 2^36`):
for every `n ≥ 2^36`, every `γ ≠ 0`, every monic `M` with `deg M ≤ n - outerL0 n`,
and every residue `R`,
`|𝔼_{F ∈ class(M, R)} μ(F^2 + X)| ≤ exp(-(1/10) * (log n)^2)`. -/
theorem congruence_mobius_bound_eq10_explicit {γ : K} (hγ : γ ≠ 0) {n : ℕ} (hn : 2 ^ 36 ≤ n)
    {M : K[X]} (hM : M.Monic) (hMdeg : M.natDegree ≤ n - outerL0 n) (R : K[X]) :
    |finAvg (congrClass K γ n M R) (fun F => (CP20.mobius (F ^ 2 + X) : ℝ))| ≤
      Real.exp (-((1 : ℝ) / 10) * (Real.log (n : ℝ)) ^ 2) := by
  obtain ⟨hk3, h2k_le, hk_le_logn, h4k_bound, hlogn_ge18⟩ := outerK_props hn
  set k := outerK n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by positivity) hn)
  have hlogn_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2k_ge8 : (8 : ℝ) ≤ (2 : ℝ) ^ k := by
    have : 8 ≤ 2 ^ k := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk3)
    exact_mod_cast this
  -- Verify `2 * (2 * n - 1) ≤ 2^k * (n - M.natDegree)` from `M.natDegree ≤ n - outerL0 n`.
  have hb_cond : 2 * (2 * n - 1) ≤ 2 ^ k * (n - M.natDegree) := by
    have h2k_ge8_nat : 8 ≤ 2 ^ k :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hk3)
    by_cases hL0_le_n : outerL0 n ≤ n
    · have hL0_le : outerL0 n ≤ n - M.natDegree := by omega
      have hreal_L0 : 12 * (n : ℝ) / ((2 ^ k - 1 : ℕ) : ℝ) ≤ (outerL0 n : ℝ) :=
        Nat.le_ceil _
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
      have hmul_le : 2 ^ k * outerL0 n ≤ 2 ^ k * (n - M.natDegree) :=
        Nat.mul_le_mul_left _ hL0_le
      omega
    · have hM0 : M.natDegree = 0 := by omega
      rw [hM0, Nat.sub_zero]
      have hmul : 8 * n ≤ 2 ^ k * n := Nat.mul_le_mul_right n h2k_ge8_nat
      omega
  -- Choose `w = |oddDepthInterval n k| / (k - 1)`.
  set Nodd := (oddDepthInterval n k).card
  set w := Nodd / (k - 1)
  have hodd_lower : n ≤ 4 * Nodd * 4 ^ k := oddDepthInterval_card_lower (by omega) h4k_bound
  have hcard_w : (k - 1) * w ≤ Nodd := Nat.mul_div_le Nodd (k - 1)
  -- Lower bound `(w + 1) / 2^k ≥ (1/4) * (log n)^2`.
  have h8k_le : (8 : ℝ) ^ k ≤ (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
    have hcube := pow_le_pow_left₀ (by positivity) h2k_le 3
    have hlhs : ((2 : ℝ) ^ k) ^ 3 = (8 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hrhs : ((n : ℝ) ^ ((1 : ℝ) / 3) / Real.log (n : ℝ)) ^ 3 =
        (n : ℝ) / (Real.log (n : ℝ)) ^ 3 := by
      rw [div_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hn_pos.le]
      norm_num
    rwa [hlhs, hrhs] at hcube
  have hw_plus_one : (1 : ℝ) / 4 * (Real.log (n : ℝ)) ^ 2 ≤ ((w : ℝ) + 1) / (2 : ℝ) ^ k := by
    have hdiv_lt : Nodd < (w + 1) * (k - 1) := by
      have h := Nat.lt_div_mul_add (a := Nodd) (b := k - 1) (by omega)
      have heq : (w + 1) * (k - 1) = (Nodd / (k - 1)) * (k - 1) + (k - 1) := by dsimp only [w]; ring
      omega
    have hdiv_lt' : Nodd < (w + 1) * k :=
      lt_of_lt_of_le hdiv_lt (Nat.mul_le_mul_left (w + 1) (Nat.sub_le k 1))
    have hn_le_nat : n ≤ 4 * ((w + 1) * k) * 4 ^ k :=
      hodd_lower.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hdiv_lt'.le))
    have hn_le_real : (n : ℝ) ≤ 4 * ((w : ℝ) + 1) * (k : ℝ) * (4 : ℝ) ^ k := by
      have h : (n : ℝ) ≤ ((4 * ((w + 1) * k) * 4 ^ k : ℕ) : ℝ) := by exact_mod_cast hn_le_nat
      push_cast at h
      linarith
    have h8_split : (4 : ℝ) ^ k * (2 : ℝ) ^ k = (8 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    have h1 : (n : ℝ) ≤ 4 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) * (k : ℝ) * (8 : ℝ) ^ k := by
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      calc
        (n : ℝ) ≤ 4 * ((w : ℝ) + 1) * (k : ℝ) * (4 : ℝ) ^ k := hn_le_real
        _ = 4 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) * (k : ℝ) * ((4 : ℝ) ^ k * (2 : ℝ) ^ k) := by
              field_simp
        _ = 4 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) * (k : ℝ) * (8 : ℝ) ^ k := by rw [h8_split]
    have h2 : 4 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) * (k : ℝ) * (8 : ℝ) ^ k ≤
        4 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) * Real.log (n : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) := by
      have hcoef : 0 ≤ 4 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) := by positivity
      have hprod : (k : ℝ) * (8 : ℝ) ^ k ≤ Real.log (n : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) :=
        mul_le_mul hk_le_logn h8k_le (by positivity) hlogn_pos.le
      have := mul_le_mul_of_nonneg_left hprod hcoef
      linarith
    have h3 : (n : ℝ) ≤
        4 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) * Real.log (n : ℝ) * ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) :=
      h1.trans h2
    have h4 : (Real.log (n : ℝ)) ^ 2 ≤ 4 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) := by
      have hlogn_ne : Real.log (n : ℝ) ≠ 0 := hlogn_pos.ne'
      have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hmul := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 / (n : ℝ) by positivity)
      have hrhs_simp :
          4 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) * Real.log (n : ℝ) *
              ((n : ℝ) / (Real.log (n : ℝ)) ^ 3) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) =
            4 * (((w : ℝ) + 1) / (2 : ℝ) ^ k) := by
        field_simp
      have hlhs_simp : (n : ℝ) * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) = (Real.log (n : ℝ)) ^ 2 := by
        field_simp
      rw [hlhs_simp, hrhs_simp] at hmul
      exact hmul
    linarith
  have hw_div_ge : (1 : ℝ) / 4 * (Real.log (n : ℝ)) ^ 2 - 1 / 8 ≤ (w : ℝ) / (2 : ℝ) ^ k := by
    have hinv_le : (1 : ℝ) / (2 : ℝ) ^ k ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hsplit : ((w : ℝ) + 1) / (2 : ℝ) ^ k = (w : ℝ) / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k := by
      rw [add_div]
    linarith
  have hw_ge1 : 1 ≤ w := by
    have hpos_w : (0 : ℝ) < (w : ℝ) / (2 : ℝ) ^ k := by nlinarith
    have hpos_w' : (0 : ℝ) < (w : ℝ) := by
      have := mul_pos hpos_w (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    have : 0 < w := Nat.cast_pos.mp hpos_w'
    omega
  -- Apply `congruence_mobius_bound_explicit` and bound the RHS by `exp(-(1/10) * (log n)^2)`.
  have hexpl := congruence_mobius_bound_explicit (K := K) hγ (by omega : 1 ≤ n) (by omega : 2 ≤ k)
    hw_ge1 hM R hb_cond hcard_w
  refine hexpl.trans ?_
  have hq_ge2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by
    have : 2 ≤ Fintype.card K := by
      rw [card_eq_two_pow_finrank]
      have hf := finrankTwo_pos K
      exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hf)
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
  have hmul_logq : ((1 : ℝ) / 4 * (Real.log (n : ℝ)) ^ 2 - 1 / 8) * (1 / 2) ≤
      ((w : ℝ) / (2 : ℝ) ^ k) * Real.log (Fintype.card K : ℝ) :=
    mul_le_mul hw_div_ge hlogq_ge (by norm_num) (by nlinarith)
  nlinarith

/-- **CP20-Q4 Equation (10) (existential asymptotic form)**:
there exist `c > 0` and `N_0` such that for all `n ≥ N_0`, every `γ ≠ 0`, every monic `M`
of degree `≤ n - outerL0 n`, and every residue `R`,
`|𝔼_{F ∈ class(M, R)} μ(F^2 + X)| ≤ exp(-c * (log n)^2)`. -/
theorem congruence_mobius_bound_eq10 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ {γ : K}, γ ≠ 0 → ∀ {M : K[X]}, M.Monic → M.natDegree ≤ n - outerL0 n →
        ∀ R : K[X],
          |finAvg (congrClass K γ n M R) (fun F => (CP20.mobius (F ^ 2 + X) : ℝ))| ≤
            Real.exp (-c * (Real.log (n : ℝ)) ^ 2) :=
  ⟨(1 : ℝ) / 10, by norm_num, 2 ^ 36, fun _ hn _ hγ _ hM hMdeg R =>
    congruence_mobius_bound_eq10_explicit hγ hn hM hMdeg R⟩

end CongruenceClassDecay

/-! ### Section 4: Outer-range coefficient `a_d` decay (CP20-Q4 §5B, eq. (15)) -/

section OuterCoeffDecay

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
/-- Extension of `CP20.Divisor.B_monic_filter` to arbitrary nonzero (not necessarily monic)
polynomials `Y ∈ K[X]`: `B Y j = ∑_{M ∈ monics K j} (if M ∣ Y then μ(M) else 0)`. -/
theorem B_eq_sum_monics {Y : K[X]} (hY : Y ≠ 0) (j : ℕ) :
    CP20.Divisor.B Y j =
      ∑ M ∈ CP20.Divisor.monics K j, if M ∣ Y then CP20.mobius M else 0 := by
  set u : K := Y.leadingCoeff⁻¹
  have hu : u ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hY)
  set Y₀ : K[X] := C u * Y
  have hY₀_monic : Y₀.Monic := by
    have h := monic_mul_leadingCoeff_inv hY
    simpa [Y₀, u, mul_comm] using h
  have hassoc : Associated Y₀ Y := by
    have hunit : IsUnit (C u) := isUnit_C.mpr hu.isUnit
    exact associated_unit_mul_left Y (C u) hunit
  have hB_eq : CP20.Divisor.B Y j = CP20.Divisor.B Y₀ j := by
    unfold CP20.Divisor.B CP20.Divisor.divisors
    rw [hassoc.normalizedFactors_eq]
  rw [hB_eq, CP20.Divisor.B_monic_filter hY₀_monic j]
  refine Finset.sum_congr rfl fun M _ => ?_
  exact if_congr hassoc.dvd_iff_dvd_right rfl rfl

/-- Outer-range coefficient `a_d = 𝔼_{F ∈ polyBox K γ n} [μ(F^2 + X) * B_{n-d}(F^2 + X)]`
(CP20-Q4 §1 and §5B, eq. (15)). -/
def outerCoeff (K : Type) [Field K] [Fintype K] [CharP K 2]
    (γ : K) (n d : ℕ) : ℝ :=
  finAvg (polyBox K γ n) fun F =>
    (CP20.mobius (F ^ 2 + X) * CP20.Divisor.B (F ^ 2 + X) (n - d) : ℝ)

/-- Exact decomposition of `a_d` as an average over monic moduli `M` of degree `n - d`
of `μ(M)` times the congruence-class average of `μ(F^2 + X)` (via short-modulus exact
equidistribution `Folding.card_polyBox_dvd_sq_add_X`). -/
theorem outerCoeff_eq_avg_congrClass {γ : K} (hγ : γ ≠ 0) {n d : ℕ}
    (hn : 1 ≤ n) (hd : d ≤ n) :
    outerCoeff K γ n d =
      finAvg (CP20.Divisor.monics K (n - d)) fun M =>
        if Squarefree M then
          (CP20.mobius M : ℝ) *
            finAvg (congrClass K γ n M (sqrtMod M)) (fun F => (CP20.mobius (F ^ 2 + X) : ℝ))
        else 0 := by
  unfold outerCoeff finAvg
  rw [card_polyBox, CP20.Divisor.card_monics]
  have hF_ne_zero : ∀ F ∈ polyBox K γ n, F ^ 2 + X ≠ 0 := by
    intro F hF
    have hFdeg : F.natDegree = n := ((mem_polyBox hγ).mp hF).1
    have hval_deg : (F ^ 2 + X).natDegree = 2 * n := by
      rw [← value_one_eq, CP20.value_degree F (by omega) one_ne_zero, hFdeg]
    intro h0
    rw [h0, natDegree_zero] at hval_deg
    omega
  have hswap :
      (∑ F ∈ polyBox K γ n,
          (CP20.mobius (F ^ 2 + X) * CP20.Divisor.B (F ^ 2 + X) (n - d) : ℝ)) =
        ∑ M ∈ CP20.Divisor.monics K (n - d),
          (CP20.mobius M : ℝ) *
            ∑ F ∈ (polyBox K γ n).filter (fun F => M ∣ (F ^ 2 + X)),
              (CP20.mobius (F ^ 2 + X) : ℝ) := by
    calc
      (∑ F ∈ polyBox K γ n,
          (CP20.mobius (F ^ 2 + X) * CP20.Divisor.B (F ^ 2 + X) (n - d) : ℝ))
          = ∑ F ∈ polyBox K γ n, ∑ M ∈ CP20.Divisor.monics K (n - d),
              if M ∣ (F ^ 2 + X) then
                (CP20.mobius (F ^ 2 + X) : ℝ) * (CP20.mobius M : ℝ)
              else 0 := by
              refine Finset.sum_congr rfl fun F hF => ?_
              rw [B_eq_sum_monics (hF_ne_zero F hF) (n - d), Int.cast_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun M _ => ?_
              split_ifs <;> simp
      _ = ∑ M ∈ CP20.Divisor.monics K (n - d), ∑ F ∈ polyBox K γ n,
            if M ∣ (F ^ 2 + X) then
              (CP20.mobius M : ℝ) * (CP20.mobius (F ^ 2 + X) : ℝ)
            else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun F _ => ?_
            split_ifs <;> ring
      _ = ∑ M ∈ CP20.Divisor.monics K (n - d),
            (CP20.mobius M : ℝ) *
              ∑ F ∈ (polyBox K γ n).filter (fun F => M ∣ (F ^ 2 + X)),
                (CP20.mobius (F ^ 2 + X) : ℝ) := by
            refine Finset.sum_congr rfl fun M _ => ?_
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun F _ => ?_
            split_ifs <;> ring
  rw [hswap]
  have hpow_split : ((Fintype.card K ^ n : ℕ) : ℝ) =
      ((Fintype.card K ^ d : ℕ) : ℝ) * ((Fintype.card K ^ (n - d) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hd]
  rw [hpow_split, ← div_div]
  congr 1
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun M hM => ?_
  obtain ⟨hMmon, hMdeg⟩ := CP20.Divisor.mem_monics.mp hM
  dsimp only
  split_ifs with hsq
  · have hfilt_eq : (polyBox K γ n).filter (fun F => M ∣ (F ^ 2 + X)) =
        congrClass K γ n M (sqrtMod M) := by
      ext F
      simp only [congrClass, Finset.mem_filter, dvd_sq_add_X_iff_dvd_sub hMmon hsq]
    have hcard_eq : (congrClass K γ n M (sqrtMod M)).card = Fintype.card K ^ d := by
      rw [← hfilt_eq, card_polyBox_dvd_sq_add_X hγ hMmon hsq (by omega), hMdeg,
        Nat.sub_sub_self hd]
    rw [hfilt_eq, hcard_eq, ← div_eq_mul_inv, mul_div_assoc]
  · rw [CP20.mobius_of_not_squarefree hsq, Int.cast_zero, zero_mul, zero_mul]

/-- Triangle inequality for finite averages: `|𝔼 f| ≤ 𝔼 |f|`. -/
theorem abs_finAvg_le_finAvg_abs {α : Type*} (A : Finset α) (f : α → ℝ) :
    |finAvg A f| ≤ finAvg A (fun x => |f x|) := by
  unfold finAvg
  rw [abs_div, abs_of_nonneg (a := (A.card : ℝ)) (Nat.cast_nonneg A.card)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs f A) (Nat.cast_nonneg _)

/-- **CP20-Q4 Equation (15) — Outer-range coefficient decay**
(explicit universal constant `c = 1/10`, threshold `N_0 = 2^36`):
for all `n ≥ 2^36`, every `γ ≠ 0`, and every `d` with `outerL0 n ≤ d ≤ n`,
`|a_d| ≤ exp(-(1/10) * (log n)^2)`. -/
theorem outer_coeff_bound_eq15_explicit {γ : K} (hγ : γ ≠ 0) {n d : ℕ}
    (hn : 2 ^ 36 ≤ n) (hd_lo : outerL0 n ≤ d) (hd_hi : d ≤ n) :
    |outerCoeff K γ n d| ≤ Real.exp (-((1 : ℝ) / 10) * (Real.log (n : ℝ)) ^ 2) := by
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2 ^ 36) hn
  rw [outerCoeff_eq_avg_congrClass hγ hn1 hd_hi]
  refine (abs_finAvg_le_finAvg_abs _ _).trans ?_
  have hmon_ne : (CP20.Divisor.monics K (n - d)).Nonempty := by
    rw [← Finset.card_pos, CP20.Divisor.card_monics]
    exact pow_pos Fintype.card_pos _
  have hpoint : ∀ M ∈ CP20.Divisor.monics K (n - d),
      |if Squarefree M then
          (CP20.mobius M : ℝ) *
            finAvg (congrClass K γ n M (sqrtMod M)) (fun F => (CP20.mobius (F ^ 2 + X) : ℝ))
        else 0| ≤ Real.exp (-((1 : ℝ) / 10) * (Real.log (n : ℝ)) ^ 2) := by
    intro M hM
    obtain ⟨hMmon, hMdeg⟩ := CP20.Divisor.mem_monics.mp hM
    split_ifs with hsq
    · rw [abs_mul]
      have hmu_abs : |(CP20.mobius M : ℝ)| = 1 := by
        have hsq1 : CP20.mobius M = 1 ∨ CP20.mobius M = -1 :=
          sq_eq_one_iff.mp (CP20.mobius_sq hsq)
        rcases hsq1 with h | h <;> simp [h]
      rw [hmu_abs, one_mul]
      exact congruence_mobius_bound_eq10_explicit hγ hn hMmon (by omega) (sqrtMod M)
    · rw [abs_zero]
      exact (Real.exp_pos _).le
  exact (finAvg_le_finAvg hpoint).trans (le_of_eq (finAvg_const hmon_ne _))

/-- **CP20-Q4 Equation (15) (existential asymptotic form)**:
there exist `c > 0` and `N_0` such that for all `n ≥ N_0`, every `γ ≠ 0`, and every
`d` in the outer range `outerL0 n ≤ d ≤ n`,
`|a_d| ≤ exp(-c * (log n)^2)`. -/
theorem outer_coeff_bound_eq15 :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
      ∀ {γ : K}, γ ≠ 0 → ∀ d : ℕ, outerL0 n ≤ d → d ≤ n →
        |outerCoeff K γ n d| ≤ Real.exp (-c * (Real.log (n : ℝ)) ^ 2) :=
  ⟨(1 : ℝ) / 10, by norm_num, 2 ^ 36, fun _ hn _ hγ _ hd_lo hd_hi =>
    outer_coeff_bound_eq15_explicit hγ hn hd_lo hd_hi⟩

end OuterCoeffDecay

end BHQ4

#print axioms BHQ4.diffOp_phi_eq_critical
#print axioms BHQ4.mobius_high_diff_residue
#print axioms BHQ4.inner_sum_psi_line_eq_zero
#print axioms BHQ4.inner_sum_psi_V0_eq_zero
#print axioms BHQ4.congruence_mobius_bound_explicit
#print axioms BHQ4.congruence_mobius_bound_eq10_explicit
#print axioms BHQ4.congruence_mobius_bound_eq10
#print axioms BHQ4.outerCoeff_eq_avg_congrClass
#print axioms BHQ4.outer_coeff_bound_eq15_explicit
#print axioms BHQ4.outer_coeff_bound_eq15
