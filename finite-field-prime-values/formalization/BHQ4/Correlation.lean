import BHQ4.Folding
import BHQ4.Reciprocal
import BHQ4.IdempotentReciprocity
import CP20.Monics
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Large-Divisor Reciprocal Correlation Estimate and Uniform Root Error Bound
# (`CP20-Q4 §§2–4`, Equations (5)–(8))

Over a finite field `K` of characteristic two (`[Field K] [Fintype K] [CharP K 2]`),
injecting the single explicit classical analytic interface `WeilKloostermanAll`
(i.e. `BHQ4.WeilKloostermanHyp L` across finite residue fields `L` of characteristic two;
note that for irreducible `P ∈ K[X]` of degree `d`, the local Kloosterman sum lives over
the residue field `AdjoinRoot P ≅ 𝔽_{q^d}`, so the Weil bound must be instantiated on
every residue field `AdjoinRoot P` rather than solely on the base field `K`),
this module provides a Lean formalization of `CP20-Q4 §§2–4`:

1. **Characteristic-2 coordinate decomposition & bad-`D` counting (`bad_D_count_bound`)**:
   - Exact bijection `monics K b ≃ coordCBox K b ×ˢ coordDBox K b` via `(C, D) ↦ C ^ 2 + X * D ^ 2`.
   - Low-degree `D` proportion `≤ q ^ (-t) ≤ q * q ^ (-t)`.
   - Square-divisible `D` (`E ^ 2 ∣ D` with `E.Monic`, `deg E ≥ t`) proportion `≤ 2 * q ^ (-t)`
     for all `q ≥ 2` (including `q = 2`).
   - Repeated-prime degree bound `< 3 * t` (via `j ≤ 3 * (j / 2)` for `j ≥ 2`) and good-prime
     product degree lower bound `deg G ≥ deg D - 3 * t - deg A_* - deg H` (`≥ 0.40 * n` under Q4
     parameters).
2. **Trace duality on residue fields & CRT Kloosterman product bound (`crt_kloosterman_product_bound`)**:
   - Duality over `ZMod 2` identifying `psi (resInf P A)` with `psi (c_P * AdjoinRoot.mk P A)`
     for a nonzero `c_P ∈ AdjoinRoot P`.
   - Local Weil bound `≤ 2 * q ^ (deg P / 2)` at every good prime `P` (covering both `v_P ≠ 0`
     and the degenerate Ramanujan case `v_P = 0`).
   - Full CRT product Kloosterman bound `≤ 2 ^ |S_G| * q ^ (deg G / 2)`.
3. **Additive Fourier analysis mod `J` & affine subspace completion (`affine_mod_completion_bound`)**:
   - Exact character orthogonality and Fourier inversion on `lowDegPoly K J.natDegree`.
   - CRT factorization of normalized Fourier coefficients.
   - Exact annihilator degree bound yielding
     `|E_{C ∈ c₀ + lowDegPoly K m} φ(C)| ≤ q ^ (max 0 (deg J - m)) * M`.
   - Explicit elementary bound `2 ^ ω(G) ≤ 2 ^ (q ^ 20) * q ^ (deg G / 20)`.
4. **Correlation main bound eq. (5) (`correlation_bound_eq5`, `correlation_bound_eq5_single`)
   and uniform single-factor root error eq. (8) (`uniform_root_error_eq8`)**.
-/

noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid

namespace BHQ4

/-! ### 1. Characteristic-2 coordinates and bad-`D` counting bounds (`bad_D_count_bound`) -/

section BadDCounting

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] in
/-- In characteristic 2, `a ^ 2 = 1` iff `a = 1`. -/
theorem char2_sq_eq_one_iff {a : K} : a ^ 2 = 1 ↔ a = 1 := by
  constructor
  · intro h
    have h0 : (a + 1) ^ 2 = 0 := by
      rw [CharTwo.add_sq, one_pow, h, CharTwo.add_self_eq_zero]
    have h1 : a + 1 = 0 := sq_eq_zero_iff.mp h0
    have h2 := eq_neg_of_add_eq_zero_left h1
    rwa [CharTwo.neg_eq] at h2
  · rintro rfl
    simp

/-- The `C`-coordinate box for `B = C ^ 2 + X * D ^ 2 ∈ monics K b`. -/
def coordCBox (K : Type) [Field K] [Fintype K] (b : ℕ) : Finset K[X] :=
  if Even b then CP20.Divisor.monics K (b / 2) else lowDegPoly K (b / 2 + 1)

/-- The `D`-coordinate box for `B = C ^ 2 + X * D ^ 2 ∈ monics K b`. -/
def coordDBox (K : Type) [Field K] [Fintype K] (b : ℕ) : Finset K[X] :=
  if Even b then lowDegPoly K (b / 2) else CP20.Divisor.monics K (b / 2)

/-- Dimension (free-coefficient count) of `coordCBox K b`. -/
def coordCDim (b : ℕ) : ℕ :=
  if Even b then b / 2 else b / 2 + 1

/-- Base shift of `coordCBox K b` as an affine translate of `lowDegPoly K (coordCDim b)`. -/
def coordCBase (K : Type) [Field K] (b : ℕ) : K[X] :=
  if Even b then X ^ (b / 2) else 0

theorem card_coordCBox (K : Type) [Field K] [Fintype K] (b : ℕ) :
    (coordCBox K b).card = Fintype.card K ^ coordCDim b := by
  unfold coordCBox coordCDim
  split_ifs
  · exact CP20.Divisor.card_monics K (b / 2)
  · exact card_lowDegPoly K (b / 2 + 1)

theorem card_coordDBox (K : Type) [Field K] [Fintype K] (b : ℕ) :
    (coordDBox K b).card = Fintype.card K ^ (b / 2) := by
  unfold coordDBox
  split_ifs
  · exact card_lowDegPoly K (b / 2)
  · exact CP20.Divisor.card_monics K (b / 2)

theorem coordCDim_add_half (b : ℕ) : coordCDim b + b / 2 = b := by
  unfold coordCDim
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he
    omega
  · rw [Nat.not_even_iff_odd] at he
    obtain ⟨k, rfl⟩ := he
    omega

theorem half_le_coordCDim (b : ℕ) : b / 2 ≤ coordCDim b := by
  unfold coordCDim
  split_ifs <;> omega

/-- `coordCBox K b` is precisely the affine translate `coordCBase K b + lowDegPoly K (coordCDim b)`. -/
theorem coordCBox_eq_image (K : Type) [Field K] [Fintype K] (b : ℕ) :
    coordCBox K b = (lowDegPoly K (coordCDim b)).image (fun g => coordCBase K b + g) := by
  unfold coordCBox coordCDim coordCBase
  split_ifs with he
  · ext C
    rw [CP20.Divisor.mem_monics, Finset.mem_image]
    constructor
    · rintro ⟨hCmon, hCdeg⟩
      have hmem : C ∈ polyBox K (1 : K) (b / 2) :=
        (mem_polyBox (one_ne_zero (α := K))).mpr ⟨hCdeg, hCmon.leadingCoeff⟩
      rw [mem_polyBox_iff_sub, C_1, one_mul] at hmem
      exact ⟨C - X ^ (b / 2), hmem, add_sub_cancel _ _⟩
    · rintro ⟨g, hg, rfl⟩
      have hmem : X ^ (b / 2) + g ∈ polyBox K (1 : K) (b / 2) := by
        rw [mem_polyBox_iff_sub, C_1, one_mul, add_sub_cancel_left]
        exact hg
      obtain ⟨hdeg, hlc⟩ := (mem_polyBox (one_ne_zero (α := K))).mp hmem
      exact ⟨hlc, hdeg⟩
  · ext C
    simp

omit [CharP K 2] in
/-- Degree upper bound for every `C ∈ coordCBox K b`: `C.natDegree ≤ b / 2`. -/
theorem natDegree_le_of_mem_coordCBox {b : ℕ} {C : K[X]} (hC : C ∈ coordCBox K b) :
    C.natDegree ≤ b / 2 := by
  unfold coordCBox at hC
  split_ifs at hC with he
  · exact le_of_eq (CP20.Divisor.mem_monics.mp hC).2
  · have hlt := (mem_lowDegPoly_natDegree (by omega : 1 ≤ b / 2 + 1)).mp hC
    omega

omit [CharP K 2] in
/-- Degree upper bound for every `D ∈ coordDBox K b`: `D.natDegree ≤ b / 2`. -/
theorem natDegree_le_of_mem_coordDBox {b : ℕ} {D : K[X]} (hD : D ∈ coordDBox K b) :
    D.natDegree ≤ b / 2 := by
  unfold coordDBox at hD
  split_ifs at hD with he
  · by_cases hD0 : D = 0
    · simp [hD0]
    · have hlt : D.natDegree < b / 2 :=
        (natDegree_lt_iff_degree_lt hD0).mpr (mem_lowDegPoly.mp hD)
      omega
  · exact le_of_eq (CP20.Divisor.mem_monics.mp hD).2

omit [CharP K 2] in
/-- Every `(C, D) ∈ coordCBox K b × coordDBox K b` yields `C ^ 2 + X * D ^ 2 ∈ monics K b`. -/
theorem char2_decomp_mem_monics {b : ℕ} {C D : K[X]}
    (hC : C ∈ coordCBox K b) (hD : D ∈ coordDBox K b) :
    C ^ 2 + X * D ^ 2 ∈ CP20.Divisor.monics K b := by
  rw [CP20.Divisor.mem_monics]
  unfold coordCBox at hC
  unfold coordDBox at hD
  split_ifs at hC hD with he
  · obtain ⟨hCmon, hCdeg⟩ := CP20.Divisor.mem_monics.mp hC
    have hC2mon : (C ^ 2).Monic := hCmon.pow 2
    have hC2deg : (C ^ 2).degree = ((2 * (b / 2) : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hC2mon.ne_zero, natDegree_pow, hCdeg]
    have hXD2lt : (X * D ^ 2).degree < (C ^ 2).degree := by
      by_cases hD0 : D = 0
      · rw [hD0, zero_pow (by decide), mul_zero, degree_zero, hC2deg]
        exact WithBot.bot_lt_coe _
      · have hDlt : D.natDegree < b / 2 :=
          (natDegree_lt_iff_degree_lt hD0).mpr (mem_lowDegPoly.mp hD)
        have hXD2ne : X * D ^ 2 ≠ 0 := mul_ne_zero X_ne_zero (pow_ne_zero 2 hD0)
        rw [degree_eq_natDegree hXD2ne, natDegree_X_mul (pow_ne_zero 2 hD0), natDegree_pow, hC2deg]
        exact_mod_cast (show 2 * D.natDegree + 1 < 2 * (b / 2) by omega)
    have hdeg_eq : (C ^ 2 + X * D ^ 2).degree = (b : WithBot ℕ) := by
      rw [degree_add_eq_left_of_degree_lt hXD2lt, hC2deg]
      obtain ⟨k, rfl⟩ := he
      have : 2 * ((k + k) / 2) = k + k := by omega
      rw [this]
    have hlc : (C ^ 2 + X * D ^ 2).leadingCoeff = 1 := by
      rw [leadingCoeff_add_of_degree_lt' hXD2lt, hC2mon.leadingCoeff]
    exact ⟨hlc, natDegree_eq_of_degree_eq_some hdeg_eq⟩
  · obtain ⟨hDmon, hDdeg⟩ := CP20.Divisor.mem_monics.mp hD
    have hXD2mon : (X * D ^ 2).Monic := monic_X.mul (hDmon.pow 2)
    have hXD2deg : (X * D ^ 2).degree = ((2 * (b / 2) + 1 : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hXD2mon.ne_zero, natDegree_X_mul (hDmon.pow 2).ne_zero,
        natDegree_pow, hDdeg]
    have hC2lt : (C ^ 2).degree < (X * D ^ 2).degree := by
      by_cases hC0 : C = 0
      · rw [hC0, zero_pow (by decide), degree_zero, hXD2deg]
        exact WithBot.bot_lt_coe _
      · have hClt : C.natDegree < b / 2 + 1 :=
          (natDegree_lt_iff_degree_lt hC0).mpr (mem_lowDegPoly.mp hC)
        rw [degree_eq_natDegree (pow_ne_zero 2 hC0), natDegree_pow, hXD2deg]
        exact_mod_cast (show 2 * C.natDegree < 2 * (b / 2) + 1 by omega)
    have hdeg_eq : (C ^ 2 + X * D ^ 2).degree = (b : WithBot ℕ) := by
      rw [degree_add_eq_right_of_degree_lt hC2lt, hXD2deg]
      rw [Nat.not_even_iff_odd] at he
      obtain ⟨k, rfl⟩ := he
      have : 2 * ((2 * k + 1) / 2) + 1 = 2 * k + 1 := by omega
      rw [this]
    have hlc : (C ^ 2 + X * D ^ 2).leadingCoeff = 1 := by
      rw [leadingCoeff_add_of_degree_lt hC2lt, hXD2mon.leadingCoeff]
    exact ⟨hlc, natDegree_eq_of_degree_eq_some hdeg_eq⟩

/-- Exact coordinate summation identity over `monics K b`:
summing any `f : K[X] → M` over `B ∈ monics K b` equals summing `f (C ^ 2 + X * D ^ 2)`
over `D ∈ coordDBox K b` and `C ∈ coordCBox K b`. -/
theorem sum_monics_eq_sum_coord {M : Type*} [AddCommMonoid M] (b : ℕ) (f : K[X] → M) :
    ∑ B ∈ CP20.Divisor.monics K b, f B =
      ∑ D ∈ coordDBox K b, ∑ C ∈ coordCBox K b, f (C ^ 2 + X * D ^ 2) := by
  rw [← Finset.sum_product']
  symm
  let g : K[X] × K[X] → K[X] := fun p => p.2 ^ 2 + X * p.1 ^ 2
  have hmaps : ∀ p ∈ coordDBox K b ×ˢ coordCBox K b, g p ∈ CP20.Divisor.monics K b := by
    intro p hp
    obtain ⟨hD, hC⟩ := Finset.mem_product.mp hp
    exact char2_decomp_mem_monics hC hD
  have hinj : Set.InjOn g ↑(coordDBox K b ×ˢ coordCBox K b) := by
    rintro ⟨D₁, C₁⟩ _ ⟨D₂, C₂⟩ _ heq
    dsimp only [g] at heq
    have huniq := (exists_unique_char2_decomp_fintype (C₁ ^ 2 + X * D₁ ^ 2)).unique
      (y₁ := (C₁, D₁)) (y₂ := (C₂, D₂)) rfl heq
    exact Prod.ext (congrArg Prod.snd huniq) (congrArg Prod.fst huniq)
  have hcard : (coordDBox K b ×ˢ coordCBox K b).card = (CP20.Divisor.monics K b).card := by
    rw [Finset.card_product, card_coordDBox, card_coordCBox, CP20.Divisor.card_monics,
      ← pow_add, add_comm, coordCDim_add_half]
  have himage : (coordDBox K b ×ˢ coordCBox K b).image g = CP20.Divisor.monics K b := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro B hB
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hB
      exact hmaps p hp
    · rw [Finset.card_image_of_injOn hinj, hcard]
  rw [← himage, Finset.sum_image hinj]

/-- Low-degree bad `D` set: `D = 0` or `deg D < b / 2 - t`. -/
def badDLow (K : Type) [Field K] [Fintype K] (b t : ℕ) : Finset K[X] :=
  (coordDBox K b).filter fun D => D = 0 ∨ D.natDegree < b / 2 - t

/-- Square-divisible bad `D` set: nonzero `D` divisible by `E ^ 2` for some monic `E` of degree `≥ t`. -/
def badDSq (K : Type) [Field K] [Fintype K] (b t : ℕ) : Finset K[X] :=
  (coordDBox K b).filter fun D =>
    D ≠ 0 ∧ ∃ E : K[X], E.Monic ∧ t ≤ E.natDegree ∧ E ^ 2 ∣ D

/-- Total discarded bad `D` set. -/
def badDSet (K : Type) [Field K] [Fintype K] (b t : ℕ) : Finset K[X] :=
  badDLow K b t ∪ badDSq K b t

/-- Good `D` set: complement of `badDSet` inside `coordDBox`. -/
def goodDSet (K : Type) [Field K] [Fintype K] (b t : ℕ) : Finset K[X] :=
  coordDBox K b \ badDSet K b t

omit [CharP K 2] in
theorem mem_goodDSet_iff {b t : ℕ} {D : K[X]} :
    D ∈ goodDSet K b t ↔
      D ∈ coordDBox K b ∧ D ≠ 0 ∧ b / 2 - t ≤ D.natDegree ∧
        ∀ E : K[X], E.Monic → E ^ 2 ∣ D → E.natDegree < t := by
  simp only [goodDSet, Finset.mem_sdiff, badDSet, Finset.mem_union, badDLow, badDSq,
    Finset.mem_filter]
  constructor
  · rintro ⟨hD, hnot⟩
    push Not at hnot
    obtain ⟨h1, h2⟩ := hnot
    obtain ⟨hD0, hdeg⟩ := h1 hD
    exact ⟨hD, hD0, hdeg, fun E hEmon hEdvd => by
      by_contra hge
      exact h2 hD hD0 E hEmon (by omega) hEdvd⟩
  · rintro ⟨hD, hD0, hdeg, hsq⟩
    refine ⟨hD, ?_⟩
    rintro (⟨_, h0 | hlt⟩ | ⟨_, _, E, hEmon, hEt, hEdvd⟩)
    · exact hD0 h0
    · omega
    · exact (not_lt_of_ge hEt) (hsq E hEmon hEdvd)

omit [CharP K 2] in
/-- Exact count bound for low-degree `D`: `(badDLow K b t).card ≤ q ^ (b / 2 - t)`. -/
theorem card_badDLow_le (b t : ℕ) :
    (badDLow K b t).card ≤ Fintype.card K ^ (b / 2 - t) := by
  rw [← card_lowDegPoly K (b / 2 - t)]
  refine Finset.card_le_card ?_
  intro D hD
  obtain ⟨hDbox, hcond⟩ := Finset.mem_filter.mp hD
  rw [mem_lowDegPoly]
  rcases hcond with rfl | hlt
  · simp
  · by_cases hD0 : D = 0
    · simp [hD0]
    · rw [degree_eq_natDegree hD0]
      exact_mod_cast hlt

omit [CharP K 2] in
/-- Proportion bound for low-degree `D` when `t ≤ b / 2`: `≤ q ^ (-t)` (and hence `≤ q * q ^ (-t)`). -/
theorem badDLow_ratio_le {b t : ℕ} (ht : t ≤ b / 2) :
    ((badDLow K b t).card : ℝ) / ((coordDBox K b).card : ℝ) ≤
      (Fintype.card K : ℝ) ^ (-(t : ℤ)) := by
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  rw [card_coordDBox, Nat.cast_pow]
  have hle : ((badDLow K b t).card : ℝ) ≤ (Fintype.card K : ℝ) ^ (b / 2 - t) := by
    exact_mod_cast card_badDLow_le (K := K) b t
  calc
    ((badDLow K b t).card : ℝ) / (Fintype.card K : ℝ) ^ (b / 2)
        ≤ (Fintype.card K : ℝ) ^ (b / 2 - t) / (Fintype.card K : ℝ) ^ (b / 2) :=
          div_le_div_of_nonneg_right hle (by positivity)
    _ = (Fintype.card K : ℝ) ^ (-(t : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          field_simp [hqpos.ne']
          rw [← pow_add, Nat.sub_add_cancel ht]

/-- Finite geometric tail bound: for any real `q ≥ 2` and `N : ℕ`, `∑ k ∈ range N, q⁻¹ ^ k ≤ 2`. -/
theorem geom_sum_inv_le_two {q : ℝ} (hq : 2 ≤ q) (N : ℕ) :
    ∑ k ∈ Finset.range N, (q⁻¹) ^ k ≤ 2 := by
  have hqpos : 0 < q := by linarith
  have hq1 : q⁻¹ ≠ 1 := by
    intro h
    have : q = 1 := by
      have := congrArg (fun x => x * q) h
      simp [inv_mul_cancel₀ hqpos.ne'] at this
      exact this.symm
    linarith
  rw [geom_sum_eq hq1]
  have hden : 0 < 1 - q⁻¹ := by
    have : q⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hq
    linarith
  have hpow_nonneg : 0 ≤ (q⁻¹) ^ N := by positivity
  have hrew : ((q⁻¹) ^ N - 1) / (q⁻¹ - 1) = (1 - (q⁻¹) ^ N) / (1 - q⁻¹) := by
    rw [← neg_div_neg_eq]; ring_nf
  rw [hrew]
  calc
    (1 - (q⁻¹) ^ N) / (1 - q⁻¹) ≤ 1 / (1 - q⁻¹) :=
      div_le_div_of_nonneg_right (by linarith) hden.le
    _ = q / (q - 1) := by field_simp [hqpos.ne']
    _ ≤ 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < q - 1)]
      linarith

omit [CharP K 2] in
/-- For fixed `j` with `2 * j ≤ b / 2`, the number of nonzero `D ∈ coordDBox K b` divisible by
`E ^ 2` for some monic `E` of degree `j` is at most `q ^ (b / 2 - j)`. -/
theorem card_badDSq_deg_le (b j : ℕ) (hj : 2 * j ≤ b / 2) :
    ((coordDBox K b).filter fun D =>
        D ≠ 0 ∧ ∃ E : K[X], E.Monic ∧ E.natDegree = j ∧ E ^ 2 ∣ D).card ≤
      Fintype.card K ^ (b / 2 - j) := by
  let S := (coordDBox K b).filter fun D =>
    D ≠ 0 ∧ ∃ E : K[X], E.Monic ∧ E.natDegree = j ∧ E ^ 2 ∣ D
  let T : Finset (K[X] × K[X]) :=
    CP20.Divisor.monics K j ×ˢ
      (if Even b then lowDegPoly K (b / 2 - 2 * j) else CP20.Divisor.monics K (b / 2 - 2 * j))
  have hsub : S ⊆ T.image (fun p => p.1 ^ 2 * p.2) := by
    intro D hD
    obtain ⟨hDbox, hD0, E, hEmon, hEj, Q, rfl⟩ := Finset.mem_filter.mp hD
    have hE2mon : (E ^ 2).Monic := hEmon.pow 2
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hD0
    have hE2deg : (E ^ 2).natDegree = 2 * j := by rw [natDegree_pow, hEj]
    refine Finset.mem_image.mpr ⟨(E, Q), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · exact CP20.Divisor.mem_monics.mpr ⟨hEmon, hEj⟩
    · unfold coordDBox at hDbox
      split_ifs at hDbox ⊢ with he
      · have hlt : (E ^ 2 * Q).natDegree < b / 2 :=
          (natDegree_lt_iff_degree_lt hD0).mpr (mem_lowDegPoly.mp hDbox)
        rw [natDegree_mul hE2mon.ne_zero hQ0, hE2deg] at hlt
        rw [mem_lowDegPoly, degree_eq_natDegree hQ0]
        exact_mod_cast (show Q.natDegree < b / 2 - 2 * j by omega)
      · obtain ⟨hmon, hdeg⟩ := CP20.Divisor.mem_monics.mp hDbox
        have hQmon : Q.Monic := hE2mon.of_mul_monic_left hmon
        rw [natDegree_mul hE2mon.ne_zero hQ0, hE2deg] at hdeg
        exact CP20.Divisor.mem_monics.mpr ⟨hQmon, show Q.natDegree = b / 2 - 2 * j by omega⟩
  have hcardT : T.card = Fintype.card K ^ (b / 2 - j) := by
    simp only [T, Finset.card_product, CP20.Divisor.card_monics]
    split_ifs
    · rw [card_lowDegPoly, ← pow_add]
      congr 1; omega
    · rw [CP20.Divisor.card_monics, ← pow_add]
      congr 1; omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (le_of_eq hcardT))

omit [CharP K 2] in
/-- Proportion bound for square-divisible `D`: `≤ 2 * q ^ (-t)` for all `q ≥ 2` (including `q = 2`). -/
theorem badDSq_ratio_le (b t : ℕ) :
    ((badDSq K b t).card : ℝ) / ((coordDBox K b).card : ℝ) ≤
      2 * (Fintype.card K : ℝ) ^ (-(t : ℤ)) := by
  have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by
    have : 2 ≤ Fintype.card K := Fintype.one_lt_card
    exact_mod_cast this
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := by linarith
  set u := b / 2
  set m := u / 2 + 1
  have hsub : badDSq K b t ⊆ (Finset.Ico t m).biUnion (fun j =>
      (coordDBox K b).filter fun D =>
        D ≠ 0 ∧ ∃ E : K[X], E.Monic ∧ E.natDegree = j ∧ E ^ 2 ∣ D) := by
    intro D hD
    obtain ⟨hDbox, hD0, E, hEmon, hEt, hEdvd⟩ := Finset.mem_filter.mp hD
    have hE2le : (E ^ 2).natDegree ≤ D.natDegree := natDegree_le_of_dvd hEdvd hD0
    have hDle : D.natDegree ≤ u := natDegree_le_of_mem_coordDBox hDbox
    rw [natDegree_pow] at hE2le
    refine Finset.mem_biUnion.mpr ⟨E.natDegree, Finset.mem_Ico.mpr ⟨hEt, by omega⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨hDbox, hD0, E, hEmon, rfl, hEdvd⟩
  have hcard_le : ((badDSq K b t).card : ℝ) ≤
      ∑ j ∈ Finset.Ico t m, ((Fintype.card K : ℝ) ^ (u - j)) := by
    have hnat : (badDSq K b t).card ≤ ∑ j ∈ Finset.Ico t m, Fintype.card K ^ (u - j) := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_Ico.mp hj
      exact card_badDSq_deg_le b j (by omega)
    exact_mod_cast hnat
  rw [card_coordDBox, Nat.cast_pow]
  calc
    ((badDSq K b t).card : ℝ) / (Fintype.card K : ℝ) ^ u
        ≤ (∑ j ∈ Finset.Ico t m, (Fintype.card K : ℝ) ^ (u - j)) / (Fintype.card K : ℝ) ^ u :=
          div_le_div_of_nonneg_right hcard_le (by positivity)
    _ = ∑ j ∈ Finset.Ico t m, ((Fintype.card K : ℝ) ^ (u - j) / (Fintype.card K : ℝ) ^ u) := by
          rw [div_eq_mul_inv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => (div_eq_mul_inv _ _).symm
    _ = ∑ j ∈ Finset.Ico t m, (Fintype.card K : ℝ) ^ (-(j : ℤ)) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_Ico.mp hj
          have hju : j ≤ u := by omega
          rw [zpow_neg, zpow_natCast]
          field_simp [hqpos.ne']
          rw [← pow_add, Nat.sub_add_cancel hju]
    _ ≤ (Fintype.card K : ℝ) ^ (-(t : ℤ)) * ∑ k ∈ Finset.range (m - t), ((Fintype.card K : ℝ)⁻¹) ^ k := by
          by_cases htm : t ≤ m
          · have hbij : ∑ j ∈ Finset.Ico t m, (Fintype.card K : ℝ) ^ (-(j : ℤ)) =
                ∑ k ∈ Finset.range (m - t), (Fintype.card K : ℝ) ^ (-((t + k : ℕ) : ℤ)) := by
              refine Finset.sum_bij (fun j _ => j - t) ?_ ?_ ?_ ?_
              · intro j hj
                rw [Finset.mem_Ico] at hj
                rw [Finset.mem_range]; omega
              · intro j₁ hj₁ j₂ hj₂ heq
                rw [Finset.mem_Ico] at hj₁ hj₂; omega
              · intro k hk
                rw [Finset.mem_range] at hk
                exact ⟨t + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro j hj
                rw [Finset.mem_Ico] at hj
                congr 1; omega
            rw [hbij, Finset.mul_sum]
            refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
            rw [Nat.cast_add, neg_add, zpow_add₀ hqpos.ne', zpow_neg, zpow_natCast,
              zpow_neg, zpow_natCast, inv_pow]
          · have hempty : Finset.Ico t m = ∅ := Finset.Ico_eq_empty (by omega)
            rw [hempty, Finset.sum_empty]
            positivity
    _ ≤ (Fintype.card K : ℝ) ^ (-(t : ℤ)) * 2 :=
          mul_le_mul_of_nonneg_left (geom_sum_inv_le_two hq2 (m - t)) (by positivity)
    _ = 2 * (Fintype.card K : ℝ) ^ (-(t : ℤ)) := mul_comm _ _

omit [CharP K 2] in
/-- Combined bad-`D` proportion bound: when `t ≤ b / 2`,
`|(badDSet K b t)| / |(coordDBox K b)| ≤ 3 * q ^ (-t)`. -/
theorem badDSet_ratio_le {b t : ℕ} (ht : t ≤ b / 2) :
    ((badDSet K b t).card : ℝ) / ((coordDBox K b).card : ℝ) ≤
      3 * (Fintype.card K : ℝ) ^ (-(t : ℤ)) := by
  have hunion : ((badDSet K b t).card : ℝ) ≤
      ((badDLow K b t).card : ℝ) + ((badDSq K b t).card : ℝ) := by
    exact_mod_cast Finset.card_union_le (badDLow K b t) (badDSq K b t)
  have h1 := badDLow_ratio_le (K := K) ht
  have h2 := badDSq_ratio_le (K := K) b t
  calc
    ((badDSet K b t).card : ℝ) / ((coordDBox K b).card : ℝ)
        ≤ (((badDLow K b t).card : ℝ) + ((badDSq K b t).card : ℝ)) / ((coordDBox K b).card : ℝ) :=
          div_le_div_of_nonneg_right hunion (by positivity)
    _ = ((badDLow K b t).card : ℝ) / ((coordDBox K b).card : ℝ) +
        ((badDSq K b t).card : ℝ) / ((coordDBox K b).card : ℝ) := add_div _ _ _
    _ ≤ (Fintype.card K : ℝ) ^ (-(t : ℤ)) + 2 * (Fintype.card K : ℝ) ^ (-(t : ℤ)) :=
          add_le_add h1 h2
    _ = 3 * (Fintype.card K : ℝ) ^ (-(t : ℤ)) := by ring

/-- Good prime factors of `D` relative to `(Astar, H)`:
monic irreducible `P` dividing `D` with multiplicity `1` and dividing neither `Astar` nor `H`. -/
def goodPrimes (D Astar H : K[X]) : Finset K[X] :=
  (CP20.Divisor.primes D).filter fun P =>
    (normalizedFactors D).count P = 1 ∧ ¬ P ∣ Astar ∧ ¬ P ∣ H

/-- Product of all good prime factors of `D` relative to `(Astar, H)`. -/
def goodMod (D Astar H : K[X]) : K[X] :=
  CP20.Divisor.block (goodPrimes D Astar H)

omit [Fintype K] [CharP K 2] in
/-- Degree sum over `primes D` weighted by multiplicity equals `D.natDegree` for nonzero `D`. -/
theorem natDegree_eq_sum_primes_count {D : K[X]} (hD : D ≠ 0) :
    D.natDegree = ∑ P ∈ CP20.Divisor.primes D, (normalizedFactors D).count P * P.natDegree := by
  have hprod : Associated (normalizedFactors D).prod D := prod_normalizedFactors hD
  have hmon : ∀ P ∈ normalizedFactors D, P.Monic := fun P hP =>
    ((Polynomial.mem_normalizedFactors_iff hD).mp hP).2.1
  have hprod_ne : (normalizedFactors D).prod ≠ 0 :=
    Multiset.prod_ne_zero fun h0 => (hmon 0 h0).ne_zero rfl
  have hdeg : D.natDegree = ((normalizedFactors D).prod).natDegree :=
    le_antisymm (natDegree_le_of_dvd hprod.symm.dvd hprod_ne)
      (natDegree_le_of_dvd hprod.dvd hD)
  have hprod_deg : ∀ s : Multiset K[X], (∀ P ∈ s, P ≠ 0) →
      s.prod.natDegree = (s.map Polynomial.natDegree).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | @cons P s ih =>
      intro hnz
      have hP0 : P ≠ 0 := hnz P (Multiset.mem_cons_self P s)
      have hs0 : s.prod ≠ 0 :=
        Multiset.prod_ne_zero fun h0 => hnz 0 (Multiset.mem_cons_of_mem h0) rfl
      rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, natDegree_mul hP0 hs0,
        ih fun Q hQ => hnz Q (Multiset.mem_cons_of_mem hQ)]
  rw [hdeg, hprod_deg (normalizedFactors D) (fun P hP => (hmon P hP).ne_zero),
    CP20.Divisor.primes, Finset.sum_multiset_map_count]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [smul_eq_mul]

omit [Fintype K] [CharP K 2] in
/-- Repeated-prime degree bound: if `D ≠ 0` has no monic square divisor `E ^ 2 ∣ D` with
`deg E ≥ t`, then the total degree (with multiplicity) of all primes with multiplicity `≥ 2`
in `D` is strictly less than `3 * t` (when `t ≥ 1`; in general `≤ 3 * (t - 1)` and `< 3 * t`
whenever `E.natDegree < t` holds for all monic `E` with `E ^ 2 ∣ D`). -/
theorem repeated_primes_degree_lt {D : K[X]} {t : ℕ} (hD : D ≠ 0)
    (hnoSq : ∀ E : K[X], E.Monic → E ^ 2 ∣ D → E.natDegree < t) :
    ∑ P ∈ (CP20.Divisor.primes D).filter (fun P => 2 ≤ (normalizedFactors D).count P),
      (normalizedFactors D).count P * P.natDegree < 3 * t := by
  let S2 := (CP20.Divisor.primes D).filter fun P => 2 ≤ (normalizedFactors D).count P
  let E : K[X] := ∏ P ∈ S2, P ^ ((normalizedFactors D).count P / 2)
  have hPmon : ∀ P ∈ S2, P.Monic := fun P hP =>
    ((CP20.Divisor.mem_primes hD).mp (Finset.mem_filter.mp hP).1).2.1
  have hEmon : E.Monic := monic_prod_of_monic S2 _ fun P hP => (hPmon P hP).pow _
  have hEdeg : E.natDegree = ∑ P ∈ S2, ((normalizedFactors D).count P / 2) * P.natDegree := by
    rw [natDegree_prod_of_monic S2 _ (fun P hP => (hPmon P hP).pow _)]
    refine Finset.sum_congr rfl fun P _ => natDegree_pow P _
  have hE2dvd : E ^ 2 ∣ D := by
    have hE2eq : E ^ 2 = ∏ P ∈ S2, P ^ (2 * ((normalizedFactors D).count P / 2)) := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun P _ => ?_
      rw [← pow_mul, mul_comm]
    rw [hE2eq]
    have hE2ne : (∏ P ∈ S2, P ^ (2 * ((normalizedFactors D).count P / 2))) ≠ 0 := by
      rw [← hE2eq]; exact (hEmon.pow 2).ne_zero
    rw [dvd_iff_normalizedFactors_le_normalizedFactors hE2ne hD]
    have hnf : ∀ T : Finset K[X], T ⊆ S2 →
        normalizedFactors (∏ P ∈ T, P ^ (2 * ((normalizedFactors D).count P / 2))) =
          ∑ P ∈ T, Multiset.replicate (2 * ((normalizedFactors D).count P / 2)) P := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | @insert P T' hP ih =>
        intro hsub
        have hPS2 : P ∈ S2 := hsub (Finset.mem_insert_self P T')
        have hT'sub : T' ⊆ S2 := fun Q hQ => hsub (Finset.mem_insert_of_mem hQ)
        obtain ⟨hPirr, hPm, _⟩ := (CP20.Divisor.mem_primes hD).mp (Finset.mem_filter.mp hPS2).1
        have hPpow_ne : P ^ (2 * ((normalizedFactors D).count P / 2)) ≠ 0 :=
          pow_ne_zero _ hPm.ne_zero
        have hT'prod_ne : (∏ Q ∈ T', Q ^ (2 * ((normalizedFactors D).count Q / 2))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun Q hQ => pow_ne_zero _ (hPmon Q (hT'sub hQ)).ne_zero
        rw [Finset.prod_insert hP, Finset.sum_insert hP,
          normalizedFactors_mul hPpow_ne hT'prod_ne,
          normalizedFactors_pow, normalizedFactors_irreducible hPirr,
          hPm.normalize_eq_self, Multiset.nsmul_singleton, ih hT'sub]
    rw [hnf S2 (Finset.Subset.refl S2), Multiset.le_iff_count]
    intro Q
    rw [Multiset.count_sum']
    by_cases hQ : Q ∈ S2
    · rw [Finset.sum_eq_single Q]
      · rw [Multiset.count_replicate_self]
        omega
      · intro P _ hPQ
        rw [Multiset.count_replicate, ite_eq_right hPQ]
      · intro hnot; exact (hnot hQ).elim
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro P hP
        have hPQ : P ≠ Q := fun h => hQ (h ▸ hP)
        rw [Multiset.count_replicate, ite_eq_right hPQ]
  have hElt : E.natDegree < t := hnoSq E hEmon hE2dvd
  calc
    ∑ P ∈ S2, (normalizedFactors D).count P * P.natDegree
        ≤ ∑ P ∈ S2, (3 * ((normalizedFactors D).count P / 2)) * P.natDegree := by
          refine Finset.sum_le_sum fun P hP => ?_
          have hge2 : 2 ≤ (normalizedFactors D).count P := (Finset.mem_filter.mp hP).2
          exact Nat.mul_le_mul_right P.natDegree (by omega)
    _ = 3 * ∑ P ∈ S2, ((normalizedFactors D).count P / 2) * P.natDegree := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun P _ => by ring
    _ = 3 * E.natDegree := by rw [← hEdeg]
    _ < 3 * t := by omega

omit [Fintype K] [CharP K 2] in
/-- Exact degree lower bound for the good-prime product `goodMod D Astar H`:
`D.natDegree ≤ (goodMod D Astar H).natDegree + 3 * t + Astar.natDegree + H.natDegree`. -/
theorem goodMod_degree_ge {D Astar H : K[X]} {t : ℕ}
    (hD : D ≠ 0) (hAstar : Astar ≠ 0) (hH : H ≠ 0)
    (hnoSq : ∀ E : K[X], E.Monic → E ^ 2 ∣ D → E.natDegree < t) :
    D.natDegree ≤ (goodMod D Astar H).natDegree + 3 * t + Astar.natDegree + H.natDegree := by
  let S := CP20.Divisor.primes D
  let SG := goodPrimes D Astar H
  let S2 := S.filter fun P => 2 ≤ (normalizedFactors D).count P
  let SA := S.filter fun P => P ∣ Astar
  let SH := S.filter fun P => P ∣ H
  have hD0_mon : ∀ P ∈ S, P.Monic := fun P hP => ((CP20.Divisor.mem_primes hD).mp hP).2.1
  have hGdeg : (goodMod D Astar H).natDegree = ∑ P ∈ SG, P.natDegree := by
    unfold goodMod CP20.Divisor.block
    exact natDegree_prod_of_monic SG _ fun P hP => hD0_mon P (Finset.mem_filter.mp hP).1
  have hSA_le : ∑ P ∈ SA, P.natDegree ≤ Astar.natDegree := by
    have hsub : SA ⊆ CP20.Divisor.primes Astar := by
      intro P hP
      obtain ⟨hPS, hPA⟩ := Finset.mem_filter.mp hP
      obtain ⟨hPi, hPm, _⟩ := (CP20.Divisor.mem_primes hD).mp hPS
      exact (CP20.Divisor.mem_primes hAstar).mpr ⟨hPi, hPm, hPA⟩
    have hmonA : (C Astar.leadingCoeff⁻¹ * Astar).Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hAstar)]
    have hsub' : SA ⊆ CP20.Divisor.primes (C Astar.leadingCoeff⁻¹ * Astar) := by
      intro P hP
      obtain ⟨hPi, hPm, hPA⟩ := (CP20.Divisor.mem_primes hAstar).mp (hsub hP)
      exact (CP20.Divisor.mem_primes hmonA.ne_zero).mpr ⟨hPi, hPm, dvd_mul_of_dvd_right hPA _⟩
    obtain ⟨_, hdvd, _, hdeg, _⟩ := CP20.Divisor.block_props hmonA hsub'
    have hle := natDegree_le_of_dvd hdvd hmonA.ne_zero
    rw [hdeg, CP20.Divisor.weight, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hAstar))] at hle
    exact hle
  have hSH_le : ∑ P ∈ SH, P.natDegree ≤ H.natDegree := by
    have hsub : SH ⊆ CP20.Divisor.primes H := by
      intro P hP
      obtain ⟨hPS, hPH⟩ := Finset.mem_filter.mp hP
      obtain ⟨hPi, hPm, _⟩ := (CP20.Divisor.mem_primes hD).mp hPS
      exact (CP20.Divisor.mem_primes hH).mpr ⟨hPi, hPm, hPH⟩
    have hmonH : (C H.leadingCoeff⁻¹ * H).Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hH)]
    have hsub' : SH ⊆ CP20.Divisor.primes (C H.leadingCoeff⁻¹ * H) := by
      intro P hP
      obtain ⟨hPi, hPm, hPH⟩ := (CP20.Divisor.mem_primes hH).mp (hsub hP)
      exact (CP20.Divisor.mem_primes hmonH.ne_zero).mpr ⟨hPi, hPm, dvd_mul_of_dvd_right hPH _⟩
    obtain ⟨_, hdvd, _, hdeg, _⟩ := CP20.Divisor.block_props hmonH hsub'
    have hle := natDegree_le_of_dvd hdvd hmonH.ne_zero
    rw [hdeg, CP20.Divisor.weight, natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hH))] at hle
    exact hle
  have hS2_lt := repeated_primes_degree_lt hD hnoSq
  have hcover : S ⊆ SG ∪ (S2 ∪ (SA ∪ SH)) := by
    intro P hP
    have hpos : 1 ≤ (normalizedFactors D).count P :=
      Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hP)
    by_cases h2 : 2 ≤ (normalizedFactors D).count P
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, h2⟩))
    · have h1 : (normalizedFactors D).count P = 1 := by omega
      by_cases hA : P ∣ Astar
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, hA⟩)))
      · by_cases hHp : P ∣ H
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, hHp⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, h1, hA, hHp⟩)
  -- Split S into S2 and S \ S2 (where count = 1)
  have hsplit : D.natDegree =
      (∑ P ∈ S2, (normalizedFactors D).count P * P.natDegree) +
        ∑ P ∈ S \ S2, P.natDegree := by
    rw [natDegree_eq_sum_primes_count hD]
    have hdisj : Disjoint S2 (S \ S2) := Finset.disjoint_sdiff
    have hunion : S2 ∪ (S \ S2) = S := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
    change ∑ P ∈ S, (normalizedFactors D).count P * P.natDegree = _
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_congr rfl fun P hP => ?_
    obtain ⟨hPS, hnot2⟩ := Finset.mem_sdiff.mp hP
    have hpos : 1 ≤ (normalizedFactors D).count P :=
      Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hPS)
    have hnot2' : ¬ 2 ≤ (normalizedFactors D).count P := fun h => hnot2 (Finset.mem_filter.mpr ⟨hPS, h⟩)
    have h1 : (normalizedFactors D).count P = 1 := by omega
    rw [h1, one_mul]
  have hsub_sdiff : S \ S2 ⊆ SG ∪ (SA ∪ SH) := by
    intro P hP
    obtain ⟨hPS, hnot2⟩ := Finset.mem_sdiff.mp hP
    have hmem := hcover hPS
    rcases Finset.mem_union.mp hmem with h1 | h234
    · exact Finset.mem_union_left _ h1
    · rcases Finset.mem_union.mp h234 with h2 | h34
      · exact (hnot2 h2).elim
      · exact Finset.mem_union_right _ h34
  have hsum_union_le : ∀ A B : Finset K[X],
      ∑ P ∈ A ∪ B, P.natDegree ≤ (∑ P ∈ A, P.natDegree) + ∑ P ∈ B, P.natDegree := by
    intro A B
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := Polynomial.natDegree)
    omega
  have hsum_sdiff : ∑ P ∈ S \ S2, P.natDegree ≤
      (∑ P ∈ SG, P.natDegree) + (∑ P ∈ SA, P.natDegree) + (∑ P ∈ SH, P.natDegree) := by
    calc
      ∑ P ∈ S \ S2, P.natDegree ≤ ∑ P ∈ SG ∪ (SA ∪ SH), P.natDegree :=
        Finset.sum_le_sum_of_subset hsub_sdiff
      _ ≤ (∑ P ∈ SG, P.natDegree) + ∑ P ∈ SA ∪ SH, P.natDegree :=
        hsum_union_le _ _
      _ ≤ (∑ P ∈ SG, P.natDegree) + ((∑ P ∈ SA, P.natDegree) + ∑ P ∈ SH, P.natDegree) :=
        Nat.add_le_add_left (hsum_union_le _ _) _
      _ = (∑ P ∈ SG, P.natDegree) + (∑ P ∈ SA, P.natDegree) + (∑ P ∈ SH, P.natDegree) := by omega
  change (∑ P ∈ S2, (normalizedFactors D).count P * P.natDegree) < 3 * t at hS2_lt
  omega

omit [CharP K 2] in
/-- Combined bad-`D` counting package (`bad_D_count_bound`) summarizing parts (a), (b), and (c). -/
theorem bad_D_count_bound {b t : ℕ} (ht : t ≤ b / 2) :
    (((badDLow K b t).card : ℝ) / ((coordDBox K b).card : ℝ) ≤
        (Fintype.card K : ℝ) * (Fintype.card K : ℝ) ^ (-(t : ℤ))) ∧
    (((badDSq K b t).card : ℝ) / ((coordDBox K b).card : ℝ) ≤
        2 * (Fintype.card K : ℝ) ^ (-(t : ℤ))) ∧
    (((badDSet K b t).card : ℝ) / ((coordDBox K b).card : ℝ) ≤
        3 * (Fintype.card K : ℝ) ^ (-(t : ℤ))) ∧
    (∀ D ∈ goodDSet K b t, ∀ Astar H : K[X], Astar ≠ 0 → H ≠ 0 →
      D.natDegree ≤ (goodMod D Astar H).natDegree + 3 * t + Astar.natDegree + H.natDegree) := by
  have hq1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  refine ⟨?_, badDSq_ratio_le b t, badDSet_ratio_le ht, ?_⟩
  · calc
      ((badDLow K b t).card : ℝ) / ((coordDBox K b).card : ℝ)
          ≤ (Fintype.card K : ℝ) ^ (-(t : ℤ)) := badDLow_ratio_le ht
      _ = 1 * (Fintype.card K : ℝ) ^ (-(t : ℤ)) := (one_mul _).symm
      _ ≤ (Fintype.card K : ℝ) * (Fintype.card K : ℝ) ^ (-(t : ℤ)) :=
          mul_le_mul_of_nonneg_right hq1 (by positivity)
  · intro D hD Astar H hAstar hH
    obtain ⟨_, hD0, _, hnoSq⟩ := mem_goodDSet_iff.mp hD
    exact goodMod_degree_ge hD0 hAstar hH hnoSq

omit [CharP K 2] in
/-- Under `CP20-Q4` parameters (`n ≥ 1000`, `1 ≤ d ≤ n / 10^6`, `r ≤ n / 1000`, `b = n + d - r`,
`t = n / 50`, `deg Astar ≤ 2 * r`, `deg H ≤ d + 2 * r`), every good `D ∈ goodDSet K b t`
satisfies `(goodMod D Astar H).natDegree ≥ 0.40 * n`. -/
theorem goodMod_degree_ge_point_four {n d r : ℕ} {D Astar H : K[X]}
    (hn : 1000 ≤ n) (hd : d ≤ n / 1000000) (hr : r ≤ n / 1000)
    (hD : D ∈ goodDSet K (n + d - r) (n / 50))
    (hAstar0 : Astar ≠ 0) (hH0 : H ≠ 0)
    (hAstarDeg : Astar.natDegree ≤ 2 * r) (hHDeg : H.natDegree ≤ d + 2 * r) :
    (0.40 : ℝ) * (n : ℝ) ≤ ((goodMod D Astar H).natDegree : ℝ) := by
  obtain ⟨_, hD0, hDdeg, hnoSq⟩ := mem_goodDSet_iff.mp hD
  have hge := goodMod_degree_ge hD0 hAstar0 hH0 hnoSq
  have hd_mul : d * 1000000 ≤ n := Nat.mul_le_of_le_div 1000000 d n hd
  have hr_mul : r * 1000 ≤ n := Nat.mul_le_of_le_div 1000 r n hr
  have ht_mul : 50 * (n / 50) ≤ n := Nat.mul_div_le n 50
  have hu_mul : n + d - r - 1 ≤ 2 * ((n + d - r) / 2) := by
    have := Nat.div_add_mod (n + d - r) 2
    have := Nat.mod_lt (n + d - r) (by decide : 0 < 2)
    omega
  have hnat : 40 * n ≤ 100 * (goodMod D Astar H).natDegree := by omega
  have hreal : (40 : ℝ) * (n : ℝ) ≤ 100 * ((goodMod D Astar H).natDegree : ℝ) := by
    exact_mod_cast hnat
  linarith

end BadDCounting

/-! ### 2. Residue-field trace duality and CRT Kloosterman product bound -/

section CRTKloosterman

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- Single explicit classical Weil / Carlitz–Uchiyama hypothesis across all finite residue fields
of characteristic two. Since a prime `P ∈ K[X]` of degree `d` has residue field
`AdjoinRoot P ≅ 𝔽_{q^d}`, applying `BHQ4.WeilKloostermanHyp` at each prime place `P` requires
this hypothesis across the finite extensions `L` of `𝔽₂`. -/
def WeilKloostermanAll : Prop :=
  ∀ (L : Type) [Field L] [Fintype L] [CharP L 2], WeilKloostermanHyp L

omit [Fintype K] [CharP K 2] in
/-- Right cancellation of a common nonzero factor in `resInf`:
`resInf (F * G) (A * G) = resInf F A`. -/
theorem resInf_mul_right {F G : K[X]} (hF : F ≠ 0) (hG : G ≠ 0) (A : K[X]) :
    resInf (F * G) (A * G) = resInf F A := by
  have h := resInf_mul_add_eq hF hG A 0
  simp only [zero_mul, add_zero, resInf_zero] at h
  exact h

omit [Fintype K] [CharP K 2] in
/-- Left scalar linearity of `resInf F`: `resInf F (C c * A) = c * resInf F A`. -/
theorem resInf_C_mul_left {F : K[X]} (hF : F ≠ 0) (c : K) (A : K[X]) :
    resInf F (C c * A) = c * resInf F A := by
  by_cases hc0 : c = 0
  · simp [hc0]
  symm
  rw [← atInfinity_iff_eq_resInf hF]
  obtain ⟨R, hd, hdeg, hrc⟩ := atInfinity_resInf hF A
  refine ⟨C c * R, ?_, ?_, ?_⟩
  · rw [← mul_sub]; exact dvd_mul_of_dvd_right hd (C c)
  · by_cases hR0 : R = 0
    · simp [hR0]
    · rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr hc0) hR0), natDegree_C_mul hc0,
        ← degree_eq_natDegree hR0]
      exact hdeg
  · rw [coeff_C_mul, hrc]; ring

omit [Fintype K] [CharP K 2] in
/-- Denominator scalar scaling for `resInf`:
for `c ≠ 0` and `F ≠ 0`, `resInf (C c * F) A = resInf F (C c⁻¹ * A)`. -/
theorem resInf_C_mul_den {F : K[X]} (hF : F ≠ 0) {c : K} (hc : c ≠ 0) (A : K[X]) :
    resInf (C c * F) A = resInf F (C c⁻¹ * A) := by
  have hCc : (C c : K[X]) ≠ 0 := C_ne_zero.mpr hc
  have hCF : C c * F ≠ 0 := mul_ne_zero hCc hF
  symm
  rw [← atInfinity_iff_eq_resInf hCF]
  obtain ⟨R, hd, hdeg, hrc⟩ := atInfinity_resInf hF (C c⁻¹ * A)
  refine ⟨C c * R, ?_, ?_, ?_⟩
  · have hsub : A - C c * R = C c * (C c⁻¹ * A - R) := by
      rw [mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]
    rw [hsub]
    exact mul_dvd_mul_left (C c) hd
  · rw [natDegree_C_mul hc]
    by_cases hR0 : R = 0
    · simp [hR0]
    · rw [degree_eq_natDegree (mul_ne_zero hCc hR0), natDegree_C_mul hc,
        ← degree_eq_natDegree hR0]
      exact hdeg
  · rw [natDegree_C_mul hc, coeff_C_mul, leadingCoeff_mul, leadingCoeff_C, hrc]
    ring

omit [Fintype K] [CharP K 2] in
/-- `resInf F A = 0` whenever `F ∣ A` (`F ≠ 0`). -/
theorem resInf_eq_zero_of_dvd {F A : K[X]} (_hF : F ≠ 0) (hdvd : F ∣ A) :
    resInf F A = 0 := by
  have h : F ∣ (A - 0) := by simpa using hdvd
  rw [resInf_congr_of_dvd_sub h, resInf_zero]

/-- Duality over `ZMod 2` on any finite field `L` of characteristic two:
every additive homomorphism `f : L →+ ZMod 2` is of the form `z ↦ absTrace (c * z)`. -/
theorem exists_absTrace_mul_eq_addHom {L : Type} [Field L] [Fintype L] [CharP L 2]
    (f : L →+ ZMod 2) :
    ∃ c : L, ∀ z : L, f z = absTrace (c * z) := by
  let _ : Algebra (ZMod 2) L := ZMod.algebra L 2
  let b := Module.finBasis (ZMod 2) L
  let Φ : L → (Fin (Module.finrank (ZMod 2) L) → ZMod 2) :=
    fun c i => absTrace (c * b i)
  have hinj : Function.Injective Φ := by
    intro c₁ c₂ h
    by_contra hne
    obtain ⟨w, hw⟩ := exists_absTrace_eq_one (K := L)
    have hsub : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
    set z : L := (c₁ - c₂)⁻¹ * w
    have hz : z = ∑ i, b.repr z i • b i := (b.sum_repr z).symm
    have h0 : absTrace ((c₁ - c₂) * z) = 0 := by
      rw [hz, Finset.mul_sum]
      have hsum : ∀ s : Finset (Fin (Module.finrank (ZMod 2) L)),
          absTrace (∑ i ∈ s, (c₁ - c₂) * (b.repr z i • b i)) = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, absTrace_add, ih, add_zero]
          rcases CP20.Parity.bit (b.repr z i) with hbit | hbit
          · simp [hbit]
          · simp only [hbit, one_smul]
            have hbi : absTrace (c₁ * b i) = absTrace (c₂ * b i) := congrFun h i
            rw [sub_mul, CharTwo.sub_eq_add, absTrace_add, hbi, CharTwo.add_self_eq_zero]
      exact hsum Finset.univ
    rw [show (c₁ - c₂) * z = w by simp [z, mul_inv_cancel_left₀ hsub], hw] at h0
    exact one_ne_zero h0
  have hcard : Fintype.card L = Fintype.card (Fin (Module.finrank (ZMod 2) L) → ZMod 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact card_eq_two_pow_finrank L
  have hbij : Function.Bijective Φ :=
    (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩
  obtain ⟨c, hc⟩ := hbij.2 (fun i => f (b i))
  refine ⟨c, fun z => ?_⟩
  have hz : z = ∑ i, b.repr z i • b i := (b.sum_repr z).symm
  rw [hz, Finset.mul_sum, map_sum]
  have hterm : ∀ i, f (b.repr z i • b i) = absTrace (c * (b.repr z i • b i)) := by
    intro i
    rcases CP20.Parity.bit (b.repr z i) with hbit | hbit
    · simp [hbit]
    · simp only [hbit, one_smul]
      exact (congrFun hc i).symm
  have hsum : ∀ s : Finset (Fin (Module.finrank (ZMod 2) L)),
      ∑ i ∈ s, f (b.repr z i • b i) =
        absTrace (∑ i ∈ s, c * (b.repr z i • b i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, absTrace_add, ih, hterm i]
  exact hsum Finset.univ

/-- Local Weil Kloosterman bound at an irreducible monic prime `P ∈ K[X]`:
for any `a, v : K[X]` with `¬ P ∣ a`,
`|∑_{x ∈ (lowDegPoly K P.natDegree).erase 0} ψ(resInf P (a * modInv P x + v * x))| ≤ 2 * q ^ (deg P / 2)`. -/
theorem local_kloosterman_sum_bound (hWeil : WeilKloostermanAll)
    {P : K[X]} (hPmon : P.Monic) (hPirr : Irreducible P)
    {a v : K[X]} (ha : ¬ P ∣ a) :
    |∑ x ∈ (lowDegPoly K P.natDegree).erase 0,
        (psi (resInf P (a * modInv P x + v * x)) : ℝ)| ≤
      2 * (Fintype.card K : ℝ) ^ ((P.natDegree : ℝ) / 2) := by
  have : Fact (Irreducible P) := ⟨hPirr⟩
  let L := AdjoinRoot P
  let pb := AdjoinRoot.powerBasis hPmon.ne_zero
  let : Fintype L := Fintype.ofEquiv (Fin pb.dim → K) pb.basis.equivFun.symm.toEquiv
  let : CharP L 2 :=
    charP_of_injective_algebraMap (algebraMap K L).injective 2
  have hcardL : Fintype.card L = Fintype.card K ^ P.natDegree := by
    have he := Fintype.card_congr pb.basis.equivFun.toEquiv
    rw [Fintype.card_fun, Fintype.card_fin, AdjoinRoot.powerBasis_dim] at he
    exact he
  -- Well-defined additive map `AdjoinRoot P →+ ZMod 2` induced by `A ↦ absTrace (resInf P A)`
  have hlift : ∀ z : L, ∃ A : K[X], AdjoinRoot.mk P A = z := AdjoinRoot.mk_surjective
  let resFun : L → ZMod 2 := fun z => absTrace (resInf P (hlift z).choose)
  have hresFun_mk : ∀ A : K[X], resFun (AdjoinRoot.mk P A) = absTrace (resInf P A) := by
    intro A
    dsimp only [resFun]
    have hdiff : AdjoinRoot.mk P ((hlift (AdjoinRoot.mk P A)).choose - A) = 0 := by
      rw [map_sub, (hlift (AdjoinRoot.mk P A)).choose_spec, sub_self]
    have hdvd : P ∣ ((hlift (AdjoinRoot.mk P A)).choose - A) :=
      AdjoinRoot.mk_eq_zero.mp hdiff
    rw [resInf_congr_of_dvd_sub hdvd]
  let resHom : L →+ ZMod 2 :=
    { toFun := resFun
      map_zero' := by
        rw [← map_zero (AdjoinRoot.mk P), hresFun_mk, resInf_zero, absTrace_zero]
      map_add' := fun z₁ z₂ => by
        obtain ⟨A₁, rfl⟩ := hlift z₁
        obtain ⟨A₂, rfl⟩ := hlift z₂
        rw [← map_add, hresFun_mk, hresFun_mk, hresFun_mk, resInf_add hPmon.ne_zero, absTrace_add] }
  obtain ⟨cP, hcP⟩ := exists_absTrace_mul_eq_addHom resHom
  have hcP_ne : cP ≠ 0 := by
    intro hc0
    obtain ⟨w, hw⟩ := exists_absTrace_eq_one (K := K)
    have hPpos : 1 ≤ P.natDegree := hPirr.natDegree_pos
    let A₀ : K[X] := C w * X ^ (P.natDegree - 1)
    have hA₀deg : A₀.degree < (P.natDegree : WithBot ℕ) :=
      (degree_C_mul_X_pow_le (P.natDegree - 1) w).trans_lt (by exact_mod_cast (show P.natDegree - 1 < P.natDegree by omega))
    have hresA₀ : resInf P A₀ = w := by
      rw [resInf_of_degree_lt hPmon hA₀deg, coeff_C_mul, coeff_X_pow_self, mul_one]
    have h1 := hcP (AdjoinRoot.mk P A₀)
    simp only [resHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hresFun_mk, hresA₀, hw, hc0,
      zero_mul, absTrace_zero] at h1
    exact one_ne_zero h1
  have hpsi_mk : ∀ A : K[X], psi (resInf P A) = psi (cP * AdjoinRoot.mk P A) := by
    intro A
    unfold psi
    have h1 := hcP (AdjoinRoot.mk P A)
    simp only [resHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hresFun_mk] at h1
    rw [h1]
  -- Bijection `x ↦ AdjoinRoot.mk P x` from `(lowDegPoly K P.natDegree).erase 0` to `nonzeroFinset L`
  have hsum_eq :
      ∑ x ∈ (lowDegPoly K P.natDegree).erase 0, psi (resInf P (a * modInv P x + v * x)) =
        kloosterman (cP * AdjoinRoot.mk P v) (cP * AdjoinRoot.mk P a) := by
    unfold kloosterman
    refine Finset.sum_bij (fun x _ => AdjoinRoot.mk P x) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨hx0, hxlow⟩ := Finset.mem_erase.mp hx
      simp only [nonzeroFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hmk0
      have hdvd : P ∣ x := AdjoinRoot.mk_eq_zero.mp hmk0
      have hlt : x.degree < P.degree := by
        rw [degree_eq_natDegree hPmon.ne_zero]; exact mem_lowDegPoly.mp hxlow
      exact (not_le_of_gt hlt) (degree_le_of_dvd hdvd hx0)
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := (Finset.mem_erase.mp hx₁).2
      have h2 := (Finset.mem_erase.mp hx₂).2
      have hdvd : P ∣ (x₁ - x₂) := AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, heq, sub_self])
      have hlt : (x₁ - x₂).degree < P.degree := by
        rw [degree_eq_natDegree hPmon.ne_zero]
        exact (degree_sub_le _ _).trans_lt (max_lt (mem_lowDegPoly.mp h1) (mem_lowDegPoly.mp h2))
      by_contra hne
      exact (not_le_of_gt hlt) (degree_le_of_dvd hdvd (sub_ne_zero.mpr hne))
    · intro y hy
      simp only [nonzeroFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      obtain ⟨A, rfl⟩ := hlift y
      refine ⟨A % P, Finset.mem_erase.mpr ⟨?_, ?_⟩, ?_⟩
      · intro h0
        have hdvd : P ∣ A := by
          have hsub : P ∣ (A - 0) := dvd_sub_iff_mod_eq.mpr (by simpa using h0)
          simpa using hsub
        exact hy (AdjoinRoot.mk_eq_zero.mpr hdvd)
      · rw [mem_lowDegPoly, ← degree_eq_natDegree hPmon.ne_zero]
        exact Polynomial.degree_mod_lt A hPmon.ne_zero
      · symm
        rw [← sub_eq_zero, ← map_sub, AdjoinRoot.mk_eq_zero]
        refine ⟨A / P, ?_⟩
        have h := EuclideanDomain.div_add_mod A P
        linear_combination -h
    · intro x hx
      obtain ⟨hx0, hxlow⟩ := Finset.mem_erase.mp hx
      have hnotdvd : ¬ P ∣ x := by
        intro hdvd
        have hlt : x.degree < P.degree := by
          rw [degree_eq_natDegree hPmon.ne_zero]; exact mem_lowDegPoly.mp hxlow
        exact (not_le_of_gt hlt) (degree_le_of_dvd hdvd hx0)
      have hcop : IsCoprime P x := hPirr.coprime_iff_not_dvd.mpr hnotdvd
      have hinv_dvd : P ∣ (x * modInv P x - 1) := dvd_mul_modInv_sub_one hcop
      have hmk_x_ne : AdjoinRoot.mk P x ≠ 0 := by
        intro h0; exact hnotdvd (AdjoinRoot.mk_eq_zero.mp h0)
      have hmk_inv : AdjoinRoot.mk P (modInv P x) = (AdjoinRoot.mk P x)⁻¹ := by
        have hprod : AdjoinRoot.mk P x * AdjoinRoot.mk P (modInv P x) = 1 := by
          have h0 : AdjoinRoot.mk P (x * modInv P x - 1) = 0 :=
            AdjoinRoot.mk_eq_zero.mpr hinv_dvd
          rw [map_sub, map_mul, map_one, sub_eq_zero] at h0
          exact h0
        exact mul_left_cancel₀ hmk_x_ne (hprod.trans (mul_inv_cancel₀ hmk_x_ne).symm)
      rw [hpsi_mk, map_add, map_mul, map_mul, hmk_inv]
      congr 1
      ring
  have hcast :
      ∑ x ∈ (lowDegPoly K P.natDegree).erase 0,
        (psi (resInf P (a * modInv P x + v * x)) : ℝ) =
      (kloosterman (cP * AdjoinRoot.mk P v) (cP * AdjoinRoot.mk P a) : ℝ) := by
    rw [← hsum_eq, Int.cast_sum]
  rw [hcast]
  have ha_ne : AdjoinRoot.mk P a ≠ 0 := fun h0 => ha (AdjoinRoot.mk_eq_zero.mp h0)
  have hbound := (hWeil L).bound (cP * AdjoinRoot.mk P v) (cP * AdjoinRoot.mk P a)
    (Or.inr (mul_ne_zero hcP_ne ha_ne))
  have hsqrt : Real.sqrt (Fintype.card L : ℝ) =
      (Fintype.card K : ℝ) ^ ((P.natDegree : ℝ) / 2) := by
    rw [hcardL, Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ Fintype.card K)]
    ring_nf
  rwa [hsqrt] at hbound

omit [CharP K 2] in
/-- CRT bijection on `lowDegPoly` for coprime monic moduli `M, N`:
`x ↦ (x % M, x % N)` bijects `lowDegPoly K (M * N).natDegree` onto
`lowDegPoly K M.natDegree ×ˢ lowDegPoly K N.natDegree`. -/
theorem sum_lowDegPoly_crt {R : Type*} [AddCommMonoid R]
    {M N : K[X]} (hM : M.Monic) (hN : N.Monic) (hcop : IsCoprime M N)
    (f : K[X] → K[X] → R) :
    ∑ x ∈ lowDegPoly K (M * N).natDegree, f (x % M) (x % N) =
      ∑ x₁ ∈ lowDegPoly K M.natDegree, ∑ x₂ ∈ lowDegPoly K N.natDegree, f x₁ x₂ := by
  rw [← Finset.sum_product']
  let φ : K[X] → K[X] × K[X] := fun x => (x % M, x % N)
  have hmaps : ∀ x ∈ lowDegPoly K (M * N).natDegree,
      φ x ∈ lowDegPoly K M.natDegree ×ˢ lowDegPoly K N.natDegree := by
    intro x _
    exact Finset.mem_product.mpr
      ⟨mem_lowDegPoly.mpr (by rw [← degree_eq_natDegree hM.ne_zero]; exact Polynomial.degree_mod_lt x hM.ne_zero),
       mem_lowDegPoly.mpr (by rw [← degree_eq_natDegree hN.ne_zero]; exact Polynomial.degree_mod_lt x hN.ne_zero)⟩
  have hinj : Set.InjOn φ (lowDegPoly K (M * N).natDegree : Set K[X]) := by
    intro x hx y hy heq
    have h1 : M ∣ (x - y) := dvd_sub_iff_mod_eq.mpr (congrArg Prod.fst heq)
    have h2 : N ∣ (x - y) := dvd_sub_iff_mod_eq.mpr (congrArg Prod.snd heq)
    have hMN : (M * N) ∣ (x - y) := hcop.mul_dvd h1 h2
    have hlt : (x - y).degree < (M * N).degree := by
      rw [degree_eq_natDegree (hM.mul hN).ne_zero]
      exact (degree_sub_le _ _).trans_lt (max_lt (mem_lowDegPoly.mp hx) (mem_lowDegPoly.mp hy))
    by_contra hne
    exact (not_le_of_gt hlt) (degree_le_of_dvd hMN (sub_ne_zero.mpr hne))
  have hcard : (lowDegPoly K (M * N).natDegree).card =
      (lowDegPoly K M.natDegree ×ˢ lowDegPoly K N.natDegree).card := by
    rw [Finset.card_product, card_lowDegPoly, card_lowDegPoly, card_lowDegPoly,
      hM.natDegree_mul hN, pow_add]
  have himage : (lowDegPoly K (M * N).natDegree).image φ =
      lowDegPoly K M.natDegree ×ˢ lowDegPoly K N.natDegree := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact hmaps x hx
    · rw [Finset.card_image_of_injOn hinj, hcard]
  rw [← himage, Finset.sum_image hinj]

/-- CRT Kloosterman product bound (`crt_kloosterman_product_bound`):
for any finite set `S_G` of distinct monic irreducible polynomials over `K`, with `G = block S_G`,
and any families `a_P, v_P : K[X] → K[X]` satisfying `∀ P ∈ S_G, ¬ P ∣ a_P P`,
under `hWeil : WeilKloostermanAll`:
`|∑_{x ∈ (lowDegPoly K G.natDegree), IsCoprime x G} ∏_{P ∈ S_G} ψ(resInf P (a_P P * modInv P x + v_P P * x))|
  ≤ 2 ^ S_G.card * q ^ (G.natDegree / 2)`. -/
theorem crt_kloosterman_product_bound (hWeil : WeilKloostermanAll)
    (SG : Finset K[X]) (hSG : ∀ P ∈ SG, Irreducible P ∧ P.Monic)
    (aP vP : K[X] → K[X]) (ha : ∀ P ∈ SG, ¬ P ∣ aP P) :
    |∑ x ∈ (lowDegPoly K (CP20.Divisor.block SG).natDegree).filter
          (fun x => IsCoprime x (CP20.Divisor.block SG)),
        ∏ P ∈ SG, (psi (resInf P (aP P * modInv P x + vP P * x)) : ℝ)| ≤
      (2 : ℝ) ^ SG.card * (Fintype.card K : ℝ) ^ (((CP20.Divisor.block SG).natDegree : ℝ) / 2) := by
  -- First prove the exact product factorization by induction on `SG`.
  have hprod :
      ∑ x ∈ (lowDegPoly K (CP20.Divisor.block SG).natDegree).filter
          (fun x => IsCoprime x (CP20.Divisor.block SG)),
        ∏ P ∈ SG, (psi (resInf P (aP P * modInv P x + vP P * x)) : ℝ) =
      ∏ P ∈ SG, ∑ x ∈ (lowDegPoly K P.natDegree).erase 0,
        (psi (resInf P (aP P * modInv P x + vP P * x)) : ℝ) := by
    induction SG using Finset.induction_on with
    | empty =>
      simp only [CP20.Divisor.block, Finset.prod_empty, natDegree_one, isCoprime_one_right,
        Finset.filter_true]
      have h0 : lowDegPoly K 0 = {0} := by
        ext x
        rw [mem_lowDegPoly, Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hx0
          rw [degree_eq_natDegree hx0] at hx
          exact not_lt_of_ge (Nat.zero_le _) (WithBot.coe_lt_coe.mp hx)
        · rintro rfl; simp
      rw [h0, Finset.sum_singleton]
    | @insert P S hP ih =>
      have hP_prop := hSG P (Finset.mem_insert_self P S)
      have hS_prop : ∀ Q ∈ S, Irreducible Q ∧ Q.Monic :=
        fun Q hQ => hSG Q (Finset.mem_insert_of_mem hQ)
      have haS : ∀ Q ∈ S, ¬ Q ∣ aP Q :=
        fun Q hQ => ha Q (Finset.mem_insert_of_mem hQ)
      have hSmon : (CP20.Divisor.block S).Monic :=
        monic_prod_of_monic S _ fun Q hQ => (hS_prop Q hQ).2
      have hcopPS : IsCoprime P (CP20.Divisor.block S) := by
        refine IsCoprime.prod_right fun Q hQ =>
          hP_prop.1.coprime_iff_not_dvd.mpr fun hd => ?_
        have heq := eq_of_monic_of_associated hP_prop.2 (hS_prop Q hQ).2
          (hP_prop.1.associated_of_dvd (hS_prop Q hQ).1 hd)
        exact hP (heq.symm ▸ hQ)
      have hblock : CP20.Divisor.block (insert P S) = P * CP20.Divisor.block S :=
        Finset.prod_insert hP
      -- Helper: the integrand at Q depends only on `x % Q`
      have hmod_inv : ∀ Q : K[X], Q.Monic → Irreducible Q → ∀ x : K[X],
          IsCoprime x Q → Q ∣ (modInv Q x - modInv Q (x % Q)) := by
        intro Q hQmon hQirr x hcop
        have hxmod : Q ∣ (x - x % Q) := by
          refine ⟨x / Q, ?_⟩
          have h := EuclideanDomain.div_add_mod x Q
          linear_combination -h
        have hcop' : IsCoprime Q (x % Q) := by
          rw [isCoprime_iff_no_irreducible_common_factor (Or.inl hQmon.ne_zero)]
          intro R hR ⟨hRQ, hRxm⟩
          have hRx : R ∣ x := by
            have hsub := dvd_add hRxm (hRQ.trans hxmod)
            rwa [add_sub_cancel] at hsub
          exact (isCoprime_iff_no_irreducible_common_factor (Or.inl hQmon.ne_zero)).mp
            hcop.symm R hR ⟨hRQ, hRx⟩
        have h1 : Q ∣ (x * modInv Q x - 1) := dvd_mul_modInv_sub_one hcop.symm
        have h2 : Q ∣ ((x % Q) * modInv Q (x % Q) - 1) := dvd_mul_modInv_sub_one hcop'
        have h3 : Q ∣ (x * (modInv Q x - modInv Q (x % Q))) := by
          have hid : x * (modInv Q x - modInv Q (x % Q)) =
              (x * modInv Q x - 1) - ((x % Q) * modInv Q (x % Q) - 1) -
                (x - x % Q) * modInv Q (x % Q) := by ring
          rw [hid]
          exact dvd_sub (dvd_sub h1 h2) (dvd_mul_of_dvd_left hxmod _)
        exact hcop.symm.dvd_of_dvd_mul_left h3
      have hterm_congr : ∀ Q : K[X], Q.Monic → Irreducible Q → ∀ x y : K[X],
          Q ∣ (x - y) → IsCoprime x Q →
            resInf Q (aP Q * modInv Q x + vP Q * x) =
              resInf Q (aP Q * modInv Q y + vP Q * y) := by
        intro Q hQmon hQirr x y hxy hcopx
        have hcopy : IsCoprime y Q := by
          rw [isCoprime_comm]
          rw [isCoprime_iff_no_irreducible_common_factor (Or.inl hQmon.ne_zero)]
          intro R hR ⟨hRQ, hRy⟩
          have hRx : R ∣ x := by
            have hadd := dvd_add hRy (hRQ.trans hxy)
            rwa [add_sub_cancel] at hadd
          exact (isCoprime_iff_no_irreducible_common_factor (Or.inl hQmon.ne_zero)).mp
            hcopx.symm R hR ⟨hRQ, hRx⟩
        have h1 : Q ∣ (x * modInv Q x - 1) := dvd_mul_modInv_sub_one hcopx.symm
        have h2 : Q ∣ (y * modInv Q y - 1) := dvd_mul_modInv_sub_one hcopy.symm
        have h3 : Q ∣ (x * (modInv Q x - modInv Q y)) := by
          have hid : x * (modInv Q x - modInv Q y) =
              (x * modInv Q x - 1) - (y * modInv Q y - 1) - (x - y) * modInv Q y := by ring
          rw [hid]
          exact dvd_sub (dvd_sub h1 h2) (dvd_mul_of_dvd_left hxy _)
        have hinv : Q ∣ (modInv Q x - modInv Q y) := hcopx.symm.dvd_of_dvd_mul_left h3
        refine resInf_congr_of_dvd_sub ?_
        have hid : (aP Q * modInv Q x + vP Q * x) - (aP Q * modInv Q y + vP Q * y) =
            aP Q * (modInv Q x - modInv Q y) + vP Q * (x - y) := by ring
        rw [hid]
        exact dvd_add (dvd_mul_of_dvd_right hinv _) (dvd_mul_of_dvd_right hxy _)
      have hcop_mod : ∀ M x : K[X], M.Monic → (IsCoprime x M ↔ IsCoprime (x % M) M) := by
        intro M x hM
        have hxmod : M ∣ (x - x % M) := by
          refine ⟨x / M, ?_⟩
          have h := EuclideanDomain.div_add_mod x M
          linear_combination -h
        rw [isCoprime_comm, isCoprime_comm (x := x % M),
          isCoprime_iff_no_irreducible_common_factor (Or.inl hM.ne_zero),
          isCoprime_iff_no_irreducible_common_factor (Or.inl hM.ne_zero)]
        refine forall₂_congr fun R _ => ?_
        constructor
        · intro h ⟨hRM, hRxm⟩
          have hRx : R ∣ x := by
            have hadd := dvd_add hRxm (hRM.trans hxmod)
            rwa [add_sub_cancel] at hadd
          exact h ⟨hRM, hRx⟩
        · intro h ⟨hRM, hRx⟩
          have hRxm : R ∣ x % M := by
            have hsub := dvd_sub hRx (hRM.trans hxmod)
            rwa [sub_sub_cancel] at hsub
          exact h ⟨hRM, hRxm⟩
      -- Rewrite filtered sum via indicator, apply CRT, factor into product!
      rw [hblock, Finset.sum_filter]
      have hstep :
          ∑ x ∈ lowDegPoly K (P * CP20.Divisor.block S).natDegree,
            (if IsCoprime x (P * CP20.Divisor.block S) then
              ∏ Q ∈ insert P S, (psi (resInf Q (aP Q * modInv Q x + vP Q * x)) : ℝ) else 0) =
          ∑ x ∈ lowDegPoly K (P * CP20.Divisor.block S).natDegree,
            ((if IsCoprime (x % P) P then
                (psi (resInf P (aP P * modInv P (x % P) + vP P * (x % P))) : ℝ) else 0) *
             (if IsCoprime (x % CP20.Divisor.block S) (CP20.Divisor.block S) then
                ∏ Q ∈ S, (psi (resInf Q (aP Q * modInv Q (x % CP20.Divisor.block S) +
                  vP Q * (x % CP20.Divisor.block S))) : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [IsCoprime.mul_right_iff, hcop_mod P x hP_prop.2,
          hcop_mod (CP20.Divisor.block S) x hSmon]
        by_cases h1 : IsCoprime (x % P) P
        · by_cases h2 : IsCoprime (x % CP20.Divisor.block S) (CP20.Divisor.block S)
          · simp only [h1, h2, and_self, ite_true, Finset.prod_insert hP]
            congr 1
            · have hPsub : P ∣ (x - x % P) := by
                refine ⟨x / P, ?_⟩; have h := EuclideanDomain.div_add_mod x P; linear_combination -h
              have hcopP : IsCoprime x P := (hcop_mod P x hP_prop.2).mpr h1
              rw [hterm_congr P hP_prop.2 hP_prop.1 x (x % P) hPsub hcopP]
            · refine Finset.prod_congr rfl fun Q hQ => ?_
              have hQdvdS : Q ∣ CP20.Divisor.block S := Finset.dvd_prod_of_mem _ hQ
              have hSsub : CP20.Divisor.block S ∣ (x - x % CP20.Divisor.block S) := by
                refine ⟨x / CP20.Divisor.block S, ?_⟩
                have h := EuclideanDomain.div_add_mod x (CP20.Divisor.block S)
                linear_combination -h
              have hcopS : IsCoprime x (CP20.Divisor.block S) :=
                (hcop_mod (CP20.Divisor.block S) x hSmon).mpr h2
              have hcopQ : IsCoprime x Q := by
                obtain ⟨a, b, hab⟩ := hcopS
                obtain ⟨c, hc⟩ := hQdvdS
                exact ⟨a, b * c, by linear_combination hab - b * hc⟩
              rw [hterm_congr Q (hS_prop Q hQ).2 (hS_prop Q hQ).1 x
                (x % CP20.Divisor.block S) (hQdvdS.trans hSsub) hcopQ]
          · simp [h1, h2]
        · simp [h1]
      rw [hstep, sum_lowDegPoly_crt hP_prop.2 hSmon hcopPS
        (fun x₁ x₂ =>
          (if IsCoprime x₁ P then (psi (resInf P (aP P * modInv P x₁ + vP P * x₁)) : ℝ) else 0) *
          (if IsCoprime x₂ (CP20.Divisor.block S) then
            ∏ Q ∈ S, (psi (resInf Q (aP Q * modInv Q x₂ + vP Q * x₂)) : ℝ) else 0))]
      rw [← Finset.sum_mul_sum, ← Finset.sum_filter, ← Finset.sum_filter, ih hS_prop haS,
        Finset.prod_insert hP]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext x
      rw [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hxlow, hcop⟩
        refine ⟨?_, hxlow⟩
        rintro rfl
        rw [isCoprime_zero_left] at hcop
        exact hP_prop.1.not_isUnit hcop
      · rintro ⟨hx0, hxlow⟩
        refine ⟨hxlow, ?_⟩
        rw [isCoprime_comm]
        refine hP_prop.1.coprime_iff_not_dvd.mpr fun hdvd => ?_
        have hlt : x.degree < P.degree := by
          rw [degree_eq_natDegree hP_prop.2.ne_zero]; exact mem_lowDegPoly.mp hxlow
        exact (not_le_of_gt hlt) (degree_le_of_dvd hdvd hx0)
  rw [hprod, Finset.abs_prod]
  have hdeg_eq : (CP20.Divisor.block SG).natDegree = ∑ P ∈ SG, P.natDegree :=
    natDegree_prod_of_monic SG _ fun P hP => (hSG P hP).2
  have hsum_div : ((∑ P ∈ SG, P.natDegree : ℕ) : ℝ) / 2 =
      ∑ P ∈ SG, ((P.natDegree : ℝ) / 2) := by
    rw [Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => (div_eq_mul_inv _ _).symm
  have hpow_prod :
      (2 : ℝ) ^ SG.card * (Fintype.card K : ℝ) ^ (((CP20.Divisor.block SG).natDegree : ℝ) / 2) =
        ∏ P ∈ SG, (2 * (Fintype.card K : ℝ) ^ ((P.natDegree : ℝ) / 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, hdeg_eq, hsum_div,
      Real.rpow_sum_of_pos (by exact_mod_cast Fintype.card_pos (α := K))]
  rw [hpow_prod]
  have hprod_le : ∀ T : Finset K[X], (∀ P ∈ T, Irreducible P ∧ P.Monic) → (∀ P ∈ T, ¬ P ∣ aP P) →
      ∏ P ∈ T, |∑ x ∈ (lowDegPoly K P.natDegree).erase 0,
        (psi (resInf P (aP P * modInv P x + vP P * x)) : ℝ)| ≤
      ∏ P ∈ T, (2 * (Fintype.card K : ℝ) ^ ((P.natDegree : ℝ) / 2)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _ _; simp
    | @insert P T' hP ih =>
      intro hT haT
      rw [Finset.prod_insert hP, Finset.prod_insert hP]
      have hPprop := hT P (Finset.mem_insert_self P T')
      have hT'prop : ∀ Q ∈ T', Irreducible Q ∧ Q.Monic := fun Q hQ => hT Q (Finset.mem_insert_of_mem hQ)
      have haT' : ∀ Q ∈ T', ¬ Q ∣ aP Q := fun Q hQ => haT Q (Finset.mem_insert_of_mem hQ)
      refine mul_le_mul (local_kloosterman_sum_bound hWeil hPprop.2 hPprop.1 (haT P (Finset.mem_insert_self P T')))
        (ih hT'prop haT') (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
  exact hprod_le SG hSG ha

end CRTKloosterman

/-! ### 3. Additive Fourier analysis mod `J` and affine subspace completion -/

section AffineCompletion

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- Additive character orthogonality on `lowDegPoly K J.natDegree` for any monic `J`:
`∑ x ∈ lowDegPoly K J.natDegree, ψ(resInf J (ξ * x))` equals `q ^ J.natDegree` if `J ∣ ξ`,
and `0` otherwise. -/
theorem sum_psi_resInf_lowDegPoly {J : K[X]} (hJ : J.Monic) (ξ : K[X]) :
    ∑ x ∈ lowDegPoly K J.natDegree, psi (resInf J (ξ * x)) =
      if J ∣ ξ then (Fintype.card K : ℤ) ^ J.natDegree else 0 := by
  split_ifs with hdvd
  · have hconst : ∑ x ∈ lowDegPoly K J.natDegree, psi (resInf J (ξ * x)) =
        ∑ _x ∈ lowDegPoly K J.natDegree, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [resInf_eq_zero_of_dvd hJ.ne_zero (dvd_mul_of_dvd_left hdvd x), psi_zero]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one, card_lowDegPoly, Nat.cast_pow]
  · set r := ξ % J
    have hr0 : r ≠ 0 := by
      intro h0
      have hsub : J ∣ (ξ - 0) := dvd_sub_iff_mod_eq.mpr (by simpa [r] using h0)
      exact hdvd (by simpa using hsub)
    have hrdeg : r.degree < J.degree := Polynomial.degree_mod_lt ξ hJ.ne_zero
    have hrnat : r.natDegree < J.natDegree := by
      rw [degree_eq_natDegree hr0, degree_eq_natDegree hJ.ne_zero] at hrdeg
      exact WithBot.coe_lt_coe.mp hrdeg
    set k := J.natDegree - 1 - r.natDegree
    have hk : k < J.natDegree := by omega
    obtain ⟨u, hu⟩ := exists_absTrace_eq_one (K := K)
    set x₀ : K[X] := C (u * r.leadingCoeff⁻¹) * X ^ k
    have hx₀ : x₀ ∈ lowDegPoly K J.natDegree := by
      rw [mem_lowDegPoly]
      exact (degree_C_mul_X_pow_le k _).trans_lt (by exact_mod_cast hk)
    have hres_x₀ : resInf J (ξ * x₀) = u := by
      have hcongr : J ∣ (ξ * x₀ - r * x₀) := by
        rw [← sub_mul]
        refine dvd_mul_of_dvd_left ⟨ξ / J, ?_⟩ x₀
        have h := EuclideanDomain.div_add_mod ξ J
        linear_combination -h
      rw [resInf_congr_of_dvd_sub hcongr, mul_comm r x₀]
      have hJdeg : J.natDegree = 0 + J.natDegree := (zero_add _).symm
      have hrle : r.degree ≤ ((0 + J.natDegree - 1 - k : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hr0]
        exact_mod_cast (show r.natDegree ≤ 0 + J.natDegree - 1 - k by omega)
      rw [resInf_C_mul_X_pow_mul_of_degree_le (by omega) hk hJ hJdeg hrle (u * r.leadingCoeff⁻¹)]
      have hidx : 0 + J.natDegree - 1 - k = r.natDegree := by omega
      rw [hidx, coeff_natDegree]
      exact inv_mul_cancel_right₀ (leadingCoeff_ne_zero.mpr hr0) u
    have hpsi_x₀ : psi (resInf J (ξ * x₀)) = -1 := by
      rw [hres_x₀]; exact (psi_eq_neg_one_iff u).mpr hu
    have hshift : ∑ x ∈ lowDegPoly K J.natDegree, psi (resInf J (ξ * (x + x₀))) =
        ∑ x ∈ lowDegPoly K J.natDegree, psi (resInf J (ξ * x)) := by
      refine Finset.sum_bij (fun x _ => x + x₀)
        (fun x hx => lowDegPoly_add hx hx₀)
        (fun _ _ _ _ heq => add_right_cancel heq)
        (fun y hy => ⟨y - x₀, lowDegPoly_sub hy hx₀, sub_add_cancel y x₀⟩)
        (fun _ _ => rfl)
    have hmul : ∑ x ∈ lowDegPoly K J.natDegree, psi (resInf J (ξ * (x + x₀))) =
        (∑ x ∈ lowDegPoly K J.natDegree, psi (resInf J (ξ * x))) * psi (resInf J (ξ * x₀)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_add, resInf_add hJ.ne_zero, psi_add]
    rw [hmul, hpsi_x₀] at hshift
    omega

/-- Normalized additive Fourier coefficient of `φ : K[X] → ℝ` modulo monic `J`:
`φ̂_J(ξ) = q ^ (-deg J) * ∑_{x ∈ lowDegPoly K J.natDegree} φ(x) * ψ(resInf J (ξ * x))`. -/
def fourierCoeffMod (J : K[X]) (φ : K[X] → ℝ) (ξ : K[X]) : ℝ :=
  (1 / (Fintype.card K : ℝ) ^ J.natDegree) *
    ∑ x ∈ lowDegPoly K J.natDegree, φ x * (psi (resInf J (ξ * x)) : ℝ)

/-- Trivial `L^∞` bound on normalized Fourier coefficients: if `|φ x| ≤ 1` for all `x`,
then `|fourierCoeffMod J φ ξ| ≤ 1`. -/
theorem abs_fourierCoeffMod_le_one {J : K[X]} {φ : K[X] → ℝ}
    (hφ : ∀ x ∈ lowDegPoly K J.natDegree, |φ x| ≤ 1) (ξ : K[X]) :
    |fourierCoeffMod J φ ξ| ≤ 1 := by
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) ^ J.natDegree := by
    have : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    positivity
  unfold fourierCoeffMod
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hqpos)]
  calc
    (1 / (Fintype.card K : ℝ) ^ J.natDegree) *
        |∑ x ∈ lowDegPoly K J.natDegree, φ x * (psi (resInf J (ξ * x)) : ℝ)|
        ≤ (1 / (Fintype.card K : ℝ) ^ J.natDegree) *
            ∑ x ∈ lowDegPoly K J.natDegree, |φ x * (psi (resInf J (ξ * x)) : ℝ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (Fintype.card K : ℝ) ^ J.natDegree) *
            ∑ _x ∈ lowDegPoly K J.natDegree, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x hx => ?_) (by positivity)
          rw [abs_mul]
          have hpsi1 : |(psi (resInf J (ξ * x)) : ℝ)| = 1 := by
            rcases psi_eq_one_or_neg_one (resInf J (ξ * x)) with h | h <;> simp [h]
          rw [hpsi1, mul_one]
          exact hφ x hx
    _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_lowDegPoly, Nat.cast_pow,
            one_div_mul_cancel hqpos.ne']

/-- Fourier inversion formula modulo monic `J`:
if `φ (C % J) = φ C`, then
`φ C = ∑_{ξ ∈ lowDegPoly K J.natDegree} fourierCoeffMod J φ ξ * ψ(resInf J (ξ * C))`. -/
theorem fourier_inversion_mod {J : K[X]} (hJ : J.Monic) {φ : K[X] → ℝ}
    (hper : ∀ x : K[X], φ (x % J) = φ x) (C : K[X]) :
    φ C = ∑ ξ ∈ lowDegPoly K J.natDegree,
      fourierCoeffMod J φ ξ * (psi (resInf J (ξ * C)) : ℝ) := by
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) ^ J.natDegree := by
    have : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    positivity
  unfold fourierCoeffMod
  simp_rw [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ x ∈ lowDegPoly K J.natDegree,
      ∑ ξ ∈ lowDegPoly K J.natDegree,
        φ x * ((psi (resInf J (ξ * x)) : ℝ) * (psi (resInf J (ξ * C)) : ℝ)) =
      if x = C % J then φ x * (Fintype.card K : ℝ) ^ J.natDegree else 0 := by
    intro x hx
    have hmul : ∑ ξ ∈ lowDegPoly K J.natDegree,
        φ x * ((psi (resInf J (ξ * x)) : ℝ) * (psi (resInf J (ξ * C)) : ℝ)) =
      φ x * ∑ ξ ∈ lowDegPoly K J.natDegree, (psi (resInf J ((x + C) * ξ)) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξ _ => ?_
      congr 1
      rw [← Int.cast_mul, ← psi_add, ← resInf_add hJ.ne_zero]
      congr 2; ring
    rw [hmul, ← Int.cast_sum, sum_psi_resInf_lowDegPoly hJ (x + C)]
    have hiff : J ∣ (x + C) ↔ x = C % J := by
      rw [← CharTwo.sub_eq_add, dvd_sub_iff_mod_eq,
        (Polynomial.mod_eq_self_iff hJ.ne_zero).mpr
          (by rw [degree_eq_natDegree hJ.ne_zero]; exact mem_lowDegPoly.mp hx)]
    simp only [hiff]
    split_ifs
    · push_cast; rfl
    · simp
  have hsum :
      ∑ x ∈ lowDegPoly K J.natDegree,
        ∑ ξ ∈ lowDegPoly K J.natDegree,
          φ x * ((psi (resInf J (ξ * x)) : ℝ) * (psi (resInf J (ξ * C)) : ℝ)) =
      φ (C % J) * (Fintype.card K : ℝ) ^ J.natDegree := by
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
    have hmem : C % J ∈ lowDegPoly K J.natDegree := by
      rw [mem_lowDegPoly, ← degree_eq_natDegree hJ.ne_zero]
      exact Polynomial.degree_mod_lt C hJ.ne_zero
    simp [hmem]
  have hrew :
      ∑ x ∈ lowDegPoly K J.natDegree,
        ∑ ξ ∈ lowDegPoly K J.natDegree,
          φ x * (psi (resInf J (ξ * x)) : ℝ) * (psi (resInf J (ξ * C)) : ℝ) =
      φ (C % J) * (Fintype.card K : ℝ) ^ J.natDegree := by
    simpa [mul_assoc] using hsum
  rw [hrew, hper C]
  field_simp [hqpos.ne']

/-- Annihilator characterization of `lowDegPoly K m` inside `lowDegPoly K J.natDegree`:
if `ξ ∈ lowDegPoly K J.natDegree` satisfies `∀ g ∈ lowDegPoly K m, psi (resInf J (ξ * g)) = 1`,
then `ξ ∈ lowDegPoly K (J.natDegree - m)`. -/
theorem mem_lowDegPoly_sub_of_annihilates {J : K[X]} (hJ : J.Monic) {m : ℕ} {ξ : K[X]}
    (hξ : ξ ∈ lowDegPoly K J.natDegree)
    (hann : ∀ g ∈ lowDegPoly K m, psi (resInf J (ξ * g)) = 1) :
    ξ ∈ lowDegPoly K (J.natDegree - m) := by
  have hres0 : ∀ k < m, resInf J (ξ * X ^ k) = 0 := by
    intro k hk
    by_contra hne
    obtain ⟨u, hu⟩ := exists_absTrace_eq_one (K := K)
    let a : K := u * (resInf J (ξ * X ^ k))⁻¹
    let g : K[X] := C a * X ^ k
    have hg : g ∈ lowDegPoly K m := by
      rw [mem_lowDegPoly]
      exact (degree_C_mul_X_pow_le k a).trans_lt (by exact_mod_cast hk)
    have h1 := hann g hg
    have hres_g : resInf J (ξ * g) = u := by
      have hmul : ξ * g = C a * (ξ * X ^ k) := by dsimp [g]; ring
      rw [hmul, resInf_C_mul_left hJ.ne_zero]
      exact inv_mul_cancel_right₀ hne u
    rw [hres_g, psi_eq_one_iff, hu] at h1
    exact one_ne_zero h1
  -- Strong induction showing `ξ.coeff (J.natDegree - 1 - k) = 0` for all `k < min m J.natDegree`
  have hcoeff0 : ∀ k : ℕ, k < m → k < J.natDegree → ξ.coeff (J.natDegree - 1 - k) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkm hkJ
      have hξ_lt : ξ.degree < ((J.natDegree - k : ℕ) : WithBot ℕ) := by
        rw [degree_lt_iff_coeff_zero]
        intro j hj
        by_cases hjJ : j < J.natDegree
        · have hk' : J.natDegree - 1 - j < k := by omega
          have := ih (J.natDegree - 1 - j) hk' (by omega) (by omega)
          have hidx : J.natDegree - 1 - (J.natDegree - 1 - j) = j := by omega
          rwa [hidx] at this
        · have hdeg_lt := (degree_lt_iff_coeff_zero ξ J.natDegree).mp (mem_lowDegPoly.mp hξ)
          exact hdeg_lt j (by omega)
      have hmul_deg : (ξ * X ^ k).degree < (J.natDegree : WithBot ℕ) := by
        by_cases hξ0 : ξ = 0
        · simp [hξ0]
        · have hξnat : ξ.natDegree < J.natDegree - k :=
            (natDegree_lt_iff_degree_lt hξ0).mpr hξ_lt
          rw [degree_eq_natDegree (mul_ne_zero hξ0 (pow_ne_zero k X_ne_zero)),
            natDegree_mul_X_pow k hξ0]
          exact_mod_cast (show ξ.natDegree + k < J.natDegree by omega)
      have h0 := hres0 k hkm
      rw [resInf_of_degree_lt hJ hmul_deg] at h0
      have hidx : J.natDegree - 1 = (J.natDegree - 1 - k) + k := by omega
      rw [hidx, coeff_mul_X_pow] at h0
      exact h0
  rw [mem_lowDegPoly, degree_lt_iff_coeff_zero]
  intro j hj
  by_cases hjJ : j < J.natDegree
  · have hk : J.natDegree - 1 - j < m := by omega
    have hkJ : J.natDegree - 1 - j < J.natDegree := by omega
    have h0 := hcoeff0 (J.natDegree - 1 - j) hk hkJ
    have hidx : J.natDegree - 1 - (J.natDegree - 1 - j) = j := by omega
    rwa [hidx] at h0
  · exact (degree_lt_iff_coeff_zero ξ J.natDegree).mp (mem_lowDegPoly.mp hξ) j (by omega)

/-- **Affine subspace `C mod J` Fourier completion bound (`affine_mod_completion_bound`)**:
For any monic modulus `J`, any affine subspace `c₀ + lowDegPoly K m` (size `q ^ m`),
and any `mod J`-periodic function `φ : K[X] → ℝ` whose normalized Fourier coefficients
satisfy `|fourierCoeffMod J φ ξ| ≤ M` for all `ξ ∈ lowDegPoly K J.natDegree`,
`|(1 / q ^ m) * ∑ g ∈ lowDegPoly K m, φ (c₀ + g)| ≤ q ^ (J.natDegree - m) * M`
(where natural subtraction `J.natDegree - m` equals `max 0 (deg J - m)`). -/
theorem affine_mod_completion_bound {J : K[X]} (hJ : J.Monic) (c₀ : K[X]) (m : ℕ)
    {φ : K[X] → ℝ} (hper : ∀ x : K[X], φ (x % J) = φ x)
    {M : ℝ} (hM : 0 ≤ M)
    (hhat : ∀ ξ ∈ lowDegPoly K J.natDegree, |fourierCoeffMod J φ ξ| ≤ M) :
    |(1 / (Fintype.card K : ℝ) ^ m) * ∑ g ∈ lowDegPoly K m, φ (c₀ + g)| ≤
      (Fintype.card K : ℝ) ^ (J.natDegree - m) * M := by
  have hqm_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ m := by
    have : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    positivity
  -- Expand each `φ (c₀ + g)` via Fourier inversion mod `J` and interchange sums
  have hexp :
      ∑ g ∈ lowDegPoly K m, φ (c₀ + g) =
        ∑ ξ ∈ lowDegPoly K J.natDegree,
          fourierCoeffMod J φ ξ * (psi (resInf J (ξ * c₀)) : ℝ) *
            ∑ g ∈ lowDegPoly K m, (psi (resInf J (ξ * g)) : ℝ) := by
    calc
      ∑ g ∈ lowDegPoly K m, φ (c₀ + g)
          = ∑ g ∈ lowDegPoly K m, ∑ ξ ∈ lowDegPoly K J.natDegree,
              fourierCoeffMod J φ ξ * (psi (resInf J (ξ * (c₀ + g))) : ℝ) :=
            Finset.sum_congr rfl fun g _ => fourier_inversion_mod hJ hper (c₀ + g)
      _ = ∑ ξ ∈ lowDegPoly K J.natDegree, ∑ g ∈ lowDegPoly K m,
              fourierCoeffMod J φ ξ * (psi (resInf J (ξ * (c₀ + g))) : ℝ) :=
            Finset.sum_comm
      _ = ∑ ξ ∈ lowDegPoly K J.natDegree,
            fourierCoeffMod J φ ξ * (psi (resInf J (ξ * c₀)) : ℝ) *
              ∑ g ∈ lowDegPoly K m, (psi (resInf J (ξ * g)) : ℝ) := by
            refine Finset.sum_congr rfl fun ξ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [mul_add, resInf_add hJ.ne_zero, psi_add, Int.cast_mul, mul_assoc]
  -- Evaluate the inner character sum on `lowDegPoly K m`
  have hinner : ∀ ξ : K[X],
      ∑ g ∈ lowDegPoly K m, (psi (resInf J (ξ * g)) : ℝ) =
        if ∀ g ∈ lowDegPoly K m, psi (resInf J (ξ * g)) = 1 then
          (Fintype.card K : ℝ) ^ m
        else 0 := by
    intro ξ
    split_ifs with hall
    · have h1 : ∑ g ∈ lowDegPoly K m, (psi (resInf J (ξ * g)) : ℝ) =
          ∑ _g ∈ lowDegPoly K m, (1 : ℝ) :=
        Finset.sum_congr rfl fun g hg => by rw [hall g hg]; simp
      rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one, card_lowDegPoly, Nat.cast_pow]
    · push Not at hall
      obtain ⟨g₀, hg₀, hne⟩ := hall
      have hneg : psi (resInf J (ξ * g₀)) = -1 := by
        rcases psi_eq_one_or_neg_one (resInf J (ξ * g₀)) with h | h
        · exact (hne h).elim
        · exact h
      have hshift : ∑ g ∈ lowDegPoly K m, psi (resInf J (ξ * (g + g₀))) =
          ∑ g ∈ lowDegPoly K m, psi (resInf J (ξ * g)) := by
        refine Finset.sum_bij (fun g _ => g + g₀)
          (fun g hg => lowDegPoly_add hg hg₀)
          (fun _ _ _ _ heq => add_right_cancel heq)
          (fun y hy => ⟨y - g₀, lowDegPoly_sub hy hg₀, sub_add_cancel y g₀⟩)
          (fun _ _ => rfl)
      have hmul : ∑ g ∈ lowDegPoly K m, psi (resInf J (ξ * (g + g₀))) =
          (∑ g ∈ lowDegPoly K m, psi (resInf J (ξ * g))) * psi (resInf J (ξ * g₀)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [mul_add, resInf_add hJ.ne_zero, psi_add]
      rw [hmul, hneg] at hshift
      have hzero : ∑ g ∈ lowDegPoly K m, psi (resInf J (ξ * g)) = 0 := by omega
      rw [← Int.cast_sum, hzero, Int.cast_zero]
  rw [hexp, Finset.mul_sum]
  have hterm_eq :
      ∑ ξ ∈ lowDegPoly K J.natDegree,
        (1 / (Fintype.card K : ℝ) ^ m) *
          (fourierCoeffMod J φ ξ * (psi (resInf J (ξ * c₀)) : ℝ) *
            ∑ g ∈ lowDegPoly K m, (psi (resInf J (ξ * g)) : ℝ)) =
      ∑ ξ ∈ (lowDegPoly K J.natDegree).filter
          (fun ξ => ∀ g ∈ lowDegPoly K m, psi (resInf J (ξ * g)) = 1),
        fourierCoeffMod J φ ξ * (psi (resInf J (ξ * c₀)) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [hinner ξ]
    split_ifs
    · field_simp [hqm_pos.ne']
    · simp
  rw [hterm_eq]
  have hsub : (lowDegPoly K J.natDegree).filter
      (fun ξ => ∀ g ∈ lowDegPoly K m, psi (resInf J (ξ * g)) = 1) ⊆
      lowDegPoly K (J.natDegree - m) := by
    intro ξ hξ
    obtain ⟨hξJ, hann⟩ := Finset.mem_filter.mp hξ
    exact mem_lowDegPoly_sub_of_annihilates hJ hξJ hann
  calc
    |∑ ξ ∈ (lowDegPoly K J.natDegree).filter
          (fun ξ => ∀ g ∈ lowDegPoly K m, psi (resInf J (ξ * g)) = 1),
        fourierCoeffMod J φ ξ * (psi (resInf J (ξ * c₀)) : ℝ)|
        ≤ ∑ ξ ∈ (lowDegPoly K J.natDegree).filter
            (fun ξ => ∀ g ∈ lowDegPoly K m, psi (resInf J (ξ * g)) = 1),
          |fourierCoeffMod J φ ξ * (psi (resInf J (ξ * c₀)) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ξ ∈ (lowDegPoly K J.natDegree).filter
            (fun ξ => ∀ g ∈ lowDegPoly K m, psi (resInf J (ξ * g)) = 1), M := by
          refine Finset.sum_le_sum fun ξ hξ => ?_
          rw [abs_mul]
          have hpsi1 : |(psi (resInf J (ξ * c₀)) : ℝ)| = 1 := by
            rcases psi_eq_one_or_neg_one (resInf J (ξ * c₀)) with h | h <;> simp [h]
          rw [hpsi1, mul_one]
          exact hhat ξ (Finset.mem_filter.mp hξ).1
    _ = (((lowDegPoly K J.natDegree).filter
          (fun ξ => ∀ g ∈ lowDegPoly K m, psi (resInf J (ξ * g)) = 1)).card : ℝ) * M := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((lowDegPoly K (J.natDegree - m)).card : ℝ) * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM
          exact_mod_cast Finset.card_le_card hsub
    _ = (Fintype.card K : ℝ) ^ (J.natDegree - m) * M := by
          rw [card_lowDegPoly, Nat.cast_pow]

/-- CRT factorization of normalized Fourier coefficients:
for coprime monic `M, N`, if `φ(x) = φ₁(x % M) * φ₂(x % N)` and `s * M + t * N = 1`, then
`fourierCoeffMod (M * N) φ ξ = fourierCoeffMod M φ₁ (ξ * t) * fourierCoeffMod N φ₂ (ξ * s)`. -/
theorem fourierCoeffMod_mul_crt {M N s t : K[X]}
    (hM : M.Monic) (hN : N.Monic) (hcop : IsCoprime M N)
    (hbez : s * M + t * N = 1)
    {φ φ₁ φ₂ : K[X] → ℝ} (hfac : ∀ x : K[X], φ x = φ₁ (x % M) * φ₂ (x % N))
    (ξ : K[X]) :
    fourierCoeffMod (M * N) φ ξ =
      fourierCoeffMod M φ₁ (ξ * t) * fourierCoeffMod N φ₂ (ξ * s) := by
  have hres_split : ∀ x : K[X],
      resInf (M * N) (ξ * x) = resInf M ((ξ * t) * (x % M)) + resInf N ((ξ * s) * (x % N)) := by
    intro x
    have hnum : ξ * x = (ξ * t * x) * N + (ξ * s * x) * M := by
      calc
        ξ * x = ξ * x * 1 := (mul_one _).symm
        _ = ξ * x * (s * M + t * N) := by rw [hbez]
        _ = (ξ * t * x) * N + (ξ * s * x) * M := by ring
    rw [hnum, resInf_mul_add_eq hM.ne_zero hN.ne_zero]
    congr 1
    · refine resInf_congr_of_dvd_sub ?_
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right ⟨x / M, ?_⟩ _
      have h := EuclideanDomain.div_add_mod x M
      linear_combination -h
    · refine resInf_congr_of_dvd_sub ?_
      rw [← mul_sub]
      refine dvd_mul_of_dvd_right ⟨x / N, ?_⟩ _
      have h := EuclideanDomain.div_add_mod x N
      linear_combination -h
  unfold fourierCoeffMod
  have hsum :
      ∑ x ∈ lowDegPoly K (M * N).natDegree, φ x * (psi (resInf (M * N) (ξ * x)) : ℝ) =
        (∑ x₁ ∈ lowDegPoly K M.natDegree, φ₁ x₁ * (psi (resInf M (ξ * t * x₁)) : ℝ)) *
        (∑ x₂ ∈ lowDegPoly K N.natDegree, φ₂ x₂ * (psi (resInf N (ξ * s * x₂)) : ℝ)) := by
    have hstep :
        ∑ x ∈ lowDegPoly K (M * N).natDegree, φ x * (psi (resInf (M * N) (ξ * x)) : ℝ) =
        ∑ x ∈ lowDegPoly K (M * N).natDegree,
          (φ₁ (x % M) * (psi (resInf M (ξ * t * (x % M))) : ℝ)) *
          (φ₂ (x % N) * (psi (resInf N (ξ * s * (x % N))) : ℝ)) := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hfac x, hres_split x, psi_add, Int.cast_mul]
      ring
    rw [hstep, sum_lowDegPoly_crt hM hN hcop
      (fun x₁ x₂ =>
        (φ₁ x₁ * (psi (resInf M (ξ * t * x₁)) : ℝ)) *
        (φ₂ x₂ * (psi (resInf N (ξ * s * x₂)) : ℝ))),
      ← Finset.sum_mul_sum]
  rw [hsum, hM.natDegree_mul hN, pow_add]
  ring

omit [Fintype K] [CharP K 2] in
/-- Explicit CRT partial-fraction decomposition for `resInf` on a squarefree monic product
`block S` of distinct monic irreducibles:
for any `A : K[X]`,
`resInf (block S) A = ∑ P ∈ S, resInf P (modInv P (block (S.erase P)) * A)`. -/
theorem resInf_block_partial_fraction (S : Finset K[X])
    (hS : ∀ P ∈ S, Irreducible P ∧ P.Monic) (A : K[X]) :
    resInf (CP20.Divisor.block S) A =
      ∑ P ∈ S, resInf P (modInv P (CP20.Divisor.block (S.erase P)) * A) := by
  set G := CP20.Divisor.block S
  have hGmon : G.Monic := monic_prod_of_monic S _ fun P hP => (hS P hP).2
  have hco_mon : ∀ P ∈ S, (CP20.Divisor.block (S.erase P)).Monic := fun P _ =>
    monic_prod_of_monic _ _ fun Q hQ => (hS Q (Finset.mem_of_mem_erase hQ)).2
  have hco_mul : ∀ P ∈ S, P * CP20.Divisor.block (S.erase P) = G := fun P hP =>
    Finset.mul_prod_erase S id hP
  have hcop_P : ∀ P ∈ S, IsCoprime P (CP20.Divisor.block (S.erase P)) := by
    intro P hP
    refine IsCoprime.prod_right fun Q hQ => (hS P hP).1.coprime_iff_not_dvd.mpr fun hd => ?_
    obtain ⟨hQP, hQS⟩ := Finset.mem_erase.mp hQ
    have heq := eq_of_monic_of_associated (hS P hP).2 (hS Q hQS).2
      ((hS P hP).1.associated_of_dvd (hS Q hQS).1 hd)
    exact hQP heq.symm
  -- Show `G ∣ (∑ P ∈ S, modInv P (block (S.erase P)) * block (S.erase P) - 1)`
  let sumId : K[X] := ∑ P ∈ S, modInv P (CP20.Divisor.block (S.erase P)) *
    CP20.Divisor.block (S.erase P)
  have hG_dvd : G ∣ (sumId - 1) := by
    -- Suffices to show each `Q ∈ S` divides `sumId - 1` since `G = block S` is a product of distinct primes
    have hQ_dvd : ∀ Q ∈ S, Q ∣ (sumId - 1) := by
      intro Q hQ
      have hsplit : sumId =
          modInv Q (CP20.Divisor.block (S.erase Q)) * CP20.Divisor.block (S.erase Q) +
          ∑ P ∈ S.erase Q, modInv P (CP20.Divisor.block (S.erase P)) *
            CP20.Divisor.block (S.erase P) :=
        (Finset.add_sum_erase S _ hQ).symm
      rw [hsplit, add_sub_right_comm]
      refine dvd_add ?_ (Finset.dvd_sum fun P hP => ?_)
      · rw [mul_comm]
        exact dvd_mul_modInv_sub_one (hcop_P Q hQ)
      · have hQ_in : Q ∈ S.erase P :=
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hP).1.symm, hQ⟩
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hQ_in) _
    have hprod_dvd : ∀ T : Finset K[X], T ⊆ S → (CP20.Divisor.block T) ∣ (sumId - 1) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp [CP20.Divisor.block]
      | @insert Q T' hQ ih =>
        intro hsub
        have hQS : Q ∈ S := hsub (Finset.mem_insert_self Q T')
        have hT'sub : T' ⊆ S := fun R hR => hsub (Finset.mem_insert_of_mem hR)
        have hcopQT' : IsCoprime Q (CP20.Divisor.block T') := by
          refine IsCoprime.prod_right fun R hR => (hS Q hQS).1.coprime_iff_not_dvd.mpr fun hd => ?_
          have heq := eq_of_monic_of_associated (hS Q hQS).2 (hS R (hT'sub hR)).2
            ((hS Q hQS).1.associated_of_dvd (hS R (hT'sub hR)).1 hd)
          exact hQ (heq.symm ▸ hR)
        rw [CP20.Divisor.block, Finset.prod_insert hQ]
        exact hcopQT'.mul_dvd (hQ_dvd Q hQS) (ih hT'sub)
    exact hprod_dvd S (Finset.Subset.refl S)
  -- Therefore `resInf G A = resInf G (sumId * A) = ∑ P ∈ S, resInf G (modInv ... * block(S.erase P) * A)`
  have hcongr : resInf G A = resInf G (sumId * A) := by
    symm
    refine resInf_congr_of_dvd_sub ?_
    rw [show sumId * A - A = (sumId - 1) * A by ring]
    exact dvd_mul_of_dvd_left hG_dvd A
  rw [hcongr, show sumId * A =
      ∑ P ∈ S, (modInv P (CP20.Divisor.block (S.erase P)) * A) *
        CP20.Divisor.block (S.erase P) by
    dsimp [sumId]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun P _ => by ring]
  have hres_sum : ∀ T : Finset K[X], ∀ f : K[X] → K[X],
      resInf G (∑ P ∈ T, f P) = ∑ P ∈ T, resInf G (f P) := by
    intro T f
    induction T using Finset.induction_on with
    | empty => simp
    | @insert P T' hP ih =>
      rw [Finset.sum_insert hP, Finset.sum_insert hP, resInf_add hGmon.ne_zero, ih]
  rw [hres_sum]
  refine Finset.sum_congr rfl fun P hP => ?_
  rw [← hco_mul P hP, resInf_mul_right (hS P hP).2.ne_zero (hco_mon P hP).ne_zero]

/-- Normalized Fourier coefficient bound for a CRT-factored function `φ` on `J = G * J_bad`,
where `G = block S_G` is squarefree monic, `IsCoprime G J_bad`, the `J_bad` factor has
magnitude `≤ 1`, and on `G` the factor is `1_{IsCoprime x G} * ∏_{P ∈ S_G} ψ(resInf P (a_P P * modInv P x))`
with `¬ P ∣ a_P P`. -/
theorem fourierCoeffMod_crt_kloosterman_bound (hWeil : WeilKloostermanAll)
    (SG : Finset K[X]) (hSG : ∀ P ∈ SG, Irreducible P ∧ P.Monic)
    {Jbad : K[X]} (hJbad : Jbad.Monic)
    (hcopGJ : IsCoprime (CP20.Divisor.block SG) Jbad)
    (aP : K[X] → K[X]) (ha : ∀ P ∈ SG, ¬ P ∣ aP P)
    {φ φbad : K[X] → ℝ}
    (hφbad : ∀ x : K[X], |φbad x| ≤ 1)
    (hfac : ∀ x : K[X], φ x =
      (if IsCoprime (x % CP20.Divisor.block SG) (CP20.Divisor.block SG) then
        ∏ P ∈ SG, (psi (resInf P (aP P * modInv P (x % CP20.Divisor.block SG))) : ℝ) else 0) *
      φbad (x % Jbad))
    (ξ : K[X]) :
    |fourierCoeffMod (CP20.Divisor.block SG * Jbad) φ ξ| ≤
      (2 : ℝ) ^ SG.card *
        (Fintype.card K : ℝ) ^ (-((CP20.Divisor.block SG).natDegree : ℝ) / 2) := by
  set G := CP20.Divisor.block SG
  have hGmon : G.Monic := monic_prod_of_monic SG _ fun P hP => (hSG P hP).2
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have ⟨s, t, hbez⟩ := hcopGJ
  let φG : K[X] → ℝ := fun x =>
    if IsCoprime x G then ∏ P ∈ SG, (psi (resInf P (aP P * modInv P x)) : ℝ) else 0
  have hfac' : ∀ x : K[X], φ x = φG (x % G) * φbad (x % Jbad) := hfac
  rw [fourierCoeffMod_mul_crt hGmon hJbad hcopGJ hbez hfac' ξ, abs_mul]
  have hbad_le : |fourierCoeffMod Jbad φbad (ξ * s)| ≤ 1 :=
    abs_fourierCoeffMod_le_one (fun x _ => hφbad x) (ξ * s)
  -- Express `fourierCoeffMod G φG (ξ * t)` via `crt_kloosterman_product_bound`
  let vP : K[X] → K[X] := fun P => modInv P (CP20.Divisor.block (SG.erase P)) * (ξ * t)
  have hsumG :
      ∑ x ∈ lowDegPoly K G.natDegree, φG x * (psi (resInf G ((ξ * t) * x)) : ℝ) =
      ∑ x ∈ (lowDegPoly K G.natDegree).filter (fun x => IsCoprime x G),
        ∏ P ∈ SG, (psi (resInf P (aP P * modInv P x + vP P * x)) : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [φG]
    split_ifs with hcop
    · have hpart : resInf G ((ξ * t) * x) = ∑ P ∈ SG, resInf P (vP P * x) := by
        rw [resInf_block_partial_fraction SG hSG ((ξ * t) * x)]
        refine Finset.sum_congr rfl fun P _ => ?_
        dsimp only [vP]; congr 1; ring
      have hpsi_prod : (psi (resInf G ((ξ * t) * x)) : ℝ) =
          ∏ P ∈ SG, (psi (resInf P (vP P * x)) : ℝ) := by
        rw [hpart]
        have hprod_int : ∀ T : Finset K[X], ∀ f : K[X] → K,
            psi (∑ P ∈ T, f P) = ∏ P ∈ T, psi (f P) := by
          intro T f
          induction T using Finset.induction_on with
          | empty => simp
          | @insert P T' hP ih => rw [Finset.sum_insert hP, Finset.prod_insert hP, psi_add, ih]
        rw [hprod_int, Int.cast_prod]
      rw [hpsi_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun P hP => ?_
      rw [← Int.cast_mul, ← psi_add, ← resInf_add (hSG P hP).2.ne_zero]
    · simp
  have hGbound : |fourierCoeffMod G φG (ξ * t)| ≤
      (2 : ℝ) ^ SG.card * (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2) := by
    unfold fourierCoeffMod
    rw [hsumG, abs_mul, abs_of_pos (one_div_pos.mpr (by positivity : (0 : ℝ) < (Fintype.card K : ℝ) ^ G.natDegree))]
    have hkl := crt_kloosterman_product_bound hWeil SG hSG aP vP ha
    calc
      (1 / (Fintype.card K : ℝ) ^ G.natDegree) *
          |∑ x ∈ (lowDegPoly K G.natDegree).filter (fun x => IsCoprime x G),
              ∏ P ∈ SG, (psi (resInf P (aP P * modInv P x + vP P * x)) : ℝ)|
          ≤ (1 / (Fintype.card K : ℝ) ^ G.natDegree) *
              ((2 : ℝ) ^ SG.card * (Fintype.card K : ℝ) ^ ((G.natDegree : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hkl (by positivity)
      _ = (2 : ℝ) ^ SG.card * (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2) := by
            rw [← Real.rpow_natCast (Fintype.card K : ℝ) G.natDegree]
            have hrpow : (1 / (Fintype.card K : ℝ) ^ (G.natDegree : ℝ)) *
                (Fintype.card K : ℝ) ^ ((G.natDegree : ℝ) / 2) =
                (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2) := by
              rw [one_div, ← Real.rpow_neg hqpos.le, ← Real.rpow_add hqpos]
              congr 1; ring
            rw [show (1 / (Fintype.card K : ℝ) ^ (G.natDegree : ℝ)) *
                ((2 : ℝ) ^ SG.card * (Fintype.card K : ℝ) ^ ((G.natDegree : ℝ) / 2)) =
                (2 : ℝ) ^ SG.card * ((1 / (Fintype.card K : ℝ) ^ (G.natDegree : ℝ)) *
                (Fintype.card K : ℝ) ^ ((G.natDegree : ℝ) / 2)) by ring, hrpow]
  calc
    |fourierCoeffMod G φG (ξ * t)| * |fourierCoeffMod Jbad φbad (ξ * s)|
        ≤ |fourierCoeffMod G φG (ξ * t)| * 1 :=
          mul_le_mul_of_nonneg_left hbad_le (abs_nonneg _)
    _ = |fourierCoeffMod G φG (ξ * t)| := mul_one _
    _ ≤ (2 : ℝ) ^ SG.card * (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2) := hGbound

omit [CharP K 2] in
/-- Elementary explicit bound on `2 ^ ω(G)`:
for any finite set `SG` of distinct monic irreducibles over `K`,
`2 ^ SG.card ≤ 2 ^ (|K| ^ 20) * |K| ^ ((block SG).natDegree / 20)`. -/
theorem two_pow_omega_bound (SG : Finset K[X])
    (hSG : ∀ P ∈ SG, Irreducible P ∧ P.Monic) :
    (2 : ℝ) ^ SG.card ≤
      (2 : ℝ) ^ (Fintype.card K ^ 20) *
        (Fintype.card K : ℝ) ^ (((CP20.Divisor.block SG).natDegree : ℝ) / 20) := by
  let Ssmall := SG.filter fun P => P.natDegree < 20
  let Slarge := SG.filter fun P => 20 ≤ P.natDegree
  have hdisj : Disjoint Ssmall Slarge := by
    rw [Finset.disjoint_filter]
    intro P _ h1 h2; omega
  have hunion : Ssmall ∪ Slarge = SG := by
    ext P
    simp only [Ssmall, Slarge, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : P.natDegree < 20
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, by omega⟩
  have hcard_split : SG.card = Ssmall.card + Slarge.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- Small primes: every P ∈ Ssmall is monic of degree < 20, hence in `⋃_{k < 20} monics K k`
  have hsmall_le : Ssmall.card ≤ Fintype.card K ^ 20 := by
    have hsub : Ssmall ⊆ (Finset.range 20).biUnion (fun k => CP20.Divisor.monics K k) := by
      intro P hP
      obtain ⟨hPSG, hlt⟩ := Finset.mem_filter.mp hP
      exact Finset.mem_biUnion.mpr ⟨P.natDegree, Finset.mem_range.mpr hlt,
        CP20.Divisor.mem_monics.mpr ⟨(hSG P hPSG).2, rfl⟩⟩
    have h1 : Ssmall.card ≤ ∑ k ∈ Finset.range 20, Fintype.card K ^ k := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun k _ => le_of_eq (CP20.Divisor.card_monics K k)
    have hq2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have hgeom : ∀ m : ℕ, ∑ k ∈ Finset.range m, Fintype.card K ^ k ≤ Fintype.card K ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        have hpos : 1 ≤ Fintype.card K ^ m := Nat.one_le_pow m _ Fintype.card_pos
        nlinarith
    exact h1.trans (hgeom 20)
  -- Large primes: `20 * Slarge.card ≤ (block SG).natDegree`
  have hlarge_le : 20 * Slarge.card ≤ (CP20.Divisor.block SG).natDegree := by
    have hdeg : (CP20.Divisor.block SG).natDegree = ∑ P ∈ SG, P.natDegree :=
      natDegree_prod_of_monic SG _ fun P hP => (hSG P hP).2
    rw [hdeg]
    calc
      20 * Slarge.card = ∑ _P ∈ Slarge, 20 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ P ∈ Slarge, P.natDegree :=
          Finset.sum_le_sum fun P hP => (Finset.mem_filter.mp hP).2
      _ ≤ ∑ P ∈ SG, P.natDegree :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hq2 : (2 : ℝ) ≤ (Fintype.card K : ℝ) := by
    have : 2 ≤ Fintype.card K := Fintype.one_lt_card
    exact_mod_cast this
  have hq1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by linarith
  have hlarge_real : (Slarge.card : ℝ) ≤ ((CP20.Divisor.block SG).natDegree : ℝ) / 20 := by
    have : (20 : ℝ) * (Slarge.card : ℝ) ≤ ((CP20.Divisor.block SG).natDegree : ℝ) := by
      exact_mod_cast hlarge_le
    linarith
  rw [hcard_split, pow_add]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact pow_le_pow_right₀ (by norm_num) hsmall_le
  · calc
      (2 : ℝ) ^ Slarge.card ≤ (Fintype.card K : ℝ) ^ Slarge.card :=
        pow_le_pow_left₀ (by norm_num) hq2 _
      _ = (Fintype.card K : ℝ) ^ (Slarge.card : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (Fintype.card K : ℝ) ^ (((CP20.Divisor.block SG).natDegree : ℝ) / 20) :=
        Real.rpow_le_rpow_of_exponent_le hq1 hlarge_real

end AffineCompletion

/-! ### 4. Reciprocal correlation bound eq. (5) and uniform root error eq. (8) -/

section CorrelationAndUniformError

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- The correlation factor `f_{A, h}(B) = 1_{AB squarefree} * ψ(resInf (A * B) (h * sqrtMod (A * B)))`
from `CP20-Q4 §2`, interpreted as `0` whenever `A * B` is not squarefree. -/
def corrFactor (A h B : K[X]) : ℤ :=
  if Squarefree (A * B) then psi (resInf (A * B) (h * sqrtMod (A * B))) else 0

theorem abs_corrFactor_le_one (A h B : K[X]) : |(corrFactor A h B : ℝ)| ≤ 1 := by
  unfold corrFactor
  split_ifs
  · rcases psi_eq_one_or_neg_one (resInf (A * B) (h * sqrtMod (A * B))) with h1 | h1 <;> simp [h1]
  · simp

/-- Squarefree monic least common multiple `A_* = lcm_i A_i` for a finite tuple
of monic squarefree polynomials `A : Fin m → K[X]`, realized as the product of the
union of their prime factor sets. -/
def lcmBlock {m : ℕ} (A : Fin m → K[X]) : K[X] :=
  CP20.Divisor.block (Finset.univ.biUnion fun i => CP20.Divisor.primes (A i))

omit [Fintype K] [CharP K 2] in
theorem mem_lcmBlock_primes {m : ℕ} {A : Fin m → K[X]} (hAmon : ∀ i, (A i).Monic)
    {P : K[X]} :
    P ∈ (Finset.univ.biUnion fun i => CP20.Divisor.primes (A i)) →
      Irreducible P ∧ P.Monic := by
  intro hP
  obtain ⟨i, _, hPi⟩ := Finset.mem_biUnion.mp hP
  obtain ⟨hPirr, hPmon, _⟩ := (CP20.Divisor.mem_primes (hAmon i).ne_zero).mp hPi
  exact ⟨hPirr, hPmon⟩

omit [Fintype K] [CharP K 2] in
theorem lcmBlock_monic {m : ℕ} {A : Fin m → K[X]} (hAmon : ∀ i, (A i).Monic) :
    (lcmBlock A).Monic :=
  monic_prod_of_monic _ _ fun _ hP => (mem_lcmBlock_primes hAmon hP).2

omit [Fintype K] [CharP K 2] in
theorem dvd_lcmBlock {m : ℕ} {A : Fin m → K[X]}
    (hAmon : ∀ i, (A i).Monic) (hAsq : ∀ i, Squarefree (A i)) (i : Fin m) :
    A i ∣ lcmBlock A := by
  have hsub : CP20.Divisor.primes (A i) ⊆
      Finset.univ.biUnion fun j => CP20.Divisor.primes (A j) :=
    Finset.subset_biUnion_of_mem (fun j => CP20.Divisor.primes (A j)) (Finset.mem_univ i)
  rw [← CP20.Divisor.squarefree_block (hAmon i) (hAsq i)]
  exact Finset.prod_dvd_prod_of_subset _ _ id hsub

omit [Fintype K] [CharP K 2] in
theorem lcmBlock_natDegree_le {m : ℕ} {A : Fin m → K[X]}
    (hAmon : ∀ i, (A i).Monic) (hAsq : ∀ i, Squarefree (A i)) :
    (lcmBlock A).natDegree ≤ ∑ i : Fin m, (A i).natDegree := by
  have hdeg : (lcmBlock A).natDegree =
      ∑ P ∈ (Finset.univ.biUnion fun i => CP20.Divisor.primes (A i)), P.natDegree :=
    natDegree_prod_of_monic _ _ fun P hP => (mem_lcmBlock_primes hAmon hP).2
  rw [hdeg]
  have hbi : ∀ (s : Finset (Fin m)),
      ∑ P ∈ s.biUnion (fun i => CP20.Divisor.primes (A i)), P.natDegree ≤
        ∑ i ∈ s, ∑ P ∈ CP20.Divisor.primes (A i), P.natDegree := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      have hu := Finset.sum_union_inter
        (s₁ := CP20.Divisor.primes (A i))
        (s₂ := s.biUnion fun j => CP20.Divisor.primes (A j))
        (f := Polynomial.natDegree)
      omega
  refine (hbi Finset.univ).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  have hblk : (∏ P ∈ CP20.Divisor.primes (A i), P) = A i :=
    CP20.Divisor.squarefree_block (hAmon i) (hAsq i)
  have hdeg_i : (∏ P ∈ CP20.Divisor.primes (A i), P).natDegree =
      ∑ P ∈ CP20.Divisor.primes (A i), P.natDegree :=
    natDegree_prod_of_monic (CP20.Divisor.primes (A i)) (fun P => P)
      (fun P hP => ((CP20.Divisor.mem_primes (hAmon i).ne_zero).mp hP).2.1)
  conv_rhs => rw [← hblk]
  exact hdeg_i.symm

omit [Fintype K] [CharP K 2] in
theorem isCoprime_lcmBlock_iff {m : ℕ} {A : Fin m → K[X]}
    (hAmon : ∀ i, (A i).Monic) (hAsq : ∀ i, Squarefree (A i)) (B : K[X]) :
    IsCoprime (lcmBlock A) B ↔ ∀ i : Fin m, IsCoprime (A i) B := by
  constructor
  · intro hcop i
    obtain ⟨a, b, hab⟩ := hcop
    obtain ⟨c, hc⟩ := dvd_lcmBlock hAmon hAsq i
    exact ⟨a * c, b, by linear_combination hab - a * hc⟩
  · intro hall
    rw [lcmBlock, CP20.Divisor.block]
    refine IsCoprime.prod_left fun P hP => ?_
    obtain ⟨i, _, hPi⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨_, _, hPdvd⟩ := (CP20.Divisor.mem_primes (hAmon i).ne_zero).mp hPi
    obtain ⟨a, b, hab⟩ := hall i
    obtain ⟨c, hc⟩ := hPdvd
    exact ⟨a * c, b, by linear_combination hab - a * hc⟩

omit [Fintype K] [CharP K 2] in
/-- Squarefree product characterization in `K[X]`:
if `A` is squarefree and `A ≠ 0, B ≠ 0`, then `Squarefree (A * B) ↔ Squarefree B ∧ IsCoprime A B`. -/
theorem squarefree_mul_iff_of_squarefree_left {A B : K[X]}
    (hA0 : A ≠ 0) (hB0 : B ≠ 0) (hAsq : Squarefree A) :
    Squarefree (A * B) ↔ Squarefree B ∧ IsCoprime A B := by
  constructor
  · intro hAB
    refine ⟨?_, ?_⟩
    · intro r hr
      exact hAB r (hr.trans (dvd_mul_left B A))
    · rw [isCoprime_iff_no_irreducible_common_factor (Or.inl hA0)]
      intro P hP ⟨hPA, hPB⟩
      exact hP.not_isUnit (hAB P (mul_dvd_mul hPA hPB))
  · rintro ⟨hBsq, hcop⟩ r hr
    by_contra hru
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_dvd_iff] at hr
      exact mul_ne_zero hA0 hB0 hr
    obtain ⟨P, hPirr, hPr⟩ := WfDvdMonoid.exists_irreducible_factor hru hr0
    have hPprime : Prime P := irreducible_iff_prime.mp hPirr
    have hP2 : P * P ∣ A * B := (mul_dvd_mul hPr hPr).trans hr
    have hP1 : P ∣ A * B := (dvd_mul_right P P).trans hP2
    rcases hPprime.dvd_or_dvd hP1 with hPA | hPB
    · have hnotPB : ¬ P ∣ B := fun hPB =>
        (isCoprime_iff_no_irreducible_common_factor (Or.inl hA0)).mp hcop P hPirr ⟨hPA, hPB⟩
      obtain ⟨A₁, hA₁⟩ := hPA
      have hP_A₁B : P ∣ A₁ * B := by
        have h1 : P * P ∣ P * (A₁ * B) := by rwa [← mul_assoc, ← hA₁]
        exact (mul_dvd_mul_iff_left hPirr.ne_zero).mp h1
      rcases hPprime.dvd_or_dvd hP_A₁B with hPA₁ | hPB
      · exact hPirr.not_isUnit (hAsq P (by rw [hA₁]; exact mul_dvd_mul_left P hPA₁))
      · exact hnotPB hPB
    · have hnotPA : ¬ P ∣ A := fun hPA =>
        (isCoprime_iff_no_irreducible_common_factor (Or.inl hA0)).mp hcop P hPirr ⟨hPA, hPB⟩
      obtain ⟨B₁, hB₁⟩ := hPB
      have hP_AB₁ : P ∣ A * B₁ := by
        have h1 : P * P ∣ P * (A * B₁) := by
          rw [show P * (A * B₁) = A * (P * B₁) by ring, ← hB₁]
          exact hP2
        exact (mul_dvd_mul_iff_left hPirr.ne_zero).mp h1
      rcases hPprime.dvd_or_dvd hP_AB₁ with hPA | hPB₁
      · exact hnotPA hPA
      · exact hPirr.not_isUnit (hBsq P (by rw [hB₁]; exact mul_dvd_mul_left P hPB₁))

/-- Local reciprocal quotient lemma extracted from `CP20-Q4` eq. (6):
for a single factor `(A, h)`, monic squarefree `A`, `h ∈ lowDegPoly K d`, good `D`,
and `C ∈ coordCBox K b` with `B = C ^ 2 + X * D ^ 2` such that `Squarefree (A * B)`,
there exists `W` satisfying `sqrtMod (A * B) * D - C = B * W`, the congruence mod `A * D`,
the reciprocal congruence `D ∣ (C * W - 1)`, and the residue transfer to `J = D₀ * Astar`. -/
private theorem exists_reciprocal_quotient
    {b d t : ℕ} {A h D Cpoly Astar Q J : K[X]} {cD : K}
    (hAmon : A.Monic) (hAsq : Squarefree A) (hh : h ∈ lowDegPoly K d)
    (hD : D ∈ goodDSet K b t) (hCbox : Cpoly ∈ coordCBox K b)
    (hgap : d + t < 2 * (b / 2))
    (hcD0 : cD ≠ 0) (hAstarMon : Astar.Monic) (hJmon : J.Monic)
    (hAQ : A * Q = Astar) (hden_eq : A * D * Q = C cD * J)
    (hsupp : Squarefree (A * (Cpoly ^ 2 + X * D ^ 2))) :
    ∃ W : K[X],
      sqrtMod (A * (Cpoly ^ 2 + X * D ^ 2)) * D - Cpoly = (Cpoly ^ 2 + X * D ^ 2) * W ∧
      (A * D) ∣ ((Cpoly ^ 2 + X * D ^ 2) * W - (sqrtMod A * D - Cpoly)) ∧
      D ∣ (Cpoly * W - 1) ∧
      resInf (A * (Cpoly ^ 2 + X * D ^ 2)) (h * sqrtMod (A * (Cpoly ^ 2 + X * D ^ 2))) =
        resInf J (C cD⁻¹ * (h * Q * W)) := by
  obtain ⟨hDbox, hD0, hDdeg_ge, _⟩ := mem_goodDSet_iff.mp hD
  set B : K[X] := Cpoly ^ 2 + X * D ^ 2
  obtain ⟨hBmon, hBdeg⟩ := CP20.Divisor.mem_monics.mp (char2_decomp_mem_monics hCbox hDbox)
  have hAiBmon : (A * B).Monic := hAmon.mul hBmon
  have hBsq : Squarefree B :=
    ((squarefree_mul_iff_of_squarefree_left hAmon.ne_zero hBmon.ne_zero hAsq).mp hsupp).1
  have hcopCD : IsCoprime Cpoly D := (squarefree_char2_decomp_iff Cpoly D hBmon.ne_zero).mp hBsq
  set RAB := sqrtMod (A * B)
  set RA := sqrtMod A
  have hRAB_dvd : (A * B) ∣ (RAB ^ 2 + X) := sqrtMod_dvd hAiBmon hsupp
  have hRA_dvd : A ∣ (RA ^ 2 + X) := sqrtMod_dvd hAmon hAsq
  have hB_dvd_sq : B ∣ (RAB * D - Cpoly) ^ 2 := by
    have hid : (RAB * D - Cpoly) ^ 2 = (RAB ^ 2 + X) * D ^ 2 + B := by
      dsimp only [B]
      rw [CharTwo.sub_eq_add, CharTwo.add_sq, mul_pow]
      have h2XD2 : X * D ^ 2 + X * D ^ 2 = 0 := CharTwo.add_self_eq_zero _
      calc
        RAB ^ 2 * D ^ 2 + Cpoly ^ 2
            = RAB ^ 2 * D ^ 2 + Cpoly ^ 2 + (X * D ^ 2 + X * D ^ 2) := by rw [h2XD2, add_zero]
        _ = (RAB ^ 2 + X) * D ^ 2 + (Cpoly ^ 2 + X * D ^ 2) := by ring
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_left ((dvd_mul_left B A).trans hRAB_dvd) _) dvd_rfl
  obtain ⟨W, hW⟩ := dvd_of_squarefree_dvd_sq hBsq hB_dvd_sq
  have hA_dvd_diff : A ∣ (RAB - RA) := by
    have hsq_dvd : A ∣ (RAB - RA) ^ 2 := by
      have hid : (RAB - RA) ^ 2 = (RAB ^ 2 + X) + (RA ^ 2 + X) := by
        rw [CharTwo.sub_eq_add, CharTwo.add_sq]
        have h2X : (X : K[X]) + X = 0 := CharTwo.add_self_eq_zero _
        calc
          RAB ^ 2 + RA ^ 2 = RAB ^ 2 + RA ^ 2 + (X + X) := by rw [h2X, add_zero]
          _ = (RAB ^ 2 + X) + (RA ^ 2 + X) := by ring
      rw [hid]
      exact dvd_add ((dvd_mul_right A B).trans hRAB_dvd) hRA_dvd
    exact dvd_of_squarefree_dvd_sq hAsq hsq_dvd
  obtain ⟨hmodAD, _, hmodD⟩ := reciprocal_identity_eq6 rfl hA_dvd_diff hW
  have hres_eq : resInf (A * B) (h * RAB) = resInf J (C cD⁻¹ * (h * Q * W)) := by
    have hsum_res :
        resInf (A * B) (h * RAB) + resInf (A * D) (h * W) = resInf (A * B * D) (h * Cpoly) := by
      have h1 : resInf (A * B) (h * RAB) = resInf (A * B * D) (h * RAB * D) :=
        (resInf_mul_right hAiBmon.ne_zero hD0 (h * RAB)).symm
      have h2 : resInf (A * D) (h * W) = resInf (A * B * D) (h * W * B) := by
        rw [show A * B * D = A * D * B by ring]
        exact (resInf_mul_right (mul_ne_zero hAmon.ne_zero hD0) hBmon.ne_zero (h * W)).symm
      rw [h1, h2, ← resInf_add (mul_ne_zero hAiBmon.ne_zero hD0)]
      congr 1
      have hCeq : RAB * D + W * B = Cpoly := by
        have h0 : RAB * D + B * W = Cpoly := by
          have := hW
          rw [CharTwo.sub_eq_add] at this
          have hadd : (RAB * D + Cpoly) + B * W = 0 := by rw [this, CharTwo.add_self_eq_zero]
          have := eq_neg_of_add_eq_zero_left (show (RAB * D + B * W) + Cpoly = 0 by linear_combination hadd)
          rwa [CharTwo.neg_eq] at this
        linear_combination h0
      calc
        h * RAB * D + h * W * B = h * (RAB * D + W * B) := by ring
        _ = h * Cpoly := by rw [hCeq]
    have hzero : resInf (A * B * D) (h * Cpoly) = 0 := by
      refine resInf_eq_zero_of_degree_add_one_lt (mul_ne_zero hAiBmon.ne_zero hD0) ?_
      by_cases hhC0 : h * Cpoly = 0
      · rw [hhC0, degree_zero, degree_eq_natDegree (mul_ne_zero hAiBmon.ne_zero hD0)]
        exact WithBot.bot_lt_coe _
      · have hh0 : h ≠ 0 := left_ne_zero_of_mul hhC0
        have hC0 : Cpoly ≠ 0 := right_ne_zero_of_mul hhC0
        have hh_lt : h.natDegree < d := (natDegree_lt_iff_degree_lt hh0).mpr (mem_lowDegPoly.mp hh)
        have hC_le : Cpoly.natDegree ≤ b / 2 := natDegree_le_of_mem_coordCBox hCbox
        have hden_deg : (A * B * D).natDegree = A.natDegree + b + D.natDegree := by
          rw [natDegree_mul hAiBmon.ne_zero hD0, natDegree_mul hAmon.ne_zero hBmon.ne_zero, hBdeg]
        rw [degree_eq_natDegree hhC0, degree_eq_natDegree (mul_ne_zero hAiBmon.ne_zero hD0),
          natDegree_mul hh0 hC0, hden_deg]
        have hnat : h.natDegree + Cpoly.natDegree + 1 < A.natDegree + b + D.natDegree := by
          have hb2 : 2 * (b / 2) ≤ b := Nat.mul_div_le b 2
          omega
        exact_mod_cast hnat
    rw [hzero] at hsum_res
    have heq1 : resInf (A * B) (h * RAB) = resInf (A * D) (h * W) := by
      have := eq_neg_of_add_eq_zero_left hsum_res
      rwa [CharTwo.neg_eq] at this
    rw [heq1]
    have hQ0 : Q ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hAQ; exact hAstarMon.ne_zero hAQ.symm
    rw [← resInf_mul_right (mul_ne_zero hAmon.ne_zero hD0) hQ0 (h * W), hden_eq,
      resInf_C_mul_den hJmon.ne_zero hcD0]
    congr 1; ring
  exact ⟨W, hW, hmodAD, hmodD hcopCD, hres_eq⟩

/-- Helper for the bad-modulus residue congruence inside `fixed_D_correlation_bound`:
proves `(A_i * Dbad) ∣ (W_i - (sqrtMod A_i * D - C % Jbad) * modInv (A_i * Dbad) ((C % Jbad)^2 + X * D^2))`. -/
private theorem dvd_W_sub_Wbad
    {Ai D Dbad Jbad Cpoly Wi : K[X]}
    (hDbadMon : Dbad.Monic)
    (hAiDbad_dvd_Jbad : Ai * Dbad ∣ Jbad)
    (hAiDbad_dvd_AiD : Ai * Dbad ∣ Ai * D)
    (hDbad_dvd_D : Dbad ∣ D)
    (hcop_CDbad : IsCoprime (Cpoly % Jbad) Dbad)
    (hcop_Ai_Bmod : IsCoprime Ai ((Cpoly % Jbad) ^ 2 + X * D ^ 2))
    (hmodAD : (Ai * D) ∣ ((Cpoly ^ 2 + X * D ^ 2) * Wi - (sqrtMod Ai * D - Cpoly))) :
    (Ai * Dbad) ∣
      (Wi - (sqrtMod Ai * D - Cpoly % Jbad) *
        modInv (Ai * Dbad) ((Cpoly % Jbad) ^ 2 + X * D ^ 2)) := by
  set B : K[X] := Cpoly ^ 2 + X * D ^ 2
  set Bmod : K[X] := (Cpoly % Jbad) ^ 2 + X * D ^ 2
  have hC_sub_Jbad : Jbad ∣ (Cpoly - Cpoly % Jbad) := by
    refine ⟨Cpoly / Jbad, ?_⟩
    have h := EuclideanDomain.div_add_mod Cpoly Jbad
    linear_combination -h
  have hC_sub : Ai * Dbad ∣ (Cpoly - Cpoly % Jbad) := hAiDbad_dvd_Jbad.trans hC_sub_Jbad
  have hB_sub : Ai * Dbad ∣ (B - Bmod) := by
    have hsq_sub : B - Bmod = (Cpoly - Cpoly % Jbad) ^ 2 := by
      dsimp only [B, Bmod]
      rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, CharTwo.add_sq]
      have h2XD2 : X * D ^ 2 + X * D ^ 2 = 0 := CharTwo.add_self_eq_zero _
      calc
        Cpoly ^ 2 + X * D ^ 2 + ((Cpoly % Jbad) ^ 2 + X * D ^ 2)
            = Cpoly ^ 2 + (Cpoly % Jbad) ^ 2 + (X * D ^ 2 + X * D ^ 2) := by ring
        _ = Cpoly ^ 2 + (Cpoly % Jbad) ^ 2 := by rw [h2XD2, add_zero]
    rw [hsq_sub, sq]
    exact dvd_mul_of_dvd_left hC_sub _
  have hcop_Dbad_Bmod : IsCoprime Dbad Bmod := by
    rw [isCoprime_iff_no_irreducible_common_factor (Or.inl hDbadMon.ne_zero)]
    intro R hR ⟨hRDbad, hRBmod⟩
    have hRD : R ∣ D := hRDbad.trans hDbad_dvd_D
    have hRC2 : R ∣ (Cpoly % Jbad) ^ 2 := by
      have hsub := dvd_sub hRBmod (dvd_mul_of_dvd_right (dvd_pow hRD (by decide : 2 ≠ 0)) X)
      simpa [Bmod] using hsub
    have hRC : R ∣ Cpoly % Jbad := (irreducible_iff_prime.mp hR).dvd_of_dvd_pow hRC2
    exact (isCoprime_iff_no_irreducible_common_factor (Or.inr hDbadMon.ne_zero)).mp
      hcop_CDbad R hR ⟨hRC, hRDbad⟩
  have hcop_AiDbad_Bmod : IsCoprime (Ai * Dbad) Bmod := hcop_Ai_Bmod.mul_left hcop_Dbad_Bmod
  have hinv_Bmod : (Ai * Dbad) ∣ (Bmod * modInv (Ai * Dbad) Bmod - 1) :=
    dvd_mul_modInv_sub_one hcop_AiDbad_Bmod
  have hBW : (Ai * Dbad) ∣ (Bmod * Wi - (sqrtMod Ai * D - Cpoly % Jbad)) := by
    have h1 : (Ai * Dbad) ∣ (B * Wi - (sqrtMod Ai * D - Cpoly)) := hAiDbad_dvd_AiD.trans hmodAD
    have hid2 : Bmod * Wi - (sqrtMod Ai * D - Cpoly % Jbad) =
        (B * Wi - (sqrtMod Ai * D - Cpoly)) - (B - Bmod) * Wi - (Cpoly - Cpoly % Jbad) := by ring
    rw [hid2]
    exact dvd_sub (dvd_sub h1 (dvd_mul_of_dvd_left hB_sub _)) hC_sub
  have hBmod_diff : (Ai * Dbad) ∣
      (Bmod * (Wi - (sqrtMod Ai * D - Cpoly % Jbad) * modInv (Ai * Dbad) Bmod)) := by
    have hid3 : Bmod * (Wi - (sqrtMod Ai * D - Cpoly % Jbad) * modInv (Ai * Dbad) Bmod) =
        (Bmod * Wi - (sqrtMod Ai * D - Cpoly % Jbad)) -
          (sqrtMod Ai * D - Cpoly % Jbad) * (Bmod * modInv (Ai * Dbad) Bmod - 1) := by ring
    rw [hid3]
    exact dvd_sub hBW (dvd_mul_of_dvd_right hinv_Bmod _)
  obtain ⟨u, v, huv⟩ := hcop_AiDbad_Bmod
  have hfinal : (Ai * Dbad) ∣
      (u * (Ai * Dbad) + v * Bmod) *
        (Wi - (sqrtMod Ai * D - Cpoly % Jbad) * modInv (Ai * Dbad) Bmod) := by
    rw [add_mul]
    refine dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) ?_
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hBmod_diff v
  rwa [huv, one_mul] at hfinal

/-- Helper proving the CRT splitting of the squarefree support condition for fixed good `D`. -/
private theorem fixed_D_support_iff
    {m b : ℕ} {A : Fin m → K[X]} {D D₀ G Dbad Astar Jbad Cpoly : K[X]}
    (hm : m ≠ 0) (hAmon : ∀ i, (A i).Monic) (hAsq : ∀ i, Squarefree (A i))
    (hD0 : D ≠ 0) (hDbox : D ∈ coordDBox K b) (hCbox : Cpoly ∈ coordCBox K b)
    (hD₀mon : D₀.Monic) (hD₀_assoc : Associated D D₀)
    (hGmon : G.Monic) (hDbadMon : Dbad.Monic) (hAstarMon : Astar.Monic)
    (hAstar_eq : Astar = lcmBlock A) (hD₀_fac : G * Dbad = D₀) (hJbad_eq : Jbad = Dbad * Astar) :
    (∀ i : Fin m, Squarefree (A i * (Cpoly ^ 2 + X * D ^ 2))) ↔
      IsCoprime (Cpoly % G) G ∧
      (IsCoprime (Cpoly % Jbad) Dbad ∧ IsCoprime Astar ((Cpoly % Jbad) ^ 2 + X * D ^ 2)) := by
  set B : K[X] := Cpoly ^ 2 + X * D ^ 2
  have hBmon : B.Monic := (CP20.Divisor.mem_monics.mp (char2_decomp_mem_monics hCbox hDbox)).1
  have hcop_mod_left : ∀ M x : K[X], M.Monic → (IsCoprime x M ↔ IsCoprime (x % M) M) := by
    intro M x hM
    have hxmod : M ∣ (x - x % M) := by
      refine ⟨x / M, ?_⟩; have h := EuclideanDomain.div_add_mod x M; linear_combination -h
    rw [isCoprime_comm, isCoprime_comm (x := x % M),
      isCoprime_iff_no_irreducible_common_factor (Or.inl hM.ne_zero),
      isCoprime_iff_no_irreducible_common_factor (Or.inl hM.ne_zero)]
    refine forall₂_congr fun R _ => ?_
    constructor
    · intro h ⟨hRM, hRxm⟩
      have hRx : R ∣ x := by have := dvd_add hRxm (hRM.trans hxmod); rwa [add_sub_cancel] at this
      exact h ⟨hRM, hRx⟩
    · intro h ⟨hRM, hRx⟩
      have hRxm : R ∣ x % M := by have := dvd_sub hRx (hRM.trans hxmod); rwa [sub_sub_cancel] at this
      exact h ⟨hRM, hRxm⟩
  have h1 : (∀ i : Fin m, Squarefree (A i * B)) ↔
      Squarefree B ∧ ∀ i : Fin m, IsCoprime (A i) B := by
    constructor
    · intro hall
      let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      have h0 := (squarefree_mul_iff_of_squarefree_left (hAmon i0).ne_zero hBmon.ne_zero (hAsq i0)).mp (hall i0)
      exact ⟨h0.1, fun i =>
        ((squarefree_mul_iff_of_squarefree_left (hAmon i).ne_zero hBmon.ne_zero (hAsq i)).mp (hall i)).2⟩
    · rintro ⟨hBsq, hcop⟩ i
      exact (squarefree_mul_iff_of_squarefree_left (hAmon i).ne_zero hBmon.ne_zero (hAsq i)).mpr
        ⟨hBsq, hcop i⟩
  have h2 : Squarefree B ↔ IsCoprime Cpoly D₀ := by
    rw [squarefree_char2_decomp_iff Cpoly D hBmon.ne_zero]
    rw [isCoprime_iff_no_irreducible_common_factor (Or.inr hD0),
        isCoprime_iff_no_irreducible_common_factor (Or.inr hD₀mon.ne_zero)]
    refine forall₂_congr fun R _ => ?_
    constructor <;> intro h ⟨hRC, hRD⟩
    · exact h ⟨hRC, hRD.trans hD₀_assoc.symm.dvd⟩
    · exact h ⟨hRC, hRD.trans hD₀_assoc.dvd⟩
  have h3 : IsCoprime Cpoly D₀ ↔ IsCoprime Cpoly G ∧ IsCoprime Cpoly Dbad := by
    rw [← hD₀_fac, IsCoprime.mul_right_iff]
  have hCsubJbad : Jbad ∣ (Cpoly - Cpoly % Jbad) := by
    refine ⟨Cpoly / Jbad, ?_⟩; have h := EuclideanDomain.div_add_mod Cpoly Jbad; linear_combination -h
  have hDbad_cop : IsCoprime Cpoly Dbad ↔ IsCoprime (Cpoly % Jbad) Dbad := by
    have hsub : Dbad ∣ (Cpoly - Cpoly % Jbad) := (hJbad_eq ▸ dvd_mul_right Dbad Astar).trans hCsubJbad
    rw [isCoprime_comm, isCoprime_comm (x := Cpoly % Jbad),
      isCoprime_iff_no_irreducible_common_factor (Or.inl hDbadMon.ne_zero),
      isCoprime_iff_no_irreducible_common_factor (Or.inl hDbadMon.ne_zero)]
    refine forall₂_congr fun R _ => ?_
    constructor <;> intro h ⟨hRD, hRC⟩
    · exact h ⟨hRD, by have := dvd_add hRC (hRD.trans hsub); rwa [add_sub_cancel] at this⟩
    · exact h ⟨hRD, by have := dvd_sub hRC (hRD.trans hsub); rwa [sub_sub_cancel] at this⟩
  have hAstar_cop : IsCoprime Astar B ↔ IsCoprime Astar ((Cpoly % Jbad) ^ 2 + X * D ^ 2) := by
    have hsub : Astar ∣ (B - ((Cpoly % Jbad) ^ 2 + X * D ^ 2)) := by
      have hCA : Astar ∣ (Cpoly - Cpoly % Jbad) := (hJbad_eq ▸ dvd_mul_left Astar Dbad).trans hCsubJbad
      have hsq_sub : B - ((Cpoly % Jbad) ^ 2 + X * D ^ 2) = (Cpoly - Cpoly % Jbad) ^ 2 := by
        dsimp only [B]
        rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, CharTwo.add_sq]
        have h2XD2 : X * D ^ 2 + X * D ^ 2 = 0 := CharTwo.add_self_eq_zero _
        calc
          Cpoly ^ 2 + X * D ^ 2 + ((Cpoly % Jbad) ^ 2 + X * D ^ 2)
              = Cpoly ^ 2 + (Cpoly % Jbad) ^ 2 + (X * D ^ 2 + X * D ^ 2) := by ring
          _ = Cpoly ^ 2 + (Cpoly % Jbad) ^ 2 := by rw [h2XD2, add_zero]
      rw [hsq_sub, sq]
      exact dvd_mul_of_dvd_left hCA _
    rw [isCoprime_iff_no_irreducible_common_factor (Or.inl hAstarMon.ne_zero),
        isCoprime_iff_no_irreducible_common_factor (Or.inl hAstarMon.ne_zero)]
    refine forall₂_congr fun R _ => ?_
    constructor <;> intro h ⟨hRA, hRB⟩
    · exact h ⟨hRA, by have := dvd_add hRB (hRA.trans hsub); rwa [add_sub_cancel] at this⟩
    · exact h ⟨hRA, by have := dvd_sub hRB (hRA.trans hsub); rwa [sub_sub_cancel] at this⟩
  rw [h1, h2, h3, ← isCoprime_lcmBlock_iff hAmon hAsq, ← hAstar_eq, hcop_mod_left G Cpoly hGmon,
    hDbad_cop, hAstar_cop, and_assoc]

/-- **Fixed-`D` correlation bound** (`CP20-Q4 §§3–4`):
for any fixed good `D ∈ goodDSet K b t`, any `m`-tuple of monic squarefree `A i` with
`Astar = lcmBlock A` and `h i ∈ lowDegPoly K d` such that `H = ∑ i, h i * (Astar / A i) ≠ 0`,
and assuming `d + t < 2 * (b / 2)`, under `hWeil : WeilKloostermanAll`:
`|(1 / q ^ coordCDim b) * ∑ C ∈ coordCBox K b, ∏ i, corrFactor (A i) (h i) (C ^ 2 + X * D ^ 2)|
  ≤ q ^ Astar.natDegree * 2 ^ (goodPrimes D Astar H).card * q ^ (- (goodMod D Astar H).natDegree / 2)`. -/
theorem fixed_D_correlation_bound (hWeil : WeilKloostermanAll)
    {m b d t : ℕ} {A h : Fin m → K[X]} {D : K[X]}
    (hAmon : ∀ i, (A i).Monic) (hAsq : ∀ i, Squarefree (A i))
    (hh : ∀ i, h i ∈ lowDegPoly K d)
    (hD : D ∈ goodDSet K b t)
    (hH : (∑ i : Fin m, h i * (lcmBlock A / A i)) ≠ 0)
    (hgap : d + t < 2 * (b / 2)) :
    |(1 / (Fintype.card K : ℝ) ^ coordCDim b) *
        ∑ C ∈ coordCBox K b, ∏ i : Fin m, (corrFactor (A i) (h i) (C ^ 2 + X * D ^ 2) : ℝ)| ≤
      (Fintype.card K : ℝ) ^ (lcmBlock A).natDegree *
        (2 : ℝ) ^ (goodPrimes D (lcmBlock A) (∑ i : Fin m, h i * (lcmBlock A / A i))).card *
        (Fintype.card K : ℝ) ^
          (-((goodMod D (lcmBlock A) (∑ i : Fin m, h i * (lcmBlock A / A i))).natDegree : ℝ) / 2) := by
  obtain ⟨hDbox, hD0, hDdeg_ge, _⟩ := mem_goodDSet_iff.mp hD
  set Astar : K[X] := lcmBlock A
  have hAstarMon : Astar.Monic := lcmBlock_monic hAmon
  set Q : Fin m → K[X] := fun i => Astar / A i
  have hAQ : ∀ i, A i * Q i = Astar := fun i =>
    EuclideanDomain.mul_div_cancel' (hAmon i).ne_zero (dvd_lcmBlock hAmon hAsq i)
  set H : K[X] := ∑ i : Fin m, h i * Q i
  set cD : K := D.leadingCoeff
  have hcD0 : cD ≠ 0 := leadingCoeff_ne_zero.mpr hD0
  set D₀ : K[X] := C cD⁻¹ * D
  have hD₀mon : D₀.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hcD0]
  have hD_eq : D = C cD * D₀ := by
    dsimp only [D₀]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hcD0, C_1, one_mul]
  have hD₀_assoc : Associated D D₀ := by
    obtain ⟨u, hu⟩ := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hcD0))
    refine ⟨u, ?_⟩
    rw [hu, mul_comm]
  have hnf_D₀ : normalizedFactors D₀ = normalizedFactors D := by
    dsimp only [D₀]
    rw [normalizedFactors_mul (C_ne_zero.mpr (inv_ne_zero hcD0)) hD0,
      normalizedFactors_of_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hcD0))),
      zero_add]
  have hD₀deg : D₀.natDegree = D.natDegree := by
    dsimp only [D₀]; exact natDegree_C_mul (inv_ne_zero hcD0)
  -- Good primes `SG` and modulus `G = block SG`, bad part `Dbad = D₀ / G`, `Jbad = Dbad * Astar`
  set SG : Finset K[X] := goodPrimes D Astar H
  set G : K[X] := CP20.Divisor.block SG
  have hSG_prop : ∀ P ∈ SG, Irreducible P ∧ P.Monic := by
    intro P hP
    obtain ⟨hPi, hPm, _⟩ := (CP20.Divisor.mem_primes hD0).mp (Finset.mem_filter.mp hP).1
    exact ⟨hPi, hPm⟩
  have hSG_sub_D₀ : SG ⊆ CP20.Divisor.primes D₀ := by
    intro P hP
    have hPD : P ∈ CP20.Divisor.primes D := (Finset.mem_filter.mp hP).1
    simpa [CP20.Divisor.primes, hnf_D₀] using hPD
  obtain ⟨hGmon, hGdvdD₀, _, _, _⟩ := CP20.Divisor.block_props hD₀mon hSG_sub_D₀
  change G.Monic at hGmon
  change G ∣ D₀ at hGdvdD₀
  set Dbad : K[X] := D₀ / G
  have hD₀_fac : G * Dbad = D₀ := EuclideanDomain.mul_div_cancel' hGmon.ne_zero hGdvdD₀
  have hDbadMon : Dbad.Monic := hGmon.of_mul_monic_left (hD₀_fac.symm ▸ hD₀mon)
  have hcopGDbad : IsCoprime G Dbad := by
    rw [isCoprime_iff_no_irreducible_common_factor (Or.inl hGmon.ne_zero)]
    intro P hPirr ⟨hPG, hPDbad⟩
    have hPnorm : normalize P ∈ SG := by
      have h1 : P ∣ CP20.Divisor.block SG := hPG
      have hPprime : Prime P := irreducible_iff_prime.mp hPirr
      obtain ⟨P₀, hP₀SG, hPP₀⟩ := hPprime.exists_mem_finset_dvd h1
      have hP₀prop := hSG_prop P₀ hP₀SG
      have hassoc : Associated P P₀ := hPirr.associated_of_dvd hP₀prop.1 hPP₀
      have hnorm_eq : normalize P = P₀ := by
        rw [normalize_eq_normalize_iff.mpr ⟨hassoc.dvd, hassoc.symm.dvd⟩,
          hP₀prop.2.normalize_eq_self]
      rwa [hnorm_eq]
    have hPnorm_dvd_G : normalize P ∣ G := (associated_normalize P).symm.dvd.trans hPG
    have hPnorm_dvd_Dbad : normalize P ∣ Dbad := (associated_normalize P).symm.dvd.trans hPDbad
    have hP2_dvd_D₀ : (normalize P) ^ 2 ∣ D₀ := by
      rw [← hD₀_fac, sq]; exact mul_dvd_mul hPnorm_dvd_G hPnorm_dvd_Dbad
    have hcnt2 : 2 ≤ (normalizedFactors D₀).count (normalize P) := by
      have hle := (dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero 2 (hSG_prop _ hPnorm).2.ne_zero) hD₀mon.ne_zero).mp hP2_dvd_D₀
      have hnf2 : normalizedFactors ((normalize P) ^ 2) = Multiset.replicate 2 (normalize P) := by
        rw [normalizedFactors_pow, normalizedFactors_irreducible (hSG_prop _ hPnorm).1,
          (hSG_prop _ hPnorm).2.normalize_eq_self, Multiset.nsmul_singleton]
      have hcnt := (Multiset.le_iff_count.mp hle) (normalize P)
      rwa [hnf2, Multiset.count_replicate_self] at hcnt
    have hcnt1 : (normalizedFactors D).count (normalize P) = 1 := (Finset.mem_filter.mp hPnorm).2.1
    rw [hnf_D₀] at hcnt2
    omega
  have hcopGAstar : IsCoprime G Astar := by
    rw [show G = CP20.Divisor.block SG from rfl, CP20.Divisor.block]
    refine IsCoprime.prod_left fun P hP => ?_
    exact (hSG_prop P hP).1.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hP).2.2.1
  set Jbad : K[X] := Dbad * Astar
  have hJbadMon : Jbad.Monic := hDbadMon.mul hAstarMon
  have hcopGJ : IsCoprime G Jbad := hcopGDbad.mul_right hcopGAstar
  set J : K[X] := G * Jbad
  have hJmon : J.Monic := hGmon.mul hJbadMon
  have hJ_eq : J = D₀ * Astar := by dsimp only [J, Jbad]; rw [← mul_assoc, hD₀_fac]
  have ⟨sG, tG, hbezGJ⟩ := hcopGJ
  -- Define `aP` on `SG`, `φbad` on `K[X]`, and `φext` on `K[X]`
  let aP : K[X] → K[X] := fun P =>
    modInv P (CP20.Divisor.block (SG.erase P)) * tG * C cD⁻¹ * H
  have haP : ∀ P ∈ SG, ¬ P ∣ aP P := by
    intro P hP
    have hPprime : Prime P := irreducible_iff_prime.mp (hSG_prop P hP).1
    have hcop_erase : IsCoprime P (CP20.Divisor.block (SG.erase P)) := by
      refine IsCoprime.prod_right fun R hR =>
        (hSG_prop P hP).1.coprime_iff_not_dvd.mpr fun hd => ?_
      obtain ⟨hRP, hRSG⟩ := Finset.mem_erase.mp hR
      have heq := eq_of_monic_of_associated (hSG_prop P hP).2 (hSG_prop R hRSG).2
        ((hSG_prop P hP).1.associated_of_dvd (hSG_prop R hRSG).1 hd)
      exact hRP heq.symm
    have h1 : ¬ P ∣ modInv P (CP20.Divisor.block (SG.erase P)) := by
      intro hd
      have hinv := dvd_mul_modInv_sub_one hcop_erase
      have hP1 : P ∣ 1 := by
        have hsub := dvd_sub (dvd_mul_of_dvd_right hd (CP20.Divisor.block (SG.erase P))) hinv
        simpa using hsub
      exact (hSG_prop P hP).1.not_isUnit (isUnit_of_dvd_one hP1)
    have h2 : ¬ P ∣ tG := by
      intro hd
      have hPG : P ∣ G := Finset.dvd_prod_of_mem _ hP
      have hP1 : P ∣ 1 := by
        rw [← hbezGJ]
        exact dvd_add (dvd_mul_of_dvd_right hPG sG) (dvd_mul_of_dvd_left hd Jbad)
      exact (hSG_prop P hP).1.not_isUnit (isUnit_of_dvd_one hP1)
    have h3 : ¬ P ∣ C cD⁻¹ := by
      intro hd
      have hunit : IsUnit (C cD⁻¹) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hcD0))
      exact (hSG_prop P hP).1.not_isUnit (isUnit_of_dvd_unit hd hunit)
    have h4 : ¬ P ∣ H := (Finset.mem_filter.mp hP).2.2.2
    dsimp only [aP]
    intro hd
    rcases hPprime.dvd_or_dvd hd with h123 | h4'
    · rcases hPprime.dvd_or_dvd h123 with h12 | h3'
      · rcases hPprime.dvd_or_dvd h12 with h1' | h2'
        · exact h1 h1'
        · exact h2 h2'
      · exact h3 h3'
    · exact h4 h4'
  let Wbad : Fin m → K[X] → K[X] := fun i y =>
    (sqrtMod (A i) * D - y) * modInv (A i * Dbad) (y ^ 2 + X * D ^ 2)
  let Zbad : K[X] → K[X] := fun y =>
    C cD⁻¹ * ∑ i : Fin m, h i * Q i * Wbad i y
  let φbad : K[X] → ℝ := fun y =>
    if IsCoprime y Dbad ∧ IsCoprime Astar (y ^ 2 + X * D ^ 2) then
      (psi (resInf Jbad (sG * Zbad y)) : ℝ)
    else 0
  have hφbad_le : ∀ y : K[X], |φbad y| ≤ 1 := by
    intro y
    dsimp only [φbad]
    split_ifs
    · rcases psi_eq_one_or_neg_one (resInf Jbad (sG * Zbad y)) with h1 | h1 <;> simp [h1]
    · simp
  let φext : K[X] → ℝ := fun x =>
    (if IsCoprime (x % G) G then
      ∏ P ∈ SG, (psi (resInf P (aP P * modInv P (x % G))) : ℝ) else 0) *
    φbad (x % Jbad)
  have hφext_per : ∀ x : K[X], φext (x % J) = φext x := by
    intro x
    have hmodG : (x % J) % G = x % G := by
      refine dvd_sub_iff_mod_eq.mp ?_
      have hJsub : J ∣ (x % J - x) := by
        refine ⟨-(x / J), ?_⟩
        have h := EuclideanDomain.div_add_mod x J
        linear_combination h
      exact (dvd_mul_right G Jbad).trans hJsub
    have hmodJbad : (x % J) % Jbad = x % Jbad := by
      refine dvd_sub_iff_mod_eq.mp ?_
      have hJsub : J ∣ (x % J - x) := by
        refine ⟨-(x / J), ?_⟩
        have h := EuclideanDomain.div_add_mod x J
        linear_combination h
      exact (dvd_mul_left Jbad G).trans hJsub
    simp only [φext, hmodG, hmodJbad]
  -- Key agreement on `Cpoly ∈ coordCBox K b`: `∏ i, corrFactor (A i) (h i) (Cpoly ^ 2 + X * D ^ 2) = φext Cpoly`
  have hagree : ∀ Cpoly ∈ coordCBox K b,
      ∏ i : Fin m, (corrFactor (A i) (h i) (Cpoly ^ 2 + X * D ^ 2) : ℝ) = φext Cpoly := by
    intro Cpoly hCbox
    set B : K[X] := Cpoly ^ 2 + X * D ^ 2
    have hBmem : B ∈ CP20.Divisor.monics K b := char2_decomp_mem_monics hCbox hDbox
    obtain ⟨hBmon, hBdeg⟩ := CP20.Divisor.mem_monics.mp hBmem
    have hm0 : m ≠ 0 := by rintro rfl; exact hH (by simp [H])
    have hsupp_iff :
        (∀ i : Fin m, Squarefree (A i * B)) ↔
          IsCoprime (Cpoly % G) G ∧
          (IsCoprime (Cpoly % Jbad) Dbad ∧ IsCoprime Astar ((Cpoly % Jbad) ^ 2 + X * D ^ 2)) :=
      fixed_D_support_iff hm0 hAmon hAsq hD0 hDbox hCbox hD₀mon hD₀_assoc hGmon hDbadMon
        hAstarMon rfl hD₀_fac rfl
    by_cases hsupp : ∀ i : Fin m, Squarefree (A i * B)
    · have hsupp_rhs := hsupp_iff.mp hsupp
      have hcopCD : IsCoprime Cpoly D := by
        have hBsq : Squarefree B := by
          have hm0 : m ≠ 0 := by rintro rfl; exact hH (by simp [H])
          let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
          exact ((squarefree_mul_iff_of_squarefree_left (hAmon i0).ne_zero hBmon.ne_zero (hAsq i0)).mp (hsupp i0)).1
        exact (squarefree_char2_decomp_iff Cpoly D hBmon.ne_zero).mp hBsq
      -- For each `i`, apply `exists_reciprocal_quotient`
      have hW_ex : ∀ i : Fin m, ∃ W : K[X],
          sqrtMod (A i * B) * D - Cpoly = B * W ∧
          (A i * D) ∣ (B * W - (sqrtMod (A i) * D - Cpoly)) ∧
          D ∣ (Cpoly * W - 1) ∧
          resInf (A i * B) (h i * sqrtMod (A i * B)) = resInf J (C cD⁻¹ * (h i * Q i * W)) := by
        intro i
        have hden_eq : A i * D * Q i = C cD * J := by
          rw [hD_eq, hJ_eq]
          calc
            A i * (C cD * D₀) * Q i = C cD * (D₀ * (A i * Q i)) := by ring
            _ = C cD * (D₀ * Astar) := by rw [hAQ i]
        exact exists_reciprocal_quotient (hAmon i) (hAsq i) (hh i) hD hCbox hgap hcD0 hAstarMon
          hJmon (hAQ i) hden_eq (hsupp i)
      let W : Fin m → K[X] := fun i => (hW_ex i).choose
      have hW_spec : ∀ i : Fin m,
          sqrtMod (A i * B) * D - Cpoly = B * W i ∧
          (A i * D) ∣ (B * W i - (sqrtMod (A i) * D - Cpoly)) ∧
          D ∣ (Cpoly * W i - 1) ∧
          resInf (A i * B) (h i * sqrtMod (A i * B)) = resInf J (C cD⁻¹ * (h i * Q i * W i)) :=
        fun i => (hW_ex i).choose_spec
      set ZC : K[X] := C cD⁻¹ * ∑ i : Fin m, h i * Q i * W i
      -- Combine the product of characters into `psi (resInf J ZC)`
      have hprod_eq : ∏ i : Fin m, (corrFactor (A i) (h i) B : ℝ) = (psi (resInf J ZC) : ℝ) := by
        have h1 : ∏ i : Fin m, (corrFactor (A i) (h i) B : ℝ) =
            ∏ i : Fin m, (psi (resInf J (C cD⁻¹ * (h i * Q i * W i))) : ℝ) := by
          refine Finset.prod_congr rfl fun i _ => ?_
          rw [corrFactor, ite_eq_left (hsupp i), (hW_spec i).2.2.2]
        rw [h1, ← Int.cast_prod]
        congr 1
        have hpsi_sum : ∀ s : Finset (Fin m),
            ∏ i ∈ s, psi (resInf J (C cD⁻¹ * (h i * Q i * W i))) =
              psi (resInf J (∑ i ∈ s, C cD⁻¹ * (h i * Q i * W i))) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi, resInf_add hJmon.ne_zero, psi_add, ih]
        rw [hpsi_sum Finset.univ, ← Finset.mul_sum]
      -- Split `resInf J ZC` via `J = G * Jbad` (`sG * G + tG * Jbad = 1`)
      have hsplit_J : resInf J ZC = resInf G (tG * ZC) + resInf Jbad (sG * ZC) := by
        have hnum : ZC = (tG * ZC) * Jbad + (sG * ZC) * G := by
          calc
            ZC = ZC * 1 := (mul_one _).symm
            _ = ZC * (sG * G + tG * Jbad) := by rw [hbezGJ]
            _ = (tG * ZC) * Jbad + (sG * ZC) * G := by ring
        conv_lhs => rw [hnum]
        exact resInf_mul_add_eq hGmon.ne_zero hJbadMon.ne_zero (tG * ZC) (sG * ZC)
      -- Evaluate `resInf G (tG * ZC)` at each good prime `P ∈ SG`
      have hG_part :
          (psi (resInf G (tG * ZC)) : ℝ) =
            ∏ P ∈ SG, (psi (resInf P (aP P * modInv P (Cpoly % G))) : ℝ) := by
        change (psi (resInf (CP20.Divisor.block SG) (tG * ZC)) : ℝ) = _
        rw [resInf_block_partial_fraction SG hSG_prop (tG * ZC)]
        have hpsi_fin : ∀ T : Finset K[X], ∀ f : K[X] → K,
            psi (∑ P ∈ T, f P) = ∏ P ∈ T, psi (f P) := by
          intro T f
          induction T using Finset.induction_on with
          | empty => simp
          | @insert P T' hP ih => rw [Finset.sum_insert hP, Finset.prod_insert hP, psi_add, ih]
        rw [hpsi_fin, Int.cast_prod]
        refine Finset.prod_congr rfl fun P hP => ?_
        congr 2
        refine resInf_congr_of_dvd_sub ?_
        have hPG : P ∣ G := Finset.dvd_prod_of_mem _ hP
        have hPD : P ∣ D := (hPG.trans hGdvdD₀).trans hD₀_assoc.symm.dvd
        have hP_W : ∀ i : Fin m, P ∣ (W i - modInv P (Cpoly % G)) := by
          intro i
          have hP_CW : P ∣ (Cpoly * W i - 1) := hPD.trans (hW_spec i).2.2.1
          have hP_Cmod : P ∣ (Cpoly - Cpoly % G) := hPG.trans (by
            refine ⟨Cpoly / G, ?_⟩; have h := EuclideanDomain.div_add_mod Cpoly G; linear_combination -h)
          have hcopP : IsCoprime P (Cpoly % G) := by
            obtain ⟨a, b, hab⟩ := hsupp_rhs.1
            obtain ⟨c, hc⟩ := hPG
            exact ⟨b * c, a, by linear_combination hab - b * hc⟩
          have hP_inv : P ∣ ((Cpoly % G) * modInv P (Cpoly % G) - 1) := dvd_mul_modInv_sub_one hcopP
          have hP_mul : P ∣ ((Cpoly % G) * (W i - modInv P (Cpoly % G))) := by
            have hid : (Cpoly % G) * (W i - modInv P (Cpoly % G)) =
                (Cpoly * W i - 1) - ((Cpoly % G) * modInv P (Cpoly % G) - 1) - (Cpoly - Cpoly % G) * W i := by ring
            rw [hid]
            exact dvd_sub (dvd_sub hP_CW hP_inv) (dvd_mul_of_dvd_left hP_Cmod _)
          exact hcopP.dvd_of_dvd_mul_left hP_mul
        have hP_Z : P ∣ (ZC - C cD⁻¹ * H * modInv P (Cpoly % G)) := by
          have hid : ZC - C cD⁻¹ * H * modInv P (Cpoly % G) =
              C cD⁻¹ * ∑ i : Fin m, h i * Q i * (W i - modInv P (Cpoly % G)) := by
            dsimp only [ZC, H]
            rw [mul_assoc, ← mul_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hid]
          exact dvd_mul_of_dvd_right (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hP_W i) _) _
        have hhid : modInv P (CP20.Divisor.block (SG.erase P)) * (tG * ZC) -
            aP P * modInv P (Cpoly % G) =
            modInv P (CP20.Divisor.block (SG.erase P)) * tG *
              (ZC - C cD⁻¹ * H * modInv P (Cpoly % G)) := by
          dsimp only [aP]; ring
        rw [hhid]
        exact dvd_mul_of_dvd_right hP_Z _
      -- Evaluate `resInf Jbad (sG * ZC) = resInf Jbad (sG * Zbad (Cpoly % Jbad))`
      have hJbad_part : resInf Jbad (sG * ZC) = resInf Jbad (sG * Zbad (Cpoly % Jbad)) := by
        refine resInf_congr_of_dvd_sub ?_
        rw [← mul_sub]
        refine dvd_mul_of_dvd_right ?_ sG
        have hid : ZC - Zbad (Cpoly % Jbad) =
            C cD⁻¹ * ∑ i : Fin m, h i * (Q i * (W i - Wbad i (Cpoly % Jbad))) := by
          dsimp only [ZC, Zbad]
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hid]
        refine dvd_mul_of_dvd_right (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ (h i)) _
        have hJbad_fac : Jbad = (A i * Dbad) * Q i := by
          dsimp only [Jbad]; rw [← hAQ i]; ring
        have hDbad_D : Dbad ∣ D :=
          ((dvd_mul_left Dbad G).trans (hD₀_fac ▸ dvd_rfl)).trans hD₀_assoc.symm.dvd
        have hAiDbad_dvd_Jbad : A i * Dbad ∣ Jbad := by
          rw [hJbad_fac]; exact dvd_mul_right (A i * Dbad) (Q i)
        have hAiDbad_dvd_AiD : A i * Dbad ∣ A i * D := mul_dvd_mul_left (A i) hDbad_D
        have hcop_Ai_Bmod : IsCoprime (A i) ((Cpoly % Jbad) ^ 2 + X * D ^ 2) := by
          have hcopA : IsCoprime (lcmBlock A) ((Cpoly % Jbad) ^ 2 + X * D ^ 2) := hsupp_rhs.2.2
          exact (isCoprime_lcmBlock_iff hAmon hAsq ((Cpoly % Jbad) ^ 2 + X * D ^ 2)).mp hcopA i
        have hstep : (A i * Dbad) ∣ (W i - Wbad i (Cpoly % Jbad)) := by
          dsimp only [Wbad]
          exact dvd_W_sub_Wbad hDbadMon hAiDbad_dvd_Jbad hAiDbad_dvd_AiD hDbad_D
            hsupp_rhs.2.1 hcop_Ai_Bmod (hW_spec i).2.1
        exact (show Jbad ∣ Q i * (A i * Dbad) by rw [hJbad_fac, mul_comm]).trans
          (mul_dvd_mul_left (Q i) hstep)
      -- Combine everything!
      rw [hprod_eq, hsplit_J, psi_add, Int.cast_mul, hG_part, hJbad_part]
      dsimp only [φext, φbad]
      rw [ite_eq_left hsupp_rhs.1, ite_eq_left hsupp_rhs.2]
    · -- Off the support: both sides vanish
      have hnot_rhs : ¬ (IsCoprime (Cpoly % G) G ∧
          (IsCoprime (Cpoly % Jbad) Dbad ∧ IsCoprime Astar ((Cpoly % Jbad) ^ 2 + X * D ^ 2))) :=
        fun hr => hsupp (hsupp_iff.mpr hr)
      push Not at hsupp
      obtain ⟨i₀, hi₀⟩ := hsupp
      have hlhs0 : ∏ i : Fin m, (corrFactor (A i) (h i) B : ℝ) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        simp [corrFactor, hi₀]
      have hrhs0 : φext Cpoly = 0 := by
        dsimp only [φext, φbad]
        by_cases h1 : IsCoprime (Cpoly % G) G
        · have h2 : ¬ (IsCoprime (Cpoly % Jbad) Dbad ∧ IsCoprime Astar ((Cpoly % Jbad) ^ 2 + X * D ^ 2)) :=
            fun h2 => hnot_rhs ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      rw [hlhs0, hrhs0]
  -- Now average over `C ∈ coordCBox K b = coordCBase K b + lowDegPoly K (coordCDim b)`
  have hsum_eq :
      ∑ C ∈ coordCBox K b, ∏ i : Fin m, (corrFactor (A i) (h i) (C ^ 2 + X * D ^ 2) : ℝ) =
        ∑ g ∈ lowDegPoly K (coordCDim b), φext (coordCBase K b + g) := by
    rw [Finset.sum_congr rfl hagree, coordCBox_eq_image,
      Finset.sum_image (fun _ _ _ _ heq => add_left_cancel heq)]
  rw [hsum_eq]
  have hM_nonneg : 0 ≤ (2 : ℝ) ^ SG.card * (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2) := by
    have : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    positivity
  have hcompl := affine_mod_completion_bound hJmon (coordCBase K b) (coordCDim b) hφext_per hM_nonneg
    (fun ξ _ => fourierCoeffMod_crt_kloosterman_bound hWeil SG hSG_prop hJbadMon hcopGJ aP haP
      hφbad_le (fun x => rfl) ξ)
  -- Bound `J.natDegree - coordCDim b ≤ Astar.natDegree`
  have hcodim : J.natDegree - coordCDim b ≤ Astar.natDegree := by
    have hJdeg : J.natDegree = D.natDegree + Astar.natDegree := by
      rw [hJ_eq, hD₀mon.natDegree_mul hAstarMon, hD₀deg]
    have hDle : D.natDegree ≤ b / 2 := natDegree_le_of_mem_coordDBox hDbox
    have hdim : b / 2 ≤ coordCDim b := half_le_coordCDim b
    omega
  have hq1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  calc
    |(1 / (Fintype.card K : ℝ) ^ coordCDim b) *
        ∑ g ∈ lowDegPoly K (coordCDim b), φext (coordCBase K b + g)|
        ≤ (Fintype.card K : ℝ) ^ (J.natDegree - coordCDim b) *
            ((2 : ℝ) ^ SG.card * (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2)) := hcompl
    _ ≤ (Fintype.card K : ℝ) ^ Astar.natDegree *
            ((2 : ℝ) ^ SG.card * (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 hcodim) hM_nonneg
    _ = (Fintype.card K : ℝ) ^ Astar.natDegree * (2 : ℝ) ^ SG.card *
          (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2) := by ring

/-- Explicit `q`-dependent constant appearing in `CP20-Q4` eqs. (5) and (8),
completely independent of `n, d, r, A_i, h_i, U`. -/
def corrConst (K : Type) [Field K] [Fintype K] : ℝ :=
  3 * (Fintype.card K : ℝ) + (2 : ℝ) ^ (Fintype.card K ^ 20)

theorem corrConst_pos (K : Type) [Field K] [Fintype K] : 0 < corrConst K := by
  unfold corrConst
  have : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
  positivity

/-- **General quantitative correlation bound (arbitrary `m`-tuple, explicit non-asymptotic bound)**:
Under `hWeil : WeilKloostermanAll`, for `t ≤ b / 2`, `d + t < 2 * (b / 2)`, monic squarefree `A i`,
`h i ∈ lowDegPoly K d`, and `H = ∑ i, h i * (Astar / A i) ≠ 0`,
if every good `D ∈ goodDSet K b t` satisfies `GdegMin ≤ (goodMod D Astar H).natDegree`, then
`|(1 / q ^ b) * ∑ B ∈ monics K b, ∏ i, corrFactor (A i) (h i) B|
  ≤ 3 * q ^ (-t) + 2 ^ (q ^ 20) * q ^ (deg Astar - (9 / 20) * GdegMin)`. -/
theorem correlation_bound_general (hWeil : WeilKloostermanAll)
    {m b d t : ℕ} {A h : Fin m → K[X]} {GdegMin : ℝ}
    (hAmon : ∀ i, (A i).Monic) (hAsq : ∀ i, Squarefree (A i))
    (hh : ∀ i, h i ∈ lowDegPoly K d)
    (hH : (∑ i : Fin m, h i * (lcmBlock A / A i)) ≠ 0)
    (ht : t ≤ b / 2) (hgap : d + t < 2 * (b / 2))
    (hGmin : ∀ D ∈ goodDSet K b t,
      GdegMin ≤ ((goodMod D (lcmBlock A) (∑ i : Fin m, h i * (lcmBlock A / A i))).natDegree : ℝ)) :
    |(1 / (Fintype.card K : ℝ) ^ b) *
        ∑ B ∈ CP20.Divisor.monics K b, ∏ i : Fin m, (corrFactor (A i) (h i) B : ℝ)| ≤
      3 * (Fintype.card K : ℝ) ^ (-(t : ℤ)) +
        (2 : ℝ) ^ (Fintype.card K ^ 20) *
          (Fintype.card K : ℝ) ^ (((lcmBlock A).natDegree : ℝ) - (9 / 20 : ℝ) * GdegMin) := by
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hq1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  set Astar := lcmBlock A
  set H := ∑ i : Fin m, h i * (Astar / A i)
  let innerAvg : K[X] → ℝ := fun D =>
    (1 / (Fintype.card K : ℝ) ^ coordCDim b) *
      ∑ C ∈ coordCBox K b, ∏ i : Fin m, (corrFactor (A i) (h i) (C ^ 2 + X * D ^ 2) : ℝ)
  have hrewrite :
      (1 / (Fintype.card K : ℝ) ^ b) *
        ∑ B ∈ CP20.Divisor.monics K b, ∏ i : Fin m, (corrFactor (A i) (h i) B : ℝ) =
      (1 / (Fintype.card K : ℝ) ^ (b / 2)) * ∑ D ∈ coordDBox K b, innerAvg D := by
    rw [sum_monics_eq_sum_coord]
    simp only [innerAvg, ← Finset.mul_sum]
    rw [← mul_assoc, one_div_mul_one_div, ← pow_add, add_comm (b / 2), coordCDim_add_half]
  rw [hrewrite]
  -- Split `coordDBox K b = badDSet K b t ∪ goodDSet K b t`
  have hbad_sub : badDSet K b t ⊆ coordDBox K b := by
    intro D hD
    rcases Finset.mem_union.mp hD with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · exact (Finset.mem_filter.mp h2).1
  have hdisj : Disjoint (badDSet K b t) (goodDSet K b t) := Finset.disjoint_sdiff
  have hunion : badDSet K b t ∪ goodDSet K b t = coordDBox K b :=
    Finset.union_sdiff_of_subset hbad_sub
  rw [← hunion, Finset.sum_union hdisj, mul_add]
  have htri := abs_add_le
    ((1 / (Fintype.card K : ℝ) ^ (b / 2)) * ∑ D ∈ badDSet K b t, innerAvg D)
    ((1 / (Fintype.card K : ℝ) ^ (b / 2)) * ∑ D ∈ goodDSet K b t, innerAvg D)
  refine htri.trans (add_le_add ?_ ?_)
  · -- Bad `D` contribution: `|innerAvg D| ≤ 1`, so average `≤ |badDSet| / q^(b/2) ≤ 3 * q^(-t)`
    have hinner_le1 : ∀ D : K[X], |innerAvg D| ≤ 1 := by
      intro D
      dsimp only [innerAvg]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (by positivity : (0 : ℝ) < (Fintype.card K : ℝ) ^ coordCDim b))]
      calc
        (1 / (Fintype.card K : ℝ) ^ coordCDim b) *
            |∑ C ∈ coordCBox K b, ∏ i : Fin m, (corrFactor (A i) (h i) (C ^ 2 + X * D ^ 2) : ℝ)|
            ≤ (1 / (Fintype.card K : ℝ) ^ coordCDim b) *
                ∑ C ∈ coordCBox K b, |∏ i : Fin m, (corrFactor (A i) (h i) (C ^ 2 + X * D ^ 2) : ℝ)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (Fintype.card K : ℝ) ^ coordCDim b) * ∑ _C ∈ coordCBox K b, (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun C _ => ?_) (by positivity)
              rw [Finset.abs_prod]
              have hprod1 : ∀ s : Finset (Fin m),
                  ∏ i ∈ s, |(corrFactor (A i) (h i) (C ^ 2 + X * D ^ 2) : ℝ)| ≤ 1 := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | @insert i s hi ih =>
                  rw [Finset.prod_insert hi]
                  calc
                    |(corrFactor (A i) (h i) (C ^ 2 + X * D ^ 2) : ℝ)| *
                        ∏ j ∈ s, |(corrFactor (A j) (h j) (C ^ 2 + X * D ^ 2) : ℝ)|
                        ≤ 1 * 1 := mul_le_mul (abs_corrFactor_le_one _ _ _) ih
                            (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
                    _ = 1 := one_mul 1
              exact hprod1 Finset.univ
        _ = 1 := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_coordCBox, Nat.cast_pow,
                one_div_mul_cancel (by positivity)]
    rw [abs_mul, abs_of_pos (one_div_pos.mpr (by positivity : (0 : ℝ) < (Fintype.card K : ℝ) ^ (b / 2)))]
    calc
      (1 / (Fintype.card K : ℝ) ^ (b / 2)) * |∑ D ∈ badDSet K b t, innerAvg D|
          ≤ (1 / (Fintype.card K : ℝ) ^ (b / 2)) * ∑ D ∈ badDSet K b t, |innerAvg D| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (Fintype.card K : ℝ) ^ (b / 2)) * ∑ _D ∈ badDSet K b t, (1 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun D _ => hinner_le1 D) (by positivity)
      _ = ((badDSet K b t).card : ℝ) / ((coordDBox K b).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_coordDBox, Nat.cast_pow, one_div_mul_eq_div]
      _ ≤ 3 * (Fintype.card K : ℝ) ^ (-(t : ℤ)) := badDSet_ratio_le ht
  · -- Good `D` contribution: uniform bound per good `D` via `fixed_D_correlation_bound` + `two_pow_omega_bound`
    set Bgood : ℝ :=
      (2 : ℝ) ^ (Fintype.card K ^ 20) *
        (Fintype.card K : ℝ) ^ ((Astar.natDegree : ℝ) - (9 / 20 : ℝ) * GdegMin)
    have hBgood_nonneg : 0 ≤ Bgood := by positivity
    have hgood_term : ∀ D ∈ goodDSet K b t, |innerAvg D| ≤ Bgood := by
      intro D hD
      obtain ⟨_, hD0, _, _⟩ := mem_goodDSet_iff.mp hD
      have hfix := fixed_D_correlation_bound hWeil hAmon hAsq hh hD hH hgap
      set SG := goodPrimes D Astar H
      set G := goodMod D Astar H
      have hSG_prop : ∀ P ∈ SG, Irreducible P ∧ P.Monic := fun P hP => by
        obtain ⟨hPi, hPm, _⟩ := (CP20.Divisor.mem_primes hD0).mp (Finset.mem_filter.mp hP).1
        exact ⟨hPi, hPm⟩
      have hom := two_pow_omega_bound SG hSG_prop
      have hGge : GdegMin ≤ (G.natDegree : ℝ) := hGmin D hD
      have hexp_le : (Astar.natDegree : ℝ) + ((G.natDegree : ℝ) / 20) + (-(G.natDegree : ℝ) / 2) ≤
          (Astar.natDegree : ℝ) - (9 / 20 : ℝ) * GdegMin := by linarith
      calc
        |innerAvg D|
            ≤ (Fintype.card K : ℝ) ^ Astar.natDegree * (2 : ℝ) ^ SG.card *
                (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2) := hfix
        _ ≤ (Fintype.card K : ℝ) ^ Astar.natDegree *
              ((2 : ℝ) ^ (Fintype.card K ^ 20) * (Fintype.card K : ℝ) ^ ((G.natDegree : ℝ) / 20)) *
              (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hom (by positivity)
        _ = (2 : ℝ) ^ (Fintype.card K ^ 20) *
              ((Fintype.card K : ℝ) ^ (Astar.natDegree : ℝ) *
                (Fintype.card K : ℝ) ^ ((G.natDegree : ℝ) / 20) *
                (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2)) := by
            rw [Real.rpow_natCast]; ring
        _ = (2 : ℝ) ^ (Fintype.card K ^ 20) *
              (Fintype.card K : ℝ) ^
                ((Astar.natDegree : ℝ) + ((G.natDegree : ℝ) / 20) + (-(G.natDegree : ℝ) / 2)) := by
            rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
        _ ≤ Bgood := by
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hq1 hexp_le) (by positivity)
    rw [abs_mul, abs_of_pos (one_div_pos.mpr (by positivity : (0 : ℝ) < (Fintype.card K : ℝ) ^ (b / 2)))]
    calc
      (1 / (Fintype.card K : ℝ) ^ (b / 2)) * |∑ D ∈ goodDSet K b t, innerAvg D|
          ≤ (1 / (Fintype.card K : ℝ) ^ (b / 2)) * ∑ D ∈ goodDSet K b t, |innerAvg D| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (1 / (Fintype.card K : ℝ) ^ (b / 2)) * ∑ _D ∈ goodDSet K b t, Bgood :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hgood_term) (by positivity)
      _ = ((goodDSet K b t).card : ℝ) / (Fintype.card K : ℝ) ^ (b / 2) * Bgood := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * Bgood := by
            refine mul_le_mul_of_nonneg_right ?_ hBgood_nonneg
            have hle : (goodDSet K b t).card ≤ (coordDBox K b).card :=
              Finset.card_le_card Finset.sdiff_subset
            rw [card_coordDBox] at hle
            rw [div_le_one (by positivity)]
            exact_mod_cast hle
      _ = Bgood := one_mul _

omit [CharP K 2] in
/-- Helper converting the explicit bound from `correlation_bound_general` to `corrConst K * q ^ (-n / 100)`
under `CP20-Q4` parameters. -/
private theorem correlation_bound_q4_numeric {n : ℕ} {AstarDeg : ℕ}
    (_hn : 1000 ≤ n) (hAstar : AstarDeg ≤ 2 * (n / 1000)) :
    3 * (Fintype.card K : ℝ) ^ (-((n / 50 : ℕ) : ℤ)) +
      (2 : ℝ) ^ (Fintype.card K ^ 20) *
        (Fintype.card K : ℝ) ^ ((AstarDeg : ℝ) - (9 / 20 : ℝ) * ((0.40 : ℝ) * (n : ℝ))) ≤
      corrConst K * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100) := by
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hq1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  -- First term: `q ^ (-(n / 50)) ≤ q * q ^ (-n / 100)`
  have hterm1 : (Fintype.card K : ℝ) ^ (-((n / 50 : ℕ) : ℤ)) ≤
      (Fintype.card K : ℝ) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100) := by
    have hdiv : n ≤ 50 * (n / 50) + 49 := by
      have := Nat.div_add_mod n 50
      have := Nat.mod_lt n (by decide : 0 < 50)
      omega
    have hdiv_r : (n : ℝ) ≤ 50 * ((n / 50 : ℕ) : ℝ) + 49 := by exact_mod_cast hdiv
    have hexp : -((n / 50 : ℕ) : ℝ) ≤ 1 + (-(n : ℝ) / 100) := by linarith
    calc
      (Fintype.card K : ℝ) ^ (-((n / 50 : ℕ) : ℤ))
          = (Fintype.card K : ℝ) ^ (-((n / 50 : ℕ) : ℝ)) := by
            rw [← Real.rpow_intCast]; norm_cast
      _ ≤ (Fintype.card K : ℝ) ^ (1 + (-(n : ℝ) / 100)) :=
            Real.rpow_le_rpow_of_exponent_le hq1 hexp
      _ = (Fintype.card K : ℝ) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100) := by
            rw [Real.rpow_add hqpos, Real.rpow_one]
  -- Second term: `AstarDeg - (9 / 20) * (0.40 * n) ≤ -n / 100`
  have hterm2 : (Fintype.card K : ℝ) ^ ((AstarDeg : ℝ) - (9 / 20 : ℝ) * ((0.40 : ℝ) * (n : ℝ))) ≤
      (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100) := by
    have hA_nat : 1000 * AstarDeg ≤ 2 * n := by
      have := Nat.mul_div_le n 1000
      omega
    have hA_r : 1000 * (AstarDeg : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hA_nat
    have hexp : (AstarDeg : ℝ) - (9 / 20 : ℝ) * ((0.40 : ℝ) * (n : ℝ)) ≤ -(n : ℝ) / 100 := by
      linarith
    exact Real.rpow_le_rpow_of_exponent_le hq1 hexp
  unfold corrConst
  calc
    3 * (Fintype.card K : ℝ) ^ (-((n / 50 : ℕ) : ℤ)) +
        (2 : ℝ) ^ (Fintype.card K ^ 20) *
          (Fintype.card K : ℝ) ^ ((AstarDeg : ℝ) - (9 / 20 : ℝ) * ((0.40 : ℝ) * (n : ℝ)))
        ≤ 3 * ((Fintype.card K : ℝ) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100)) +
          (2 : ℝ) ^ (Fintype.card K ^ 20) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100) :=
          add_le_add (mul_le_mul_of_nonneg_left hterm1 (by norm_num))
            (mul_le_mul_of_nonneg_left hterm2 (by positivity))
    _ = (3 * (Fintype.card K : ℝ) + (2 : ℝ) ^ (Fintype.card K ^ 20)) *
          (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100) := by ring

/-- **`CP20-Q4` Eq. (5) — Two-factor correlation bound (`correlation_bound_eq5`)**:
For any `n ≥ 1000`, `1 ≤ d ≤ n / 10^6`, `r ≤ n / 1000`, `b = n + d - r`,
monic squarefree `A₁, A₂` of degree `r`, and `h₁, h₂ ∈ lowDegPoly K d` with
`h₁ * A₂ + h₂ * A₁ ≠ 0` (equivalently `h₁ / A₁ + h₂ / A₂ ≠ 0`),
under `hWeil : WeilKloostermanAll`:
`|(1 / q ^ b) * ∑ B ∈ monics K b, f_{A₁, h₁}(B) * f_{A₂, h₂}(B)| ≤ corrConst K * q ^ (-n / 100)`. -/
theorem correlation_bound_eq5 (hWeil : WeilKloostermanAll)
    {n d r : ℕ} {A₁ A₂ h₁ h₂ : K[X]}
    (hn : 1000 ≤ n) (hd : d ≤ n / 1000000) (hr : r ≤ n / 1000)
    (hA₁mon : A₁.Monic) (hA₂mon : A₂.Monic)
    (hA₁sq : Squarefree A₁) (hA₂sq : Squarefree A₂)
    (hA₁deg : A₁.natDegree = r) (hA₂deg : A₂.natDegree = r)
    (hh₁ : h₁ ∈ lowDegPoly K d) (hh₂ : h₂ ∈ lowDegPoly K d)
    (hne : h₁ * A₂ + h₂ * A₁ ≠ 0) :
    |(1 / (Fintype.card K : ℝ) ^ (n + d - r)) *
        ∑ B ∈ CP20.Divisor.monics K (n + d - r),
          (corrFactor A₁ h₁ B : ℝ) * (corrFactor A₂ h₂ B : ℝ)| ≤
      corrConst K * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100) := by
  let A : Fin 2 → K[X] := ![A₁, A₂]
  let h : Fin 2 → K[X] := ![h₁, h₂]
  have hAmon : ∀ i : Fin 2, (A i).Monic := fun i => by fin_cases i <;> assumption
  have hAsq : ∀ i : Fin 2, Squarefree (A i) := fun i => by fin_cases i <;> assumption
  have hh : ∀ i : Fin 2, h i ∈ lowDegPoly K d := fun i => by fin_cases i <;> assumption
  set Astar := lcmBlock A
  have hAstarMon : Astar.Monic := lcmBlock_monic hAmon
  have hAstarDeg : Astar.natDegree ≤ 2 * r := by
    have hle := lcmBlock_natDegree_le hAmon hAsq
    rw [Fin.sum_univ_two] at hle
    have h0 : (A 0).natDegree = r := hA₁deg
    have h1 : (A 1).natDegree = r := hA₂deg
    rw [h0, h1] at hle
    change (lcmBlock A).natDegree ≤ 2 * r
    omega
  set H := ∑ i : Fin 2, h i * (Astar / A i)
  have hH_rel : H * (A₁ * A₂) = Astar * (h₁ * A₂ + h₂ * A₁) := by
    have h0 : A₁ * (Astar / A₁) = Astar :=
      EuclideanDomain.mul_div_cancel' hA₁mon.ne_zero (dvd_lcmBlock hAmon hAsq 0)
    have h1 : A₂ * (Astar / A₂) = Astar :=
      EuclideanDomain.mul_div_cancel' hA₂mon.ne_zero (dvd_lcmBlock hAmon hAsq 1)
    dsimp only [H]
    rw [Fin.sum_univ_two]
    simp only [A, h, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      (h₁ * (Astar / A₁) + h₂ * (Astar / A₂)) * (A₁ * A₂)
          = h₁ * (A₁ * (Astar / A₁)) * A₂ + h₂ * (A₂ * (Astar / A₂)) * A₁ := by ring
      _ = h₁ * Astar * A₂ + h₂ * Astar * A₁ := by rw [h0, h1]
      _ = Astar * (h₁ * A₂ + h₂ * A₁) := by ring
  have hH0 : H ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hH_rel
    exact mul_ne_zero hAstarMon.ne_zero hne hH_rel.symm
  have hHDeg : H.natDegree ≤ d + 2 * r := by
    have hterm_le : ∀ i : Fin 2, (h i * (Astar / A i)).natDegree ≤ d + 2 * r := by
      intro i
      by_cases hi0 : h i = 0
      · simp [hi0]
      · have hhi : (h i).natDegree < d :=
          (natDegree_lt_iff_degree_lt hi0).mpr (mem_lowDegPoly.mp (hh i))
        have hQle : (Astar / A i).natDegree ≤ Astar.natDegree := by
          have hdvd : (Astar / A i) ∣ Astar :=
            ⟨A i, by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' (hAmon i).ne_zero
              (dvd_lcmBlock hAmon hAsq i)).symm⟩
          exact natDegree_le_of_dvd hdvd hAstarMon.ne_zero
        calc
          (h i * (Astar / A i)).natDegree ≤ (h i).natDegree + (Astar / A i).natDegree :=
            natDegree_mul_le
          _ ≤ d + 2 * r := by omega
    dsimp only [H]
    rw [Fin.sum_univ_two]
    exact (natDegree_add_le _ _).trans (max_le (hterm_le 0) (hterm_le 1))
  have hd_mul : d * 1000000 ≤ n := Nat.mul_le_of_le_div 1000000 d n hd
  have hr_mul : r * 1000 ≤ n := Nat.mul_le_of_le_div 1000 r n hr
  have ht_mul : 50 * (n / 50) ≤ n := Nat.mul_div_le n 50
  have hu_mul : n + d - r - 1 ≤ 2 * ((n + d - r) / 2) := by
    have := Nat.div_add_mod (n + d - r) 2
    have := Nat.mod_lt (n + d - r) (by decide : 0 < 2)
    omega
  have ht : n / 50 ≤ (n + d - r) / 2 := by omega
  have hgap : d + n / 50 < 2 * ((n + d - r) / 2) := by omega
  have hGmin : ∀ D ∈ goodDSet K (n + d - r) (n / 50),
      (0.40 : ℝ) * (n : ℝ) ≤ ((goodMod D Astar H).natDegree : ℝ) :=
    fun D hD => goodMod_degree_ge_point_four hn hd hr hD hAstarMon.ne_zero hH0 hAstarDeg hHDeg
  have hgen := correlation_bound_general hWeil hAmon hAsq hh hH0 ht hgap hGmin
  have hprod_simp :
      (∑ B ∈ CP20.Divisor.monics K (n + d - r),
          ∏ i : Fin 2, (corrFactor (A i) (h i) B : ℝ)) =
        ∑ B ∈ CP20.Divisor.monics K (n + d - r),
          (corrFactor A₁ h₁ B : ℝ) * (corrFactor A₂ h₂ B : ℝ) := by
    refine Finset.sum_congr rfl fun B _ => ?_
    simp [A, h, Fin.prod_univ_two]
  rw [hprod_simp] at hgen
  exact hgen.trans (correlation_bound_q4_numeric hn (hAstarDeg.trans (Nat.mul_le_mul_left 2 hr)))

/-- **`CP20-Q4` Eq. (5) — Single-factor correlation bound (`correlation_bound_eq5_single`)**:
For any `n ≥ 1000`, `1 ≤ d ≤ n / 10^6`, `r ≤ n / 1000`, `b = n + d - r`,
monic squarefree `A` of degree `r`, and nonzero `h ∈ lowDegPoly K d`,
under `hWeil : WeilKloostermanAll`:
`|(1 / q ^ b) * ∑ B ∈ monics K b, f_{A, h}(B)| ≤ corrConst K * q ^ (-n / 100)`. -/
theorem correlation_bound_eq5_single (hWeil : WeilKloostermanAll)
    {n d r : ℕ} {A h : K[X]}
    (hn : 1000 ≤ n) (hd : d ≤ n / 1000000) (hr : r ≤ n / 1000)
    (hAmon : A.Monic) (hAsq : Squarefree A) (hAdeg : A.natDegree = r)
    (hh : h ∈ lowDegPoly K d) (hh0 : h ≠ 0) :
    |(1 / (Fintype.card K : ℝ) ^ (n + d - r)) *
        ∑ B ∈ CP20.Divisor.monics K (n + d - r), (corrFactor A h B : ℝ)| ≤
      corrConst K * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100) := by
  let At : Fin 1 → K[X] := fun _ => A
  let ht' : Fin 1 → K[X] := fun _ => h
  have hAmon' : ∀ i : Fin 1, (At i).Monic := fun _ => hAmon
  have hAsq' : ∀ i : Fin 1, Squarefree (At i) := fun _ => hAsq
  have hh' : ∀ i : Fin 1, ht' i ∈ lowDegPoly K d := fun _ => hh
  have hAstar_eq : lcmBlock At = A := by
    dsimp only [lcmBlock, At]
    have hbi : (Finset.univ.biUnion fun _ : Fin 1 => CP20.Divisor.primes A) =
        CP20.Divisor.primes A := by
      ext P; simp
    rw [hbi, CP20.Divisor.squarefree_block hAmon hAsq]
  have hH_eq : (∑ i : Fin 1, ht' i * (lcmBlock At / At i)) = h := by
    rw [Fin.sum_univ_one]
    dsimp only [At, ht']
    rw [hAstar_eq, EuclideanDomain.div_self hAmon.ne_zero, mul_one]
  have hH0 : (∑ i : Fin 1, ht' i * (lcmBlock At / At i)) ≠ 0 := by rwa [hH_eq]
  have hAstarDeg : (lcmBlock At).natDegree ≤ 2 * r := by rw [hAstar_eq, hAdeg]; omega
  have hHDeg : (∑ i : Fin 1, ht' i * (lcmBlock At / At i)).natDegree ≤ d + 2 * r := by
    rw [hH_eq]
    have hlt : h.natDegree < d := (natDegree_lt_iff_degree_lt hh0).mpr (mem_lowDegPoly.mp hh)
    omega
  have hd_mul : d * 1000000 ≤ n := Nat.mul_le_of_le_div 1000000 d n hd
  have hr_mul : r * 1000 ≤ n := Nat.mul_le_of_le_div 1000 r n hr
  have ht_mul : 50 * (n / 50) ≤ n := Nat.mul_div_le n 50
  have hu_mul : n + d - r - 1 ≤ 2 * ((n + d - r) / 2) := by
    have := Nat.div_add_mod (n + d - r) 2
    have := Nat.mod_lt (n + d - r) (by decide : 0 < 2)
    omega
  have ht : n / 50 ≤ (n + d - r) / 2 := by omega
  have hgap : d + n / 50 < 2 * ((n + d - r) / 2) := by omega
  have hGmin : ∀ D ∈ goodDSet K (n + d - r) (n / 50),
      (0.40 : ℝ) * (n : ℝ) ≤
        ((goodMod D (lcmBlock At) (∑ i : Fin 1, ht' i * (lcmBlock At / At i))).natDegree : ℝ) :=
    fun D hD => goodMod_degree_ge_point_four hn hd hr hD (lcmBlock_monic hAmon').ne_zero hH0
      hAstarDeg hHDeg
  have hgen := correlation_bound_general hWeil hAmon' hAsq' hh' hH0 ht hgap hGmin
  have hprod_simp :
      (∑ B ∈ CP20.Divisor.monics K (n + d - r),
          ∏ i : Fin 1, (corrFactor (At i) (ht' i) B : ℝ)) =
        ∑ B ∈ CP20.Divisor.monics K (n + d - r), (corrFactor A h B : ℝ) := by
    refine Finset.sum_congr rfl fun B _ => ?_
    simp [At, ht']
  rw [hprod_simp] at hgen
  exact hgen.trans (correlation_bound_q4_numeric hn (hAstarDeg.trans (Nat.mul_le_mul_left 2 hr)))

/-- **`CP20-Q4` Eq. (8) — Uniform single-factor root error bound (`uniform_root_error_eq8`)**:
For any `n ≥ 1000`, `1 ≤ d ≤ n / 10^6`, `γ : K`, and any monic squarefree `U ∈ K[X]`
of degree `r = U.natDegree ≤ n / 1000`, uniform sampling of `L ∈ monics K (n + d)` satisfies,
under `hWeil : WeilKloostermanAll`:
`|(1 / q ^ (n + d)) * ∑ L ∈ monics K (n + d), 1_{U ∣ L ∧ Squarefree L} * (q ^ d * I(L) - 1)|
  ≤ corrConst K * |U|⁻¹ * q ^ (d - n / 100)`,
where `|U| = q ^ U.natDegree`. -/
theorem uniform_root_error_eq8 (hWeil : WeilKloostermanAll)
    {n d : ℕ} {γ : K} {U : K[X]}
    (hn : 1000 ≤ n) (hd1 : 1 ≤ d) (hd : d ≤ n / 1000000)
    (hUmon : U.Monic) (hUsq : Squarefree U) (hUdeg : U.natDegree ≤ n / 1000) :
    |(1 / (Fintype.card K : ℝ) ^ (n + d)) *
        ∑ L ∈ CP20.Divisor.monics K (n + d),
          (if U ∣ L ∧ Squarefree L then
            ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1)
          else 0)| ≤
      corrConst K * (Fintype.card K : ℝ) ^ (-(U.natDegree : ℤ)) *
        (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 100) := by
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  set r := U.natDegree
  set b := n + d - r
  have hr_le : r ≤ n + d := by
    have := Nat.mul_le_of_le_div 1000 r n hUdeg
    omega
  have hrb : r + b = n + d := by omega
  -- Step 1: Restrict `L ∈ monics K (n + d)` with `U ∣ L` to `L = U * B`, `B ∈ monics K b`
  have hsum_L_eq_B :
      ∑ L ∈ CP20.Divisor.monics K (n + d),
        (if U ∣ L ∧ Squarefree L then
          ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1) else 0) =
      ∑ B ∈ CP20.Divisor.monics K b,
        (if Squarefree (U * B) then
          ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n (U * B) : ℝ) - 1) else 0) := by
    have hite : ∀ L : K[X],
        (if U ∣ L ∧ Squarefree L then
          ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1) else 0) =
        (if U ∣ L then
          (if Squarefree L then ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1) else 0)
        else 0) := by
      intro L
      by_cases h1 : U ∣ L <;> by_cases h2 : Squarefree L <;> simp [h1, h2]
    simp_rw [hite]
    rw [← Finset.sum_filter (p := fun L => U ∣ L)]
    have hfilt : (CP20.Divisor.monics K (n + d)).filter (fun L => U ∣ L) =
        (CP20.Divisor.monics K b).image (fun B => U * B) := by
      ext L
      rw [Finset.mem_filter, CP20.Divisor.mem_monics, Finset.mem_image]
      constructor
      · rintro ⟨⟨hLmon, hLdeg⟩, B, rfl⟩
        have hBmon : B.Monic := hUmon.of_mul_monic_left hLmon
        rw [hUmon.natDegree_mul hBmon] at hLdeg
        exact ⟨B, CP20.Divisor.mem_monics.mpr ⟨hBmon, by omega⟩, rfl⟩
      · rintro ⟨B, hB, rfl⟩
        obtain ⟨hBmon, hBdeg⟩ := CP20.Divisor.mem_monics.mp hB
        exact ⟨⟨hUmon.mul hBmon, by rw [hUmon.natDegree_mul hBmon, hBdeg]; omega⟩, dvd_mul_right U B⟩
    have hinj : Set.InjOn (fun B => U * B) ↑(CP20.Divisor.monics K b) :=
      fun _ _ _ _ heq => mul_left_cancel₀ hUmon.ne_zero heq
    rw [hfilt, Finset.sum_image hinj]
  -- Step 2: Apply Fourier detector eq. (4) (`fourier_detector_indicatorI`) and remove `h = 0`
  have hdet_B : ∀ B ∈ CP20.Divisor.monics K b,
      (if Squarefree (U * B) then
          ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n (U * B) : ℝ) - 1) else 0) =
      ∑ h ∈ (lowDegPoly K d).erase 0,
        (psi (γ * h.coeff (d - 1)) : ℝ) * (corrFactor U h B : ℝ) := by
    intro B hB
    obtain ⟨hBmon, hBdeg⟩ := CP20.Divisor.mem_monics.mp hB
    by_cases hsq : Squarefree (U * B)
    · rw [ite_eq_left hsq]
      have hUBmon : (U * B).Monic := hUmon.mul hBmon
      have hUBdeg : (U * B).natDegree = n + d := by rw [hUmon.natDegree_mul hBmon, hBdeg]; omega
      have hfour := fourier_detector_indicatorI (γ := γ) hd1 hUBmon hsq hUBdeg
      have hsplit0 := Finset.add_sum_erase (lowDegPoly K d)
        (fun h => psi (γ * h.coeff (d - 1)) * psi (resInf (U * B) (h * sqrtMod (U * B))))
        (zero_mem_lowDegPoly d)
      simp only [coeff_zero, mul_zero, zero_mul, resInf_zero, psi_zero, mul_one] at hsplit0
      have hint : (Fintype.card K : ℤ) ^ d * indicatorI K γ n (U * B) - 1 =
          ∑ h ∈ (lowDegPoly K d).erase 0,
            psi (γ * h.coeff (d - 1)) * psi (resInf (U * B) (h * sqrtMod (U * B))) := by
        linarith
      have hcast : ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n (U * B) : ℝ) - 1) =
          ∑ h ∈ (lowDegPoly K d).erase 0,
            (psi (γ * h.coeff (d - 1)) : ℝ) *
              (psi (resInf (U * B) (h * sqrtMod (U * B))) : ℝ) := by
        have := congrArg (Int.cast : ℤ → ℝ) hint
        push_cast at this
        exact this
      rw [hcast]
      refine Finset.sum_congr rfl fun h _ => ?_
      simp [corrFactor, hsq]
    · rw [ite_eq_right hsq]
      symm
      refine Finset.sum_eq_zero fun h _ => ?_
      simp [corrFactor, hsq]
  -- Step 3: Swap sums and apply `correlation_bound_eq5_single` to each nonzero `h`
  rw [hsum_L_eq_B, Finset.sum_congr rfl hdet_B, Finset.sum_comm]
  have hrew :
      (1 / (Fintype.card K : ℝ) ^ (n + d)) *
        ∑ h ∈ (lowDegPoly K d).erase 0, ∑ B ∈ CP20.Divisor.monics K b,
          (psi (γ * h.coeff (d - 1)) : ℝ) * (corrFactor U h B : ℝ) =
      (Fintype.card K : ℝ) ^ (-(r : ℤ)) *
        ∑ h ∈ (lowDegPoly K d).erase 0,
          (psi (γ * h.coeff (d - 1)) : ℝ) *
            ((1 / (Fintype.card K : ℝ) ^ b) *
              ∑ B ∈ CP20.Divisor.monics K b, (corrFactor U h B : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum, zpow_neg, zpow_natCast]
    have hpow : (Fintype.card K : ℝ) ^ (n + d) =
        (Fintype.card K : ℝ) ^ r * (Fintype.card K : ℝ) ^ b := by
      rw [← pow_add, hrb]
    rw [hpow]
    field_simp [hqpos.ne']
  rw [hrew, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (Fintype.card K : ℝ) ^ (-(r : ℤ)))]
  calc
    (Fintype.card K : ℝ) ^ (-(r : ℤ)) *
        |∑ h ∈ (lowDegPoly K d).erase 0,
          (psi (γ * h.coeff (d - 1)) : ℝ) *
            ((1 / (Fintype.card K : ℝ) ^ b) *
              ∑ B ∈ CP20.Divisor.monics K b, (corrFactor U h B : ℝ))|
        ≤ (Fintype.card K : ℝ) ^ (-(r : ℤ)) *
            ∑ h ∈ (lowDegPoly K d).erase 0,
              |(psi (γ * h.coeff (d - 1)) : ℝ) *
                ((1 / (Fintype.card K : ℝ) ^ b) *
                  ∑ B ∈ CP20.Divisor.monics K b, (corrFactor U h B : ℝ))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (Fintype.card K : ℝ) ^ (-(r : ℤ)) *
          ∑ _h ∈ (lowDegPoly K d).erase 0,
            (corrConst K * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh => ?_) (by positivity)
          obtain ⟨hh0, hhmem⟩ := Finset.mem_erase.mp hh
          rw [abs_mul]
          have hpsi1 : |(psi (γ * h.coeff (d - 1)) : ℝ)| = 1 := by
            rcases psi_eq_one_or_neg_one (γ * h.coeff (d - 1)) with h1 | h1 <;> simp [h1]
          rw [hpsi1, one_mul]
          exact correlation_bound_eq5_single hWeil hn hd hUdeg hUmon hUsq rfl hhmem hh0
    _ ≤ (Fintype.card K : ℝ) ^ (-(r : ℤ)) *
          ((Fintype.card K : ℝ) ^ d * (corrConst K * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by
            have := corrConst_pos K; positivity)) (by positivity)
          have hcard : ((lowDegPoly K d).erase 0).card ≤ Fintype.card K ^ d :=
            (Finset.card_erase_le).trans (le_of_eq (card_lowDegPoly K d))
          exact_mod_cast hcard
    _ = corrConst K * (Fintype.card K : ℝ) ^ (-(r : ℤ)) *
          (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 100) := by
          rw [← Real.rpow_natCast (Fintype.card K : ℝ) d,
            show (d : ℝ) - (n : ℝ) / 100 = (d : ℝ) + (-(n : ℝ) / 100) by ring,
            Real.rpow_add hqpos]
          ring

end CorrelationAndUniformError

end BHQ4

#print axioms BHQ4.bad_D_count_bound
#print axioms BHQ4.goodMod_degree_ge_point_four
#print axioms BHQ4.local_kloosterman_sum_bound
#print axioms BHQ4.crt_kloosterman_product_bound
#print axioms BHQ4.affine_mod_completion_bound
#print axioms BHQ4.fourierCoeffMod_crt_kloosterman_bound
#print axioms BHQ4.fixed_D_correlation_bound
#print axioms BHQ4.correlation_bound_general
#print axioms BHQ4.correlation_bound_eq5
#print axioms BHQ4.correlation_bound_eq5_single
#print axioms BHQ4.uniform_root_error_eq8
