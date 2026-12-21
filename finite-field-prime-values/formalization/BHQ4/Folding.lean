import BHQ4.KloostermanInterface
import BHQ4.SignLaw
import CP20.Classes
import CP20.Divisors

/-!
# Fixed-leading-coefficient polynomial box, unique characteristic-2 square roots,
# short equidistribution, large-divisor transposition, and anti-triangular Fourier detector
# (CP20-Q4 §§1–2, equations (3) and (4))

Over a finite field `K` of characteristic two (`[Field K] [Fintype K] [CharP K 2]`),
for any fixed nonzero leading coefficient `γ : K` and degree `n : ℕ`, this module
provides a Lean formalization of the probabilistic and Fourier-analytic
foundations of `CP20-Q4 §§1–2`:

1. `polyBox K γ n`: the finite set of polynomials `F ∈ K[X]` of degree `n` with
   leading coefficient `γ`, its cardinality `|K|^n`, and its translation bijection
   to `lowDegPoly K n` (and `{g : K[X] // g.natDegree < n}` for `n ≥ 1`).
2. `sqrtMod M`: for every monic squarefree `M ∈ K[X]`, existence and uniqueness
   of the remainder representative `R_M` (`deg R_M < deg M`) satisfying
   `M ∣ (R_M ^ 2 + X)`, proved via Frobenius injectivity and pigeonhole on
   `lowDegPoly K M.natDegree`, yielding `M ∣ (F ^ 2 + X) ↔ M ∣ (F - sqrtMod M)`
   and `M ∣ (F ^ 2 + X) ↔ F % M = sqrtMod M`.
3. Short-modulus exact equidistribution: when `M.Monic`, `Squarefree M`, and
   `M.natDegree ≤ n`, `#{F ∈ polyBox K γ n : M ∣ (F ^ 2 + X)} = |K|^(n - deg M)`.
4. Large-divisor transposition (`CP20-Q4` eq. (3)): when `L.Monic`, `Squarefree L`,
   and `L.natDegree = n + d` (`d ≥ 1`),
   `L ∣ (F ^ 2 + X) ∧ F ∈ polyBox K γ n ↔ F = sqrtMod L ∧ sqrtMod L ∈ polyBox K γ n`,
   giving `#{F ∈ polyBox K γ n : L ∣ (F ^ 2 + X)} = indicatorI K γ n L`.
5. Anti-triangular Fourier detector (`CP20-Q4` eq. (4)): for `L.Monic` with
   `L.natDegree = n + d` (`d ≥ 1`) and `R.degree < L.degree`,
   `∑ h ∈ lowDegPoly K d, psi (resInf L (h * (R - C γ * X ^ n))) =
      if R ∈ polyBox K γ n then |K|^d else 0`,
   together with phase separation `resInf L (h * (C γ * X ^ n)) = γ * h.coeff (d - 1)`
   and `psi (resInf L (h * (R - C γ * X ^ n))) = psi (γ * h.coeff (d - 1)) * psi (resInf L (h * R))`.
-/

noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid

namespace BHQ4

/-! ### 1. Fixed leading-coefficient polynomial box `polyBox K γ n` -/

section PolyBox

variable {K : Type} [Field K] [Fintype K]

/-- Polynomials over `K` of degree strictly less than `d`, i.e., `deg P < d`. -/
def lowDegPoly (K : Type) [Field K] [Fintype K] (d : ℕ) : Finset K[X] :=
  CP20.Classes.short K d

theorem mem_lowDegPoly {P : K[X]} {d : ℕ} :
    P ∈ lowDegPoly K d ↔ P.degree < (d : WithBot ℕ) :=
  CP20.Classes.mem_short

theorem mem_lowDegPoly_natDegree {P : K[X]} {d : ℕ} (hd : 1 ≤ d) :
    P ∈ lowDegPoly K d ↔ P.natDegree < d := by
  rw [mem_lowDegPoly]
  by_cases hP : P = 0
  · subst hP
    simp only [degree_zero, natDegree_zero]
    exact ⟨fun _ => hd, fun _ => WithBot.bot_lt_coe d⟩
  · exact (natDegree_lt_iff_degree_lt hP).symm

theorem card_lowDegPoly (K : Type) [Field K] [Fintype K] (d : ℕ) :
    (lowDegPoly K d).card = Fintype.card K ^ d :=
  CP20.Classes.card_short K d

theorem zero_mem_lowDegPoly (d : ℕ) : (0 : K[X]) ∈ lowDegPoly K d :=
  mem_lowDegPoly.mpr (by simp)

theorem lowDegPoly_add {P Q : K[X]} {d : ℕ}
    (hP : P ∈ lowDegPoly K d) (hQ : Q ∈ lowDegPoly K d) :
    P + Q ∈ lowDegPoly K d :=
  CP20.Classes.short_add hP hQ

theorem lowDegPoly_sub {P Q : K[X]} {d : ℕ}
    (hP : P ∈ lowDegPoly K d) (hQ : Q ∈ lowDegPoly K d) :
    P - Q ∈ lowDegPoly K d :=
  mem_lowDegPoly.mpr
    ((degree_sub_le P Q).trans_lt (max_lt (mem_lowDegPoly.mp hP) (mem_lowDegPoly.mp hQ)))

/-- Fixed leading-coefficient polynomial box:
`polyBox K γ n = {C γ * X ^ n + g : g ∈ lowDegPoly K n}`.
When `γ ≠ 0`, this is precisely `{F ∈ K[X] : F.natDegree = n ∧ F.leadingCoeff = γ}`. -/
def polyBox (K : Type) [Field K] [Fintype K] (γ : K) (n : ℕ) : Finset K[X] :=
  (lowDegPoly K n).image fun g => C γ * X ^ n + g

theorem card_polyBox (K : Type) [Field K] [Fintype K] (γ : K) (n : ℕ) :
    (polyBox K γ n).card = Fintype.card K ^ n := by
  have hi : Function.Injective (fun g : K[X] => C γ * X ^ n + g) :=
    add_right_injective (C γ * X ^ n)
  rw [polyBox, Finset.card_image_of_injective _ hi, card_lowDegPoly]

theorem mem_polyBox_iff_sub {γ : K} {n : ℕ} {F : K[X]} :
    F ∈ polyBox K γ n ↔ F - C γ * X ^ n ∈ lowDegPoly K n := by
  rw [polyBox, Finset.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    simpa [add_sub_cancel_left] using hg
  · intro h
    exact ⟨F - C γ * X ^ n, h, add_sub_cancel _ _⟩

theorem mem_polyBox {γ : K} (hγ : γ ≠ 0) {n : ℕ} {F : K[X]} :
    F ∈ polyBox K γ n ↔ F.natDegree = n ∧ F.leadingCoeff = γ := by
  rw [mem_polyBox_iff_sub, mem_lowDegPoly]
  have hlead_deg : (C γ * X ^ n).degree = (n : WithBot ℕ) :=
    degree_C_mul_X_pow n hγ
  have hlead_lc : (C γ * X ^ n).leadingCoeff = γ := by
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow, mul_one]
  constructor
  · intro hlt
    have hlt' : (F - C γ * X ^ n).degree < (C γ * X ^ n).degree := by
      rwa [hlead_deg]
    have hdeg : F.degree = (n : WithBot ℕ) := by
      have h := degree_add_eq_right_of_degree_lt hlt'
      rw [sub_add_cancel, hlead_deg] at h
      exact h
    have hlc : F.leadingCoeff = γ := by
      have h := leadingCoeff_add_of_degree_lt hlt'
      rw [sub_add_cancel, hlead_lc] at h
      exact h
    exact ⟨natDegree_eq_of_degree_eq_some hdeg, hlc⟩
  · rintro ⟨hdeg, hlc⟩
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_C_mul_X_pow]
    split_ifs with hmn
    · subst hmn
      rw [← hdeg, coeff_natDegree, hlc, sub_self]
    · have hgt : F.natDegree < m := by omega
      rw [coeff_eq_zero_of_natDegree_lt hgt, sub_zero]

theorem ne_zero_of_mem_polyBox {γ : K} (hγ : γ ≠ 0) {n : ℕ} {F : K[X]}
    (hF : F ∈ polyBox K γ n) : F ≠ 0 := by
  intro h0
  have hlc := ((mem_polyBox hγ).mp hF).2
  rw [h0, leadingCoeff_zero] at hlc
  exact hγ hlc.symm

/-- Translation bijection between `{F : K[X] // F.natDegree = n ∧ F.leadingCoeff = γ}`
and `{g : K[X] // g.degree < n}` for any `γ ≠ 0` and `n : ℕ`. -/
def polyBoxEquivDegreeLT {γ : K} (hγ : γ ≠ 0) (n : ℕ) :
    {F : K[X] // F.natDegree = n ∧ F.leadingCoeff = γ} ≃
      {g : K[X] // g.degree < (n : WithBot ℕ)} where
  toFun F :=
    ⟨F.1 - C γ * X ^ n,
      mem_lowDegPoly.mp (mem_polyBox_iff_sub.mp ((mem_polyBox hγ).mpr F.2))⟩
  invFun g :=
    ⟨C γ * X ^ n + g.1,
      (mem_polyBox hγ).mp (mem_polyBox_iff_sub.mpr (by
        simpa [add_sub_cancel_left] using mem_lowDegPoly.mpr g.2))⟩
  left_inv F := Subtype.ext (add_sub_cancel _ _)
  right_inv g := Subtype.ext (add_sub_cancel_left _ _)

/-- Translation bijection between `{F : K[X] // F.natDegree = n ∧ F.leadingCoeff = γ}`
and `{g : K[X] // g.natDegree < n}` for `γ ≠ 0` and `n ≥ 1`. -/
def polyBoxEquivNatDegreeLT {γ : K} (hγ : γ ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    {F : K[X] // F.natDegree = n ∧ F.leadingCoeff = γ} ≃
      {g : K[X] // g.natDegree < n} :=
  (polyBoxEquivDegreeLT hγ n).trans
    { toFun := fun g => ⟨g.1, (mem_lowDegPoly_natDegree hn).mp (mem_lowDegPoly.mpr g.2)⟩
      invFun := fun g => ⟨g.1, mem_lowDegPoly.mp ((mem_lowDegPoly_natDegree hn).mpr g.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end PolyBox

/-! ### 2. Unique characteristic-2 square root `sqrtMod M` modulo squarefree monic `M` -/

section SqrtMod

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- If `M ∈ K[X]` is squarefree and `M ∣ A ^ 2`, then `M ∣ A`. -/
theorem dvd_of_squarefree_dvd_sq {M A : K[X]} (hsq : Squarefree M) (hdvd : M ∣ A ^ 2) :
    M ∣ A := by
  by_cases hM : M = 0
  · subst hM
    simpa [sq] using hdvd
  by_cases hA : A = 0
  · subst hA
    exact dvd_zero M
  rw [dvd_iff_normalizedFactors_le_normalizedFactors hM hA,
    Multiset.le_iff_subset ((squarefree_iff_nodup_normalizedFactors hM).mp hsq)]
  intro P hP
  obtain ⟨hPirr, hPmon, hPdvdM⟩ := (Polynomial.mem_normalizedFactors_iff hM).mp hP
  have hPdvdA : P ∣ A :=
    (irreducible_iff_prime.mp hPirr).dvd_of_dvd_pow (hPdvdM.trans hdvd)
  exact (Polynomial.mem_normalizedFactors_iff hA).mpr ⟨hPirr, hPmon, hPdvdA⟩

omit [Fintype K] [CharP K 2] in
/-- Over a field `K`, `M ∣ (A - B)` iff `A % M = B % M`. -/
theorem dvd_sub_iff_mod_eq {M A B : K[X]} :
    M ∣ (A - B) ↔ A % M = B % M := by
  constructor
  · intro hd
    have h1 := EuclideanDomain.div_add_mod A M
    have h2 := EuclideanDomain.div_add_mod B M
    have hmod_dvd : M ∣ (A % M - B % M) := by
      have hsub : A % M - B % M = (A - B) - M * (A / M - B / M) := by
        linear_combination h1 - h2
      rw [hsub]
      exact dvd_sub hd (dvd_mul_right M _)
    by_cases hM : M = 0
    · subst hM
      simp only [EuclideanDomain.mod_zero] at *
      exact sub_eq_zero.mp (zero_dvd_iff.mp hd)
    · have hlt : (A % M - B % M).degree < M.degree :=
        (degree_sub_le _ _).trans_lt
          (max_lt (Polynomial.degree_mod_lt A hM) (Polynomial.degree_mod_lt B hM))
      by_contra hne
      have hne' : A % M - B % M ≠ 0 := sub_ne_zero.mpr hne
      exact (not_le_of_gt hlt) (degree_le_of_dvd hmod_dvd hne')
  · intro hmod
    have h1 := EuclideanDomain.div_add_mod A M
    have h2 := EuclideanDomain.div_add_mod B M
    refine ⟨A / M - B / M, ?_⟩
    linear_combination h2 - h1 + hmod

/-- For any monic squarefree `M ∈ K[X]` in characteristic 2, there exists a unique
remainder representative `R ∈ K[X]` with `R.degree < M.degree` such that
`M ∣ (R ^ 2 + X)`. Proved via Frobenius injectivity and pigeonhole on
`lowDegPoly K M.natDegree`. -/
theorem existsUnique_sqrtMod {M : K[X]} (hM : M.Monic) (hsq : Squarefree M) :
    ∃! R : K[X], R.degree < M.degree ∧ M ∣ (R ^ 2 + X) := by
  set S : Finset K[X] := lowDegPoly K M.natDegree
  let sqMap : K[X] → K[X] := fun R => (R ^ 2) % M
  have hmaps : ∀ R ∈ S, sqMap R ∈ S := by
    intro R _
    rw [mem_lowDegPoly, ← degree_eq_natDegree hM.ne_zero]
    exact Polynomial.degree_mod_lt (R ^ 2) hM.ne_zero
  have hinj : ∀ R₁ R₂, R₁ ∈ S → R₂ ∈ S → sqMap R₁ = sqMap R₂ → R₁ = R₂ := by
    intro R₁ R₂ hR₁ hR₂ heq
    have hdvd_sq : M ∣ (R₁ - R₂) ^ 2 := by
      have hdiff : (R₁ - R₂) ^ 2 = R₁ ^ 2 - R₂ ^ 2 := by
        rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, CharTwo.add_sq]
      rw [hdiff]
      exact dvd_sub_iff_mod_eq.mpr heq
    have hdvd : M ∣ (R₁ - R₂) := dvd_of_squarefree_dvd_sq hsq hdvd_sq
    have hlt : (R₁ - R₂).degree < M.degree := by
      rw [degree_eq_natDegree hM.ne_zero]
      exact (degree_sub_le R₁ R₂).trans_lt
        (max_lt (mem_lowDegPoly.mp hR₁) (mem_lowDegPoly.mp hR₂))
    by_contra hne
    exact (not_le_of_gt hlt) (degree_le_of_dvd hdvd (sub_ne_zero.mpr hne))
  have hsurj :=
    Finset.surj_on_of_inj_on_of_card_le (fun R _ => sqMap R) hmaps hinj le_rfl
  have hXmod : X % M ∈ S := by
    rw [mem_lowDegPoly, ← degree_eq_natDegree hM.ne_zero]
    exact Polynomial.degree_mod_lt X hM.ne_zero
  obtain ⟨R₀, hR₀S, hR₀eq⟩ := hsurj (X % M) hXmod
  have hR₀deg : R₀.degree < M.degree := by
    rw [degree_eq_natDegree hM.ne_zero]
    exact mem_lowDegPoly.mp hR₀S
  have hR₀dvd : M ∣ (R₀ ^ 2 + X) := by
    rw [← CharTwo.sub_eq_add]
    exact dvd_sub_iff_mod_eq.mpr hR₀eq.symm
  refine ⟨R₀, ⟨hR₀deg, hR₀dvd⟩, ?_⟩
  rintro R ⟨hRdeg, hRdvd⟩
  have hRS : R ∈ S := by
    rw [mem_lowDegPoly, ← degree_eq_natDegree hM.ne_zero]
    exact hRdeg
  have hmod_eq : sqMap R = sqMap R₀ := by
    rw [← hR₀eq]
    exact dvd_sub_iff_mod_eq.mp (by rwa [CharTwo.sub_eq_add])
  exact hinj R R₀ hRS hR₀S hmod_eq

/-- The canonical square root of `X` modulo a monic squarefree polynomial `M`
in characteristic 2: the unique `R` with `R.degree < M.degree` and
`M ∣ (R ^ 2 + X)`. -/
def sqrtMod (M : K[X]) : K[X] :=
  if h : M.Monic ∧ Squarefree M then
    (existsUnique_sqrtMod h.1 h.2).exists.choose
  else 0

theorem sqrtMod_spec {M : K[X]} (hM : M.Monic) (hsq : Squarefree M) :
    (sqrtMod M).degree < M.degree ∧ M ∣ ((sqrtMod M) ^ 2 + X) := by
  unfold sqrtMod
  rw [dite_eq_left ⟨hM, hsq⟩]
  exact (existsUnique_sqrtMod hM hsq).exists.choose_spec

theorem sqrtMod_degree_lt {M : K[X]} (hM : M.Monic) (hsq : Squarefree M) :
    (sqrtMod M).degree < M.degree :=
  (sqrtMod_spec hM hsq).1

theorem sqrtMod_mem_lowDegPoly {M : K[X]} (hM : M.Monic) (hsq : Squarefree M) :
    sqrtMod M ∈ lowDegPoly K M.natDegree := by
  rw [mem_lowDegPoly, ← degree_eq_natDegree hM.ne_zero]
  exact sqrtMod_degree_lt hM hsq

theorem sqrtMod_dvd {M : K[X]} (hM : M.Monic) (hsq : Squarefree M) :
    M ∣ ((sqrtMod M) ^ 2 + X) :=
  (sqrtMod_spec hM hsq).2

theorem eq_sqrtMod_of_dvd {M R : K[X]} (hM : M.Monic) (hsq : Squarefree M)
    (hR : R.degree < M.degree) (hdvd : M ∣ (R ^ 2 + X)) :
    R = sqrtMod M :=
  (existsUnique_sqrtMod hM hsq).unique ⟨hR, hdvd⟩ (sqrtMod_spec hM hsq)

/-- Congruence characterization of `M ∣ (F ^ 2 + X)` for monic squarefree `M`:
`M ∣ (F ^ 2 + X) ↔ M ∣ (F - sqrtMod M)`. -/
theorem dvd_sq_add_X_iff_dvd_sub {M : K[X]} (hM : M.Monic) (hsq : Squarefree M) (F : K[X]) :
    M ∣ (F ^ 2 + X) ↔ M ∣ (F - sqrtMod M) := by
  have hR := sqrtMod_dvd hM hsq
  constructor
  · intro hF
    have hsq_dvd : M ∣ (F - sqrtMod M) ^ 2 := by
      have heq : (F - sqrtMod M) ^ 2 = (F ^ 2 + X) - ((sqrtMod M) ^ 2 + X) := by
        rw [CharTwo.sub_eq_add, CharTwo.add_sq]
        have h2X : (X : K[X]) + X = 0 := CharTwo.add_self_eq_zero (X : K[X])
        rw [CharTwo.sub_eq_add]
        calc
          F ^ 2 + (sqrtMod M) ^ 2
              = F ^ 2 + (sqrtMod M) ^ 2 + (X + X) := by rw [h2X, add_zero]
          _ = (F ^ 2 + X) + ((sqrtMod M) ^ 2 + X) := by ring
      rw [heq]
      exact dvd_sub hF hR
    exact dvd_of_squarefree_dvd_sq hsq hsq_dvd
  · intro hsub
    have hsq_dvd : M ∣ (F - sqrtMod M) ^ 2 := by
      rw [sq]
      exact dvd_mul_of_dvd_left hsub _
    have heq : F ^ 2 + X = (F - sqrtMod M) ^ 2 + ((sqrtMod M) ^ 2 + X) := by
      rw [CharTwo.sub_eq_add, CharTwo.add_sq]
      have h2R : (sqrtMod M) ^ 2 + (sqrtMod M) ^ 2 = 0 :=
        CharTwo.add_self_eq_zero ((sqrtMod M) ^ 2)
      calc
        F ^ 2 + X = F ^ 2 + X + ((sqrtMod M) ^ 2 + (sqrtMod M) ^ 2) := by rw [h2R, add_zero]
        _ = (F ^ 2 + (sqrtMod M) ^ 2) + ((sqrtMod M) ^ 2 + X) := by ring
    rw [heq]
    exact dvd_add hsq_dvd hR

/-- Remainder characterization of `M ∣ (F ^ 2 + X)` for monic squarefree `M`:
`M ∣ (F ^ 2 + X) ↔ F % M = sqrtMod M`. -/
theorem dvd_sq_add_X_iff_mod_eq {M : K[X]} (hM : M.Monic) (hsq : Squarefree M) (F : K[X]) :
    M ∣ (F ^ 2 + X) ↔ F % M = sqrtMod M := by
  rw [dvd_sq_add_X_iff_dvd_sub hM hsq, dvd_sub_iff_mod_eq,
    Polynomial.mod_eq_self_iff hM.ne_zero |>.mpr (sqrtMod_degree_lt hM hsq)]

end SqrtMod

/-! ### 3. Short-modulus exact equidistribution (`deg M ≤ n`) -/

section ShortModulusEquidistribution

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- **Short-modulus exact equidistribution:**
For any nonzero leading coefficient `γ`, degree `n`, and monic squarefree `M`
with `M.natDegree ≤ n`,
`#{F ∈ polyBox K γ n : M ∣ (F ^ 2 + X)} = |K| ^ (n - M.natDegree)`. -/
theorem card_polyBox_dvd_sq_add_X {γ : K} (hγ : γ ≠ 0) {n : ℕ} {M : K[X]}
    (hM : M.Monic) (hsq : Squarefree M) (hdeg : M.natDegree ≤ n) :
    ((polyBox K γ n).filter fun F => M ∣ (F ^ 2 + X)).card =
      Fintype.card K ^ (n - M.natDegree) := by
  rw [← card_polyBox K γ (n - M.natDegree)]
  symm
  set R := sqrtMod M
  have hRlt : R.degree < (n : WithBot ℕ) :=
    (sqrtMod_degree_lt hM hsq).trans_le
      (by rw [degree_eq_natDegree hM.ne_zero]; exact_mod_cast hdeg)
  refine Finset.card_bij (fun Q _ => R + M * Q) ?_ ?_ ?_
  · intro Q hQ
    obtain ⟨hQdeg, hQlc⟩ := (mem_polyBox hγ).mp hQ
    have hQ0 : Q ≠ 0 := ne_zero_of_mem_polyBox hγ hQ
    have hMQ0 : M * Q ≠ 0 := mul_ne_zero hM.ne_zero hQ0
    have hMQ_deg : (M * Q).natDegree = n := by
      rw [natDegree_mul hM.ne_zero hQ0, hQdeg, Nat.add_sub_of_le hdeg]
    have hMQ_lc : (M * Q).leadingCoeff = γ := by
      rw [leadingCoeff_mul, hM.leadingCoeff, one_mul, hQlc]
    have hRlt_MQ : R.degree < (M * Q).degree := by
      rwa [degree_eq_natDegree hMQ0, hMQ_deg]
    have hF_mem : R + M * Q ∈ polyBox K γ n := by
      rw [mem_polyBox hγ]
      refine ⟨?_, ?_⟩
      · have hd := degree_add_eq_right_of_degree_lt hRlt_MQ
        rw [degree_eq_natDegree hMQ0, hMQ_deg] at hd
        exact natDegree_eq_of_degree_eq_some hd
      · rw [leadingCoeff_add_of_degree_lt hRlt_MQ, hMQ_lc]
    refine Finset.mem_filter.mpr ⟨hF_mem, ?_⟩
    rw [dvd_sq_add_X_iff_dvd_sub hM hsq]
    change M ∣ R + M * Q - R
    rw [add_sub_cancel_left]
    exact dvd_mul_right M Q
  · intro Q₁ _ Q₂ _ heq
    exact mul_left_cancel₀ hM.ne_zero (add_left_cancel heq)
  · intro F hF
    obtain ⟨hFbox, hFdvd⟩ := Finset.mem_filter.mp hF
    obtain ⟨hFdeg, hFlc⟩ := (mem_polyBox hγ).mp hFbox
    have hF0 : F ≠ 0 := ne_zero_of_mem_polyBox hγ hFbox
    obtain ⟨Q, hQ⟩ := (dvd_sq_add_X_iff_dvd_sub hM hsq F).mp hFdvd
    have hRlt_F : R.degree < F.degree := by
      rwa [degree_eq_natDegree hF0, hFdeg]
    have hFR_deg : (F - R).degree = (n : WithBot ℕ) := by
      have hneg : (-R).degree < F.degree := by rwa [degree_neg]
      have hd := degree_add_eq_left_of_degree_lt hneg
      rw [← sub_eq_add_neg, degree_eq_natDegree hF0, hFdeg] at hd
      exact hd
    have hFR_lc : (F - R).leadingCoeff = γ := by
      have hneg : (-R).degree < F.degree := by rwa [degree_neg]
      have hlc := leadingCoeff_add_of_degree_lt' hneg
      rw [← sub_eq_add_neg, hFlc] at hlc
      exact hlc
    have hMQ0 : M * Q ≠ 0 := by
      intro h0
      rw [h0] at hQ
      have hFR0 : F - R = 0 := hQ
      rw [hFR0, degree_zero] at hFR_deg
      exact WithBot.bot_ne_coe hFR_deg
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hMQ0
    have hQbox : Q ∈ polyBox K γ (n - M.natDegree) := by
      rw [mem_polyBox hγ]
      have hMQ_nat : (M * Q).natDegree = n := by
        rw [← hQ]
        exact natDegree_eq_of_degree_eq_some hFR_deg
      rw [natDegree_mul hM.ne_zero hQ0] at hMQ_nat
      have hMQ_lc : (M * Q).leadingCoeff = γ := by
        rw [← hQ]
        exact hFR_lc
      rw [leadingCoeff_mul, hM.leadingCoeff, one_mul] at hMQ_lc
      exact ⟨by omega, hMQ_lc⟩
    refine ⟨Q, hQbox, ?_⟩
    rw [← hQ, add_sub_cancel]

end ShortModulusEquidistribution

/-! ### 4. Large-divisor transposition (`CP20-Q4` eq. (3)) -/

section LargeDivisorTransposition

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- Indicator `I(L) ∈ {0, 1}` recording whether `sqrtMod L` falls in `polyBox K γ n`. -/
def indicatorI (K : Type) [Field K] [Fintype K] [CharP K 2]
    (γ : K) (n : ℕ) (L : K[X]) : ℤ :=
  if sqrtMod L ∈ polyBox K γ n then 1 else 0

/-- **Large-divisor transposition (`CP20-Q4` eq. (3)):**
When `L` is monic squarefree of degree `n + d` (`d ≥ 1`), a polynomial `F` lies in
`polyBox K γ n` and satisfies `L ∣ (F ^ 2 + X)` if and only if `F = sqrtMod L`
and `sqrtMod L ∈ polyBox K γ n`. -/
theorem large_divisor_iff_eq_sqrtMod {γ : K} (hγ : γ ≠ 0) {n d : ℕ} (hd : 1 ≤ d)
    {L F : K[X]} (hL : L.Monic) (hsq : Squarefree L) (hLdeg : L.natDegree = n + d) :
    L ∣ (F ^ 2 + X) ∧ F ∈ polyBox K γ n ↔
      F = sqrtMod L ∧ sqrtMod L ∈ polyBox K γ n := by
  constructor
  · rintro ⟨hdvd, hFbox⟩
    have hF0 : F ≠ 0 := ne_zero_of_mem_polyBox hγ hFbox
    have hFdeg : F.natDegree = n := ((mem_polyBox hγ).mp hFbox).1
    have hFlt : F.degree < L.degree := by
      rw [degree_eq_natDegree hF0, degree_eq_natDegree hL.ne_zero, hFdeg, hLdeg]
      exact_mod_cast (show n < n + d by omega)
    have hFeq : F = sqrtMod L := eq_sqrtMod_of_dvd hL hsq hFlt hdvd
    exact ⟨hFeq, hFeq ▸ hFbox⟩
  · rintro ⟨rfl, hRbox⟩
    exact ⟨sqrtMod_dvd hL hsq, hRbox⟩

/-- Exact cardinality form of large-divisor transposition (`CP20-Q4` eq. (3)). -/
theorem card_polyBox_large_divisor {γ : K} (hγ : γ ≠ 0) {n d : ℕ} (hd : 1 ≤ d)
    {L : K[X]} (hL : L.Monic) (hsq : Squarefree L) (hLdeg : L.natDegree = n + d) :
    ((polyBox K γ n).filter fun F => L ∣ (F ^ 2 + X)).card =
      if sqrtMod L ∈ polyBox K γ n then 1 else 0 := by
  split_ifs with hR
  · have hfilt : (polyBox K γ n).filter (fun F => L ∣ (F ^ 2 + X)) = {sqrtMod L} := by
      ext F
      rw [Finset.mem_filter, Finset.mem_singleton, and_comm,
        large_divisor_iff_eq_sqrtMod hγ hd hL hsq hLdeg]
      exact ⟨fun h => h.1, fun h => ⟨h, hR⟩⟩
    rw [hfilt, Finset.card_singleton]
  · have hfilt : (polyBox K γ n).filter (fun F => L ∣ (F ^ 2 + X)) = ∅ := by
      ext F
      rw [Finset.mem_filter, and_comm,
        large_divisor_iff_eq_sqrtMod hγ hd hL hsq hLdeg]
      simp [hR]
    rw [hfilt, Finset.card_empty]

/-- Integer-valued form matching `indicatorI K γ n L`. -/
theorem card_polyBox_large_divisor_int {γ : K} (hγ : γ ≠ 0) {n d : ℕ} (hd : 1 ≤ d)
    {L : K[X]} (hL : L.Monic) (hsq : Squarefree L) (hLdeg : L.natDegree = n + d) :
    (((polyBox K γ n).filter fun F => L ∣ (F ^ 2 + X)).card : ℤ) =
      indicatorI K γ n L := by
  rw [card_polyBox_large_divisor hγ hd hL hsq hLdeg, indicatorI]
  split_ifs <;> rfl

end LargeDivisorTransposition

/-! ### 5. Anti-triangular Fourier detector and phase separation (`CP20-Q4` eq. (4)) -/

section AntiTriangularFourierDetector

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
@[simp] theorem resInf_zero (L : K[X]) : resInf L 0 = 0 := by
  simp [resInf]

omit [Fintype K] [CharP K 2] in
/-- For monic `L`, if `A.degree < L.natDegree`, then `resInf L A = A.coeff (L.natDegree - 1)`. -/
theorem resInf_of_degree_lt {L A : K[X]} (hL : L.Monic)
    (hA : A.degree < (L.natDegree : WithBot ℕ)) :
    resInf L A = A.coeff (L.natDegree - 1) := by
  symm
  rw [← atInfinity_iff_eq_resInf hL.ne_zero]
  exact ⟨A, by simp, hA, by rw [hL.leadingCoeff, one_mul]⟩

omit [Fintype K] [CharP K 2] in
/-- Additivity of `resInf L` for any nonzero `L`. -/
theorem resInf_add {L : K[X]} (hL : L ≠ 0) (A B : K[X]) :
    resInf L (A + B) = resInf L A + resInf L B := by
  symm
  rw [← atInfinity_iff_eq_resInf hL]
  obtain ⟨R₁, hd₁, hdeg₁, hc₁⟩ := atInfinity_resInf hL A
  obtain ⟨R₂, hd₂, hdeg₂, hc₂⟩ := atInfinity_resInf hL B
  refine ⟨R₁ + R₂, ?_, (degree_add_le _ _).trans_lt (max_lt hdeg₁ hdeg₂), ?_⟩
  · rw [show A + B - (R₁ + R₂) = (A - R₁) + (B - R₂) by ring]
    exact dvd_add hd₁ hd₂
  · rw [coeff_add, hc₁, hc₂, mul_add]

omit [CharP K 2] in
/-- Above the anti-diagonal: if `deg h < d` and `deg D < n` where `deg L = n + d`,
then `resInf L (h * D) = 0`. -/
theorem resInf_mul_eq_zero_of_lt {n d : ℕ} {L h D : K[X]}
    (hL : L.Monic) (hLdeg : L.natDegree = n + d)
    (hh : h ∈ lowDegPoly K d) (hD : D.degree < (n : WithBot ℕ)) :
    resInf L (h * D) = 0 := by
  by_cases hh0 : h = 0
  · simp [hh0]
  by_cases hD0 : D = 0
  · simp [hD0]
  have hh_lt : h.natDegree < d := (natDegree_lt_iff_degree_lt hh0).mpr (mem_lowDegPoly.mp hh)
  have hD_lt : D.natDegree < n := (natDegree_lt_iff_degree_lt hD0).mpr hD
  have hmul0 : h * D ≠ 0 := mul_ne_zero hh0 hD0
  have hmul_nat : (h * D).natDegree < L.natDegree - 1 := by
    rw [natDegree_mul hh0 hD0, hLdeg]
    omega
  have hmul_deg : (h * D).degree < (L.natDegree : WithBot ℕ) := by
    rw [degree_eq_natDegree hmul0]
    exact_mod_cast (show (h * D).natDegree < L.natDegree by omega)
  rw [resInf_of_degree_lt hL hmul_deg]
  exact coeff_eq_zero_of_natDegree_lt hmul_nat

omit [Fintype K] [CharP K 2] in
/-- Anti-diagonal pairing identity: for `L.Monic` of degree `n + d` (`d ≥ 1`),
`k < d`, and `D.degree ≤ n + d - 1 - k`,
`resInf L ((C a * X ^ k) * D) = a * D.coeff (n + d - 1 - k)`. -/
theorem resInf_C_mul_X_pow_mul_of_degree_le {n d k : ℕ} (hd : 1 ≤ d) (hk : k < d)
    {L D : K[X]} (hL : L.Monic) (hLdeg : L.natDegree = n + d)
    (hD : D.degree ≤ ((n + d - 1 - k : ℕ) : WithBot ℕ)) (a : K) :
    resInf L ((C a * X ^ k) * D) = a * D.coeff (n + d - 1 - k) := by
  have hterm_deg : ((C a * X ^ k) * D).degree < (L.natDegree : WithBot ℕ) := by
    have h1 : (C a * X ^ k).degree ≤ (k : WithBot ℕ) := degree_C_mul_X_pow_le k a
    have hsum : ((C a * X ^ k) * D).degree ≤
        ((k : ℕ) : WithBot ℕ) + ((n + d - 1 - k : ℕ) : WithBot ℕ) :=
      (degree_mul_le _ _).trans (add_le_add h1 hD)
    have hcast : ((k : ℕ) : WithBot ℕ) + ((n + d - 1 - k : ℕ) : WithBot ℕ) =
        ((k + (n + d - 1 - k) : ℕ) : WithBot ℕ) := by
      exact_mod_cast rfl
    rw [hcast] at hsum
    have hlt : k + (n + d - 1 - k) < L.natDegree := by omega
    exact hsum.trans_lt (by exact_mod_cast hlt)
  rw [resInf_of_degree_lt hL hterm_deg, mul_assoc, coeff_C_mul]
  have hidx : L.natDegree - 1 = (n + d - 1 - k) + k := by omega
  rw [hidx, coeff_X_pow_mul]

/-- Anti-triangular Fourier vanishing / detection for `D` of degree `< n + d`:
`∑ h ∈ lowDegPoly K d, psi (resInf L (h * D))` equals `|K| ^ d` if `deg D < n`,
and `0` otherwise. -/
theorem sum_psi_resInf_mul_eq {n d : ℕ} {L D : K[X]}
    (hL : L.Monic) (hLdeg : L.natDegree = n + d)
    (hD : D.degree < ((n + d : ℕ) : WithBot ℕ)) :
    ∑ h ∈ lowDegPoly K d, psi (resInf L (h * D)) =
      if D.degree < (n : WithBot ℕ) then (Fintype.card K : ℤ) ^ d else 0 := by
  split_ifs with hlt
  · have hconst : ∑ h ∈ lowDegPoly K d, psi (resInf L (h * D)) =
        ∑ _h ∈ lowDegPoly K d, (1 : ℤ) := by
      refine Finset.sum_congr rfl fun h hh => ?_
      rw [resInf_mul_eq_zero_of_lt hL hLdeg hh hlt, psi_zero]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one, card_lowDegPoly, Nat.cast_pow]
  · have hD0 : D ≠ 0 := by
      intro h0
      rw [h0, degree_zero] at hlt
      exact hlt (WithBot.bot_lt_coe n)
    have hD_ge : n ≤ D.natDegree := by
      by_contra hnot
      have hlt' : D.natDegree < n := by omega
      exact hlt ((natDegree_lt_iff_degree_lt hD0).mp hlt')
    have hD_lt : D.natDegree < n + d := (natDegree_lt_iff_degree_lt hD0).mpr hD
    have hd : 1 ≤ d := by omega
    set k : ℕ := n + d - 1 - D.natDegree with hk_def
    have hk : k < d := by omega
    have hD_le : D.degree ≤ ((n + d - 1 - k : ℕ) : WithBot ℕ) := by
      rw [degree_eq_natDegree hD0]
      exact_mod_cast (show D.natDegree ≤ n + d - 1 - k by omega)
    obtain ⟨u, hu⟩ := exists_absTrace_eq_one (K := K)
    set a : K := u * D.leadingCoeff⁻¹
    set h₀ : K[X] := C a * X ^ k
    have hh₀ : h₀ ∈ lowDegPoly K d := by
      rw [mem_lowDegPoly]
      exact (degree_C_mul_X_pow_le k a).trans_lt (by exact_mod_cast hk)
    have hres_h₀ : resInf L (h₀ * D) = u := by
      rw [resInf_C_mul_X_pow_mul_of_degree_le hd hk hL hLdeg hD_le a]
      have hidx : n + d - 1 - k = D.natDegree := by omega
      rw [hidx, coeff_natDegree]
      exact inv_mul_cancel_right₀ (leadingCoeff_ne_zero.mpr hD0) u
    have hpsi_h₀ : psi (resInf L (h₀ * D)) = -1 := by
      rw [hres_h₀]
      exact (psi_eq_neg_one_iff u).mpr hu
    have hshift :
        ∑ h ∈ lowDegPoly K d, psi (resInf L ((h + h₀) * D)) =
          ∑ h ∈ lowDegPoly K d, psi (resInf L (h * D)) := by
      refine Finset.sum_bij (fun h _ => h + h₀)
        (fun h hh => lowDegPoly_add hh hh₀)
        (fun _ _ _ _ heq => add_right_cancel heq)
        (fun y hy => ⟨y - h₀, lowDegPoly_sub hy hh₀, sub_add_cancel y h₀⟩)
        (fun _ _ => rfl)
    have hmul :
        ∑ h ∈ lowDegPoly K d, psi (resInf L ((h + h₀) * D)) =
          (∑ h ∈ lowDegPoly K d, psi (resInf L (h * D))) * psi (resInf L (h₀ * D)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [add_mul, resInf_add hL.ne_zero, psi_add]
    rw [hmul, hpsi_h₀] at hshift
    omega

/-- **Anti-triangular Fourier detector for `polyBox K γ n` (`CP20-Q4` eq. (4)):**
For monic `L` with `L.natDegree = n + d` (`d ≥ 1`) and `R.degree < L.degree`,
`∑ h ∈ lowDegPoly K d, psi (resInf L (h * (R - C γ * X ^ n))) =
  if R ∈ polyBox K γ n then |K|^d else 0`. -/
theorem fourier_detector_polyBox {γ : K} {n d : ℕ} (hd : 1 ≤ d)
    {L R : K[X]} (hL : L.Monic) (hLdeg : L.natDegree = n + d)
    (hR : R.degree < L.degree) :
    ∑ h ∈ lowDegPoly K d, psi (resInf L (h * (R - C γ * X ^ n))) =
      if R ∈ polyBox K γ n then (Fintype.card K : ℤ) ^ d else 0 := by
  have hR' : R.degree < ((n + d : ℕ) : WithBot ℕ) := by
    rwa [degree_eq_natDegree hL.ne_zero, hLdeg] at hR
  have hterm : (C γ * X ^ n).degree < ((n + d : ℕ) : WithBot ℕ) :=
    (degree_C_mul_X_pow_le n γ).trans_lt (by exact_mod_cast (show n < n + d by omega))
  have hD : (R - C γ * X ^ n).degree < ((n + d : ℕ) : WithBot ℕ) :=
    (degree_sub_le _ _).trans_lt (max_lt hR' hterm)
  rw [sum_psi_resInf_mul_eq hL hLdeg hD]
  have hiff : (R - C γ * X ^ n).degree < (n : WithBot ℕ) ↔ R ∈ polyBox K γ n := by
    rw [mem_polyBox_iff_sub, mem_lowDegPoly]
  simp only [hiff]

omit [CharP K 2] in
/-- **Phase separation identity for `resInf`:**
For monic `L` of degree `n + d` (`d ≥ 1`) and `h ∈ lowDegPoly K d`,
`resInf L (h * (C γ * X ^ n)) = γ * h.coeff (d - 1)`. -/
theorem resInf_mul_C_mul_X_pow {γ : K} {n d : ℕ} (hd : 1 ≤ d)
    {L h : K[X]} (hL : L.Monic) (hLdeg : L.natDegree = n + d)
    (hh : h ∈ lowDegPoly K d) :
    resInf L (h * (C γ * X ^ n)) = γ * h.coeff (d - 1) := by
  have hdeg : (h * (C γ * X ^ n)).degree < (L.natDegree : WithBot ℕ) := by
    by_cases hh0 : h = 0
    · rw [hh0, zero_mul, degree_zero]
      exact WithBot.bot_lt_coe L.natDegree
    · have hh_lt : h.natDegree < d := (natDegree_lt_iff_degree_lt hh0).mpr (mem_lowDegPoly.mp hh)
      have h1 : h.degree ≤ ((d - 1 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hh0]
        exact_mod_cast (show h.natDegree ≤ d - 1 by omega)
      have h2 : (C γ * X ^ n).degree ≤ (n : WithBot ℕ) := degree_C_mul_X_pow_le n γ
      have hsum : (h * (C γ * X ^ n)).degree ≤
          ((d - 1 : ℕ) : WithBot ℕ) + (n : WithBot ℕ) :=
        (degree_mul_le _ _).trans (add_le_add h1 h2)
      have hcast : ((d - 1 : ℕ) : WithBot ℕ) + (n : WithBot ℕ) =
          ((d - 1 + n : ℕ) : WithBot ℕ) := by
        exact_mod_cast rfl
      rw [hcast] at hsum
      exact hsum.trans_lt (by exact_mod_cast (show d - 1 + n < L.natDegree by omega))
  rw [resInf_of_degree_lt hL hdeg]
  have hidx : L.natDegree - 1 = (d - 1) + n := by omega
  rw [hidx, show h * (C γ * X ^ n) = C γ * (h * X ^ n) by ring,
    coeff_C_mul, coeff_mul_X_pow]

/-- **Pointwise phase separation for the character `psi` (`CP20-Q4` eq. (4)):**
`psi (resInf L (h * (R - C γ * X ^ n))) = psi (γ * h.coeff (d - 1)) * psi (resInf L (h * R))`,
identifying the phase factor `c_h = psi (γ * h.coeff (d - 1))`. -/
theorem psi_resInf_phase_split {γ : K} {n d : ℕ} (hd : 1 ≤ d)
    {L h : K[X]} (hL : L.Monic) (hLdeg : L.natDegree = n + d)
    (hh : h ∈ lowDegPoly K d) (R : K[X]) :
    psi (resInf L (h * (R - C γ * X ^ n))) =
      psi (γ * h.coeff (d - 1)) * psi (resInf L (h * R)) := by
  rw [CharTwo.sub_eq_add, mul_add, resInf_add hL.ne_zero,
    resInf_mul_C_mul_X_pow hd hL hLdeg hh, psi_add, mul_comm]

/-- **Phase-separated Fourier detector (`CP20-Q4` eq. (4)):**
`∑ h ∈ lowDegPoly K d, psi (γ * h.coeff (d - 1)) * psi (resInf L (h * R)) =
  if R ∈ polyBox K γ n then |K|^d else 0`. -/
theorem fourier_detector_phase_split {γ : K} {n d : ℕ} (hd : 1 ≤ d)
    {L R : K[X]} (hL : L.Monic) (hLdeg : L.natDegree = n + d)
    (hR : R.degree < L.degree) :
    ∑ h ∈ lowDegPoly K d, psi (γ * h.coeff (d - 1)) * psi (resInf L (h * R)) =
      if R ∈ polyBox K γ n then (Fintype.card K : ℤ) ^ d else 0 := by
  rw [← fourier_detector_polyBox hd hL hLdeg hR]
  refine Finset.sum_congr rfl fun h hh => ?_
  exact (psi_resInf_phase_split hd hL hLdeg hh R).symm

/-- **Combined `CP20-Q4` eqs. (3)–(4) for `R = sqrtMod L`:**
For monic squarefree `L` of degree `n + d` (`d ≥ 1`),
`∑ h ∈ lowDegPoly K d, psi (γ * h.coeff (d - 1)) * psi (resInf L (h * sqrtMod L)) =
  |K|^d * indicatorI K γ n L`. -/
theorem fourier_detector_indicatorI {γ : K} {n d : ℕ} (hd : 1 ≤ d)
    {L : K[X]} (hL : L.Monic) (hsq : Squarefree L) (hLdeg : L.natDegree = n + d) :
    ∑ h ∈ lowDegPoly K d, psi (γ * h.coeff (d - 1)) * psi (resInf L (h * sqrtMod L)) =
      (Fintype.card K : ℤ) ^ d * indicatorI K γ n L := by
  rw [fourier_detector_phase_split hd hL hLdeg (sqrtMod_degree_lt hL hsq), indicatorI]
  split_ifs <;> ring

end AntiTriangularFourierDetector

end BHQ4

#print axioms BHQ4.card_polyBox
#print axioms BHQ4.mem_polyBox
#print axioms BHQ4.polyBoxEquivNatDegreeLT
#print axioms BHQ4.existsUnique_sqrtMod
#print axioms BHQ4.dvd_sq_add_X_iff_dvd_sub
#print axioms BHQ4.dvd_sq_add_X_iff_mod_eq
#print axioms BHQ4.card_polyBox_dvd_sq_add_X
#print axioms BHQ4.large_divisor_iff_eq_sqrtMod
#print axioms BHQ4.card_polyBox_large_divisor_int
#print axioms BHQ4.fourier_detector_polyBox
#print axioms BHQ4.resInf_mul_C_mul_X_pow
#print axioms BHQ4.psi_resInf_phase_split
#print axioms BHQ4.fourier_detector_phase_split
#print axioms BHQ4.fourier_detector_indicatorI
