import BHQ4.GeneralQuadratic
import BHQ4.Correlation
import BHQ4.WeilKloosterman
import BHQ4.PrimePolyCount

/-!
# General Inseparable Quadratic Correlation and Uniform Root Error Bounds
# (`CP20-Q4 §10`, Generalized Equations (4), (5), and (8))

Over a finite field `K` of characteristic two (`[Field K] [Fintype K] [CharP K 2]`),
for any general inseparable quadratic `Y = A₀ * F ^ 2 + B₀` (`A₀ ≠ 0`, `IsCoprime A₀ B₀`,
`B₀ / A₀` non-square in `RatFunc K`) and any fixed monic modulus `S` containing all prime
factors of the bad modulus `A₀ * wronskian A₀ B₀`, this module applies `BHQ4.weilKloostermanAll_holds`
to the correlation estimates in Section 10.

1. **Admissible boundary class, canonical root mod `L`, and anti-triangular Fourier detector
   (`general_fourier_detector`)**:
   - `corrAdmissibleClass K S f₀ m`: the affine class `{f₀ + S * g : g ∈ lowDegPoly K m}` of exact
     cardinality `q ^ m`, prescribing `F ≡ f₀ (mod S)` and the top `J` coefficients of `F`
     (with `m = n - deg S - J`).
   - `genRootMod A₀ B₀ S f₀ L`: the canonical representative of `(quadRootMod A₀ B₀ L - f₀) / S mod L`,
     yielding large-divisor transposition (`general_large_divisor_iff`) and the `c_h = 1`
     anti-triangular Fourier detector (`general_fourier_detector`).
2. **Referee fix — `O(1)` top-coefficient stability and affine slicing**:
   - `resInf_eq_of_sub_degree_lt`: for monic `M₁, M₂` of equal degree `N` with
     `deg(M₁ - M₂) < N - J` and `deg P < N + J`, `resInf M₁ P = resInf M₂ P`.
   - Combined with `GeneralQuadratic.char2_decomp_sub_degree_lt_iff` and
     `GeneralQuadratic.topCoeffFiber_eq_affine_image`, the second-term Laurent residue
     `resInf (S * A * B) (h * f₀)` is constant on each top-coefficient affine fiber
     `C₀ + lowDegPoly K ((b - J + 1) / 2)`, incurring only an `O_{A₀, S, J}(1)` completion
     codimension cost (completely fixing the misleading `q^{O(d+1)}` remark in `CP20-Q4 §10`).
3. **Unconditional general two-factor correlation bound (`general_correlation_bound_eq5`)**:
   - Combines `GeneralQuadratic.general_reciprocal_identity`,
     `GeneralQuadratic.general_reciprocal_second_term_resInf`, `Correlation.bad_D_count_bound`,
     `Correlation.fourierCoeffMod_crt_kloosterman_bound`,
     `Correlation.affine_mod_completion_bound`, and `BHQ4.weilKloostermanAll_holds`.
4. **Unconditional general uniform single-factor root error bound
   (`general_uniform_root_error_eq8`)**.
-/

noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid

namespace BHQ4

/-! ### 1. Admissible boundary class, canonical root mod `L`, and Fourier detector -/

section GeneralFourierDetector

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- Predicate expressing that a monic modulus `S` contains every irreducible factor of the
bad modulus `A₀ * wronskian A₀ B₀`. -/
def BadModulusContains (A₀ B₀ S : K[X]) : Prop :=
  ∀ P : K[X], Irreducible P → P ∣ A₀ * wronskian A₀ B₀ → P ∣ S

omit [Fintype K] [CharP K 2] in
/-- If `S` contains all prime factors of `A₀ * wronskian A₀ B₀` and `IsCoprime L S`,
then `IsCoprime L A₀`. -/
theorem isCoprime_A0_of_isCoprime_S {A₀ B₀ S L : K[X]}
    (hSmon : S.Monic) (hSbad : BadModulusContains A₀ B₀ S) (hcop : IsCoprime L S) :
    IsCoprime L A₀ := by
  rw [isCoprime_iff_no_irreducible_common_factor (Or.inr hSmon.ne_zero)] at hcop
  by_cases hA₀ : A₀ = 0
  · subst hA₀
    have hL0 : L ≠ 0 := by
      intro h0; subst h0
      have hunit : IsUnit S := by
        rw [← isCoprime_zero_left]
        exact (isCoprime_iff_no_irreducible_common_factor (Or.inr hSmon.ne_zero)).mpr hcop
      have hbad : ∀ P : K[X], Irreducible P → P ∣ 0 → P ∣ S := by
        intro P hP _
        exact hSbad P hP (by simp)
      have hXS : X ∣ S := hbad X irreducible_X (dvd_zero X)
      exact irreducible_X.not_isUnit (isUnit_of_dvd_unit hXS hunit)
    rw [isCoprime_iff_no_irreducible_common_factor (Or.inl hL0)]
    intro P hP ⟨hPL, _⟩
    exact hcop P hP ⟨hPL, hSbad P hP (by simp)⟩
  · rw [isCoprime_iff_no_irreducible_common_factor (Or.inr hA₀)]
    intro P hP ⟨hPL, hPA⟩
    exact hcop P hP ⟨hPL, hSbad P hP (dvd_mul_of_dvd_left hPA _)⟩

omit [Fintype K] [CharP K 2] in
/-- If `S` contains all prime factors of `A₀ * wronskian A₀ B₀` and `IsCoprime S M`,
then `IsCoprime (A₀ * S ^ 2) M`. -/
theorem isCoprime_w_of_isCoprime_S {A₀ B₀ S M : K[X]}
    (hSmon : S.Monic) (hSbad : BadModulusContains A₀ B₀ S) (hcop : IsCoprime S M) :
    IsCoprime (A₀ * S ^ 2) M := by
  have hA : IsCoprime A₀ M := (isCoprime_A0_of_isCoprime_S hSmon hSbad hcop.symm).symm
  exact hA.mul_left (hcop.pow_left)

omit [CharP K 2] in
/-- Admissible boundary class `F = f₀ + S * g` with `g ∈ lowDegPoly K m`,
fixing `F ≡ f₀ (mod S)` and the top coefficients of `F` above `deg S + m`. -/
def corrAdmissibleClass (K : Type) [Field K] [Fintype K] (S f₀ : K[X]) (m : ℕ) : Finset K[X] :=
  (lowDegPoly K m).image fun g => f₀ + S * g

omit [CharP K 2] in
theorem mem_corrAdmissibleClass {S f₀ : K[X]} {m : ℕ} {F : K[X]} :
    F ∈ corrAdmissibleClass K S f₀ m ↔ ∃ g ∈ lowDegPoly K m, F = f₀ + S * g := by
  simp only [corrAdmissibleClass, Finset.mem_image, eq_comm]

omit [CharP K 2] in
theorem card_corrAdmissibleClass {S : K[X]} (hS : S ≠ 0) (f₀ : K[X]) (m : ℕ) :
    (corrAdmissibleClass K S f₀ m).card = Fintype.card K ^ m := by
  have hinj : Function.Injective (fun g : K[X] => f₀ + S * g) := by
    intro g₁ g₂ h
    exact mul_left_cancel₀ hS (add_left_cancel h)
  rw [corrAdmissibleClass, Finset.card_image_of_injective _ hinj, card_lowDegPoly]

/-- Canonical root representative in the `g`-variable modulo `L`:
`genRootMod A₀ B₀ S f₀ L = ((quadRootMod A₀ B₀ L - f₀) * modInv L S) % L`. -/
def genRootMod (A₀ B₀ S f₀ L : K[X]) : K[X] :=
  ((quadRootMod A₀ B₀ L - f₀) * modInv L S) % L

theorem genRootMod_degree_lt {A₀ B₀ S f₀ L : K[X]} (hL : L.Monic) :
    (genRootMod A₀ B₀ S f₀ L).degree < L.degree :=
  Polynomial.degree_mod_lt _ hL.ne_zero

theorem genRootMod_mem_lowDegPoly {A₀ B₀ S f₀ L : K[X]} (hL : L.Monic) :
    genRootMod A₀ B₀ S f₀ L ∈ lowDegPoly K L.natDegree := by
  rw [mem_lowDegPoly, ← degree_eq_natDegree hL.ne_zero]
  exact genRootMod_degree_lt hL

/-- Congruence linking `genRootMod A₀ B₀ S f₀ L` to `quadRootMod A₀ B₀ L`:
`L ∣ (f₀ + S * genRootMod A₀ B₀ S f₀ L - quadRootMod A₀ B₀ L)`. -/
theorem genRootMod_cong {A₀ B₀ S f₀ L : K[X]}
    (_hL : L.Monic) (hcopS : IsCoprime L S) :
    L ∣ (f₀ + S * genRootMod A₀ B₀ S f₀ L - quadRootMod A₀ B₀ L) := by
  set T := quadRootMod A₀ B₀ L - f₀
  have hmod : L ∣ (T * modInv L S - genRootMod A₀ B₀ S f₀ L) := by
    refine ⟨(T * modInv L S) / L, ?_⟩
    have h := EuclideanDomain.div_add_mod (T * modInv L S) L
    exact (eq_sub_of_add_eq h).symm
  have hinv : L ∣ (S * modInv L S - 1) := dvd_mul_modInv_sub_one hcopS
  have hid : f₀ + S * genRootMod A₀ B₀ S f₀ L - quadRootMod A₀ B₀ L =
      T * (S * modInv L S - 1) - S * (T * modInv L S - genRootMod A₀ B₀ S f₀ L) := by
    dsimp only [T]; ring
  rw [hid]
  exact dvd_sub (dvd_mul_of_dvd_right hinv T) (dvd_mul_of_dvd_right hmod S)

/-- Congruence characterization of `L ∣ (A₀ * (f₀ + S * g) ^ 2 + B₀)` via `genRootMod`. -/
theorem dvd_quad_admissible_iff_dvd_sub_genRootMod {A₀ B₀ S f₀ L : K[X]}
    (hL : L.Monic) (hsq : Squarefree L) (hcopA : IsCoprime L A₀) (hcopS : IsCoprime L S)
    (g : K[X]) :
    L ∣ (A₀ * (f₀ + S * g) ^ 2 + B₀) ↔ L ∣ (g - genRootMod A₀ B₀ S f₀ L) := by
  rw [dvd_quad_iff_dvd_sub_quadRootMod hL hsq hcopA (f₀ + S * g)]
  have hcong := genRootMod_cong (A₀ := A₀) (B₀ := B₀) (f₀ := f₀) hL hcopS
  have hid : f₀ + S * g - quadRootMod A₀ B₀ L =
      S * (g - genRootMod A₀ B₀ S f₀ L) +
        (f₀ + S * genRootMod A₀ B₀ S f₀ L - quadRootMod A₀ B₀ L) := by ring
  rw [hid]
  constructor
  · intro h
    have hmul : L ∣ S * (g - genRootMod A₀ B₀ S f₀ L) := by
      have hsub := dvd_sub h hcong
      rwa [add_sub_cancel_right] at hsub
    exact hcopS.dvd_of_dvd_mul_left hmul
  · intro h
    exact dvd_add (dvd_mul_of_dvd_right h S) hcong

/-- Predicate recording whether the canonical root `genRootMod A₀ B₀ S f₀ L` lies in
`lowDegPoly K m` (equivalently, whether the CRT lift falls in `corrAdmissibleClass K S f₀ m`). -/
def genRootInClass (A₀ B₀ S f₀ : K[X]) (m : ℕ) (L : K[X]) : Prop :=
  genRootMod A₀ B₀ S f₀ L ∈ lowDegPoly K m

/-- Indicator `0/1` of `genRootInClass A₀ B₀ S f₀ m L`. -/
def genIndicator (A₀ B₀ S f₀ : K[X]) (m : ℕ) (L : K[X]) : ℤ :=
  if genRootInClass A₀ B₀ S f₀ m L then 1 else 0

/-- **Large-divisor transposition for general `Y = A₀ F² + B₀` on `corrAdmissibleClass K S f₀ m`:**
when `L` is monic, squarefree, coprime to `A₀` and `S`, and `L.natDegree = m + d` (`d ≥ 1`),
`F` lies in `corrAdmissibleClass K S f₀ m` and satisfies `L ∣ (A₀ * F ^ 2 + B₀)` iff
`F = f₀ + S * genRootMod A₀ B₀ S f₀ L` and `genRootInClass A₀ B₀ S f₀ m L`. -/
theorem general_large_divisor_iff {A₀ B₀ S f₀ L F : K[X]} {m d : ℕ}
    (hd : 1 ≤ d) (hL : L.Monic) (hsq : Squarefree L)
    (hcopA : IsCoprime L A₀) (hcopS : IsCoprime L S) (hLdeg : L.natDegree = m + d) :
    L ∣ (A₀ * F ^ 2 + B₀) ∧ F ∈ corrAdmissibleClass K S f₀ m ↔
      F = f₀ + S * genRootMod A₀ B₀ S f₀ L ∧ genRootInClass A₀ B₀ S f₀ m L := by
  constructor
  · rintro ⟨hdvd, hFmem⟩
    obtain ⟨g, hg, rfl⟩ := mem_corrAdmissibleClass.mp hFmem
    have hLg : L ∣ (g - genRootMod A₀ B₀ S f₀ L) :=
      (dvd_quad_admissible_iff_dvd_sub_genRootMod hL hsq hcopA hcopS g).mp hdvd
    have hg_lt : g.degree < L.degree := by
      rw [degree_eq_natDegree hL.ne_zero, hLdeg]
      exact (mem_lowDegPoly.mp hg).trans (by exact_mod_cast (show m < m + d by omega))
    have hdiff_lt : (g - genRootMod A₀ B₀ S f₀ L).degree < L.degree :=
      (degree_sub_le _ _).trans_lt (max_lt hg_lt (genRootMod_degree_lt hL))
    have hgeq : g = genRootMod A₀ B₀ S f₀ L := by
      by_contra hne
      exact (not_le_of_gt hdiff_lt) (degree_le_of_dvd hLg (sub_ne_zero.mpr hne))
    exact ⟨by rw [hgeq], by rwa [genRootInClass, ← hgeq]⟩
  · rintro ⟨rfl, hin⟩
    refine ⟨?_, mem_corrAdmissibleClass.mpr ⟨genRootMod A₀ B₀ S f₀ L, hin, rfl⟩⟩
    rw [dvd_quad_admissible_iff_dvd_sub_genRootMod hL hsq hcopA hcopS]
    simp

/-- Cardinality form of `general_large_divisor_iff`. -/
theorem card_corrAdmissibleClass_large_divisor {A₀ B₀ S f₀ L : K[X]} {m d : ℕ}
    (hd : 1 ≤ d) (hL : L.Monic) (hsq : Squarefree L)
    (hcopA : IsCoprime L A₀) (hcopS : IsCoprime L S) (hLdeg : L.natDegree = m + d) :
    ((corrAdmissibleClass K S f₀ m).filter fun F => L ∣ (A₀ * F ^ 2 + B₀)).card =
      if genRootInClass A₀ B₀ S f₀ m L then 1 else 0 := by
  split_ifs with hR
  · have hfilt : (corrAdmissibleClass K S f₀ m).filter (fun F => L ∣ (A₀ * F ^ 2 + B₀)) =
        {f₀ + S * genRootMod A₀ B₀ S f₀ L} := by
      ext F
      rw [Finset.mem_filter, Finset.mem_singleton, and_comm,
        general_large_divisor_iff hd hL hsq hcopA hcopS hLdeg]
      exact ⟨fun h => h.1, fun h => ⟨h, hR⟩⟩
    rw [hfilt, Finset.card_singleton]
  · have hfilt : (corrAdmissibleClass K S f₀ m).filter (fun F => L ∣ (A₀ * F ^ 2 + B₀)) = ∅ := by
      ext F
      rw [Finset.mem_filter, and_comm,
        general_large_divisor_iff hd hL hsq hcopA hcopS hLdeg]
      simp [hR]
    rw [hfilt, Finset.card_empty]

/-- **Anti-triangular Fourier detector (`general_fourier_detector`, `CP20-Q4 §10` with `c_h = 1`):**
for monic `L` with `L.natDegree = m + d`:
`∑ h ∈ lowDegPoly K d, psi (resInf L (h * genRootMod A₀ B₀ S f₀ L)) = q ^ d * genIndicator ...`. -/
theorem general_fourier_detector {A₀ B₀ S f₀ L : K[X]} {m d : ℕ}
    (hL : L.Monic) (hLdeg : L.natDegree = m + d) :
    ∑ h ∈ lowDegPoly K d, psi (resInf L (h * genRootMod A₀ B₀ S f₀ L)) =
      (Fintype.card K : ℤ) ^ d * genIndicator A₀ B₀ S f₀ m L := by
  have hRdeg : (genRootMod A₀ B₀ S f₀ L).degree < ((m + d : ℕ) : WithBot ℕ) := by
    rw [← hLdeg, ← degree_eq_natDegree hL.ne_zero]
    exact genRootMod_degree_lt hL
  rw [sum_psi_resInf_mul_eq hL hLdeg hRdeg]
  unfold genIndicator genRootInClass
  rw [mem_lowDegPoly]
  split_ifs <;> ring

/-- Removing the `h = 0` frequency from `general_fourier_detector`. -/
theorem general_fourier_detector_sub_one {A₀ B₀ S f₀ L : K[X]} {m d : ℕ}
    (hL : L.Monic) (hLdeg : L.natDegree = m + d) :
    (Fintype.card K : ℤ) ^ d * genIndicator A₀ B₀ S f₀ m L - 1 =
      ∑ h ∈ (lowDegPoly K d).erase 0, psi (resInf L (h * genRootMod A₀ B₀ S f₀ L)) := by
  have hdet := general_fourier_detector (A₀ := A₀) (B₀ := B₀) (S := S) (f₀ := f₀) hL hLdeg
  have hsplit := Finset.add_sum_erase (lowDegPoly K d)
    (fun h => psi (resInf L (h * genRootMod A₀ B₀ S f₀ L))) (zero_mem_lowDegPoly d)
  simp only [zero_mul, resInf_zero, psi_zero] at hsplit
  linarith

end GeneralFourierDetector

/-! ### 2. Top-coefficient `resInf` stability and `lowDegPoly` affine slicing -/

section TopCoeffStability

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- **Exact top-coefficient stability of `resInf`:**
if `M₁, M₂` are monic of equal degree `N`, `J ≤ N`, `(M₁ - M₂).degree < N - J`, and
`P.degree < N + J`, then `resInf M₁ P = resInf M₂ P`. -/
theorem resInf_eq_of_sub_degree_lt {M₁ M₂ P : K[X]} {N J : ℕ}
    (hM₁ : M₁.Monic) (hM₂ : M₂.Monic) (hN₁ : M₁.natDegree = N) (hN₂ : M₂.natDegree = N)
    (hJN : J ≤ N)
    (hsub : (M₁ - M₂).degree < ((N - J : ℕ) : WithBot ℕ))
    (hP : P.degree < ((N + J : ℕ) : WithBot ℕ)) :
    resInf M₁ P = resInf M₂ P := by
  by_cases hJ0 : J = 0
  · subst hJ0
    simp only [add_zero] at hP
    rw [resInf_of_degree_lt hM₁ (hN₁.symm ▸ hP), resInf_of_degree_lt hM₂ (hN₂.symm ▸ hP), hN₁, hN₂]
  · set Q := P / M₁
    set R := P % M₁
    have hdiv : M₁ * Q + R = P := EuclideanDomain.div_add_mod P M₁
    have hRdeg : R.degree < (N : WithBot ℕ) := by
      rw [← hN₁, ← degree_eq_natDegree hM₁.ne_zero]
      exact Polynomial.degree_mod_lt P hM₁.ne_zero
    have hQdeg : Q.degree < (J : WithBot ℕ) := by
      by_cases hQ0 : Q = 0
      · simp [hQ0]
      · have hM₁Q_ne : M₁ * Q ≠ 0 := mul_ne_zero hM₁.ne_zero hQ0
        have hM₁Q_eq : M₁ * Q = P - R := by linear_combination hdiv
        have hlt : (M₁ * Q).degree < ((N + J : ℕ) : WithBot ℕ) := by
          rw [hM₁Q_eq]
          exact (degree_sub_le P R).trans_lt
            (max_lt hP (hRdeg.trans_le (by exact_mod_cast (show N ≤ N + J by omega))))
        have hnat : (M₁ * Q).natDegree < N + J := (natDegree_lt_iff_degree_lt hM₁Q_ne).mpr hlt
        rw [natDegree_mul hM₁.ne_zero hQ0, hN₁] at hnat
        rw [degree_eq_natDegree hQ0]
        exact_mod_cast (show Q.natDegree < J by omega)
    set E := (M₁ - M₂) * Q
    have hEdeg_lt_pred : E.degree < ((N - 1 : ℕ) : WithBot ℕ) := by
      by_cases hE0 : E = 0
      · simp [hE0]
      · have h1 : M₁ - M₂ ≠ 0 := left_ne_zero_of_mul hE0
        have h2 : Q ≠ 0 := right_ne_zero_of_mul hE0
        have hn1 : (M₁ - M₂).natDegree < N - J := (natDegree_lt_iff_degree_lt h1).mpr hsub
        have hn2 : Q.natDegree < J := (natDegree_lt_iff_degree_lt h2).mpr hQdeg
        rw [degree_eq_natDegree hE0, natDegree_mul h1 h2]
        exact_mod_cast (show (M₁ - M₂).natDegree + Q.natDegree < N - 1 by omega)
    have hEdeg : E.degree < (N : WithBot ℕ) :=
      hEdeg_lt_pred.trans_le (by exact_mod_cast (Nat.sub_le N 1))
    have hEcoeff : E.coeff (N - 1) = 0 :=
      (degree_lt_iff_coeff_zero E (N - 1)).mp hEdeg_lt_pred (N - 1) le_rfl
    have hres₁ : resInf M₁ P = R.coeff (N - 1) := by
      symm
      rw [← atInfinity_iff_eq_resInf hM₁.ne_zero]
      refine ⟨R, ⟨Q, by linear_combination -hdiv⟩, hN₁.symm ▸ hRdeg, ?_⟩
      rw [hM₁.leadingCoeff, one_mul, hN₁]
    have hres₂ : resInf M₂ P = (R + E).coeff (N - 1) := by
      symm
      rw [← atInfinity_iff_eq_resInf hM₂.ne_zero]
      refine ⟨R + E, ⟨Q, ?_⟩, ?_, ?_⟩
      · dsimp only [E]; linear_combination -hdiv
      · rw [hN₂]
        exact (degree_add_le R E).trans_lt (max_lt hRdeg hEdeg)
      · rw [hM₂.leadingCoeff, one_mul, hN₂]
    rw [hres₁, hres₂, coeff_add, hEcoeff, add_zero]

/-- **Referee fix — constancy of the second-term residue `resInf (S * (A * B)) (h * f₀)`
on each top-coefficient affine fiber `C₀ + lowDegPoly K ((b - J + 1) / 2)`:**
uses `GeneralQuadratic.char2_decomp_sub_degree_lt_iff` (and `topCoeffFiber_eq_affine_image`). -/
theorem resInf_second_term_const_on_fiber {S A D C₀ g_lo h f₀ : K[X]} {b J : ℕ}
    (hSmon : S.Monic) (hAmon : A.Monic) (hDbox : D ∈ coordDBox K b)
    (hC₀box : C₀ ∈ coordCBox K b) (hCbox : C₀ + g_lo ∈ coordCBox K b)
    (hJb : J ≤ b) (hg : g_lo ∈ lowDegPoly K ((b - J + 1) / 2))
    (hdeg_hf : (h * f₀).degree < (((S * A).natDegree + b + J : ℕ) : WithBot ℕ)) :
    resInf (S * (A * ((C₀ + g_lo) ^ 2 + X * D ^ 2))) (h * f₀) =
      resInf (S * (A * (C₀ ^ 2 + X * D ^ 2))) (h * f₀) := by
  set B₁ := (C₀ + g_lo) ^ 2 + X * D ^ 2
  set B₀ := C₀ ^ 2 + X * D ^ 2
  obtain ⟨hB₁mon, hB₁deg⟩ := CP20.Divisor.mem_monics.mp (char2_decomp_mem_monics hCbox hDbox)
  obtain ⟨hB₀mon, hB₀deg⟩ := CP20.Divisor.mem_monics.mp (char2_decomp_mem_monics hC₀box hDbox)
  have hSAmon : (S * A).Monic := hSmon.mul hAmon
  have hM₁ : (S * (A * B₁)).Monic := by
    rw [← mul_assoc]; exact hSAmon.mul hB₁mon
  have hM₀ : (S * (A * B₀)).Monic := by
    rw [← mul_assoc]; exact hSAmon.mul hB₀mon
  set N := (S * A).natDegree + b
  have hN₁ : (S * (A * B₁)).natDegree = N := by
    rw [← mul_assoc, hSAmon.natDegree_mul hB₁mon, hB₁deg]
  have hN₀ : (S * (A * B₀)).natDegree = N := by
    rw [← mul_assoc, hSAmon.natDegree_mul hB₀mon, hB₀deg]
  have hBdiff : (B₁ - B₀).degree < ((b - J : ℕ) : WithBot ℕ) := by
    rw [char2_decomp_sub_degree_lt_iff (C₀ + g_lo) C₀ D (b - J), add_sub_cancel_left]
    exact mem_lowDegPoly.mp hg
  have hMdiff : (S * (A * B₁) - S * (A * B₀)).degree < ((N - J : ℕ) : WithBot ℕ) := by
    have hfac : S * (A * B₁) - S * (A * B₀) = (S * A) * (B₁ - B₀) := by ring
    rw [hfac]
    by_cases h0 : B₁ - B₀ = 0
    · simp [h0]
    · have hlt : (B₁ - B₀).natDegree < b - J := (natDegree_lt_iff_degree_lt h0).mpr hBdiff
      rw [degree_eq_natDegree (mul_ne_zero hSAmon.ne_zero h0),
        natDegree_mul hSAmon.ne_zero h0]
      exact_mod_cast (show (S * A).natDegree + (B₁ - B₀).natDegree < N - J by omega)
  exact resInf_eq_of_sub_degree_lt hM₁ hM₀ hN₁ hN₀ (by omega) hMdiff hdeg_hf

omit [CharP K 2] in
/-- Exact identity `coordCDim b = (b + 1) / 2`. -/
theorem coordCDim_eq_add_one_div_two (b : ℕ) : coordCDim b = (b + 1) / 2 := by
  unfold coordCDim
  split_ifs with he
  · obtain ⟨k, rfl⟩ := he; omega
  · rw [Nat.not_even_iff_odd] at he
    obtain ⟨k, rfl⟩ := he; omega

omit [CharP K 2] in
/-- Exact affine slicing of `lowDegPoly K m₂` along `lowDegPoly K m₁` for `m₁ ≤ m₂`:
`∑ g ∈ lowDegPoly K m₂, F g = ∑ u ∈ lowDegPoly K (m₂ - m₁), ∑ v ∈ lowDegPoly K m₁, F (u * X ^ m₁ + v)`. -/
theorem sum_lowDegPoly_split {M : Type*} [AddCommMonoid M] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (F : K[X] → M) :
    ∑ g ∈ lowDegPoly K m₂, F g =
      ∑ u ∈ lowDegPoly K (m₂ - m₁), ∑ v ∈ lowDegPoly K m₁, F (u * X ^ m₁ + v) := by
  rw [← Finset.sum_product']
  symm
  let φ : K[X] × K[X] → K[X] := fun p => p.1 * X ^ m₁ + p.2
  have hmaps : ∀ p ∈ lowDegPoly K (m₂ - m₁) ×ˢ lowDegPoly K m₁, φ p ∈ lowDegPoly K m₂ := by
    intro p hp
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
    rw [mem_lowDegPoly] at hu hv ⊢
    refine (degree_add_le _ _).trans_lt (max_lt ?_ (hv.trans_le (by exact_mod_cast hm)))
    by_cases hu0 : p.1 = 0
    · simp [hu0]
    · have hunat : p.1.natDegree < m₂ - m₁ := (natDegree_lt_iff_degree_lt hu0).mpr hu
      rw [degree_eq_natDegree (mul_ne_zero hu0 (pow_ne_zero m₁ X_ne_zero)),
        natDegree_mul_X_pow m₁ hu0]
      exact_mod_cast (show p.1.natDegree + m₁ < m₂ by omega)
  have hinj : Set.InjOn φ ↑(lowDegPoly K (m₂ - m₁) ×ˢ lowDegPoly K m₁) := by
    rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ heq
    have hv₁ := (Finset.mem_product.mp h₁).2
    have hv₂ := (Finset.mem_product.mp h₂).2
    have hdiff : (u₁ - u₂) * X ^ m₁ = v₂ - v₁ := by
      dsimp only [φ] at heq; linear_combination heq
    have hu_eq : u₁ = u₂ := by
      by_contra hne
      have hne0 : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne
      have hdeg_lhs : ((u₁ - u₂) * X ^ m₁).degree ≥ (m₁ : WithBot ℕ) := by
        rw [degree_eq_natDegree (mul_ne_zero hne0 (pow_ne_zero m₁ X_ne_zero)),
          natDegree_mul_X_pow m₁ hne0]
        exact_mod_cast Nat.le_add_left m₁ (u₁ - u₂).natDegree
      have hdeg_rhs : (v₂ - v₁).degree < (m₁ : WithBot ℕ) :=
        (degree_sub_le _ _).trans_lt (max_lt (mem_lowDegPoly.mp hv₂) (mem_lowDegPoly.mp hv₁))
      rw [hdiff] at hdeg_lhs
      exact not_lt_of_ge hdeg_lhs hdeg_rhs
    subst hu_eq
    have hv_eq : v₁ = v₂ := by dsimp only [φ] at heq; exact add_left_cancel heq
    exact Prod.ext rfl hv_eq
  have hcard : (lowDegPoly K (m₂ - m₁) ×ˢ lowDegPoly K m₁).card = (lowDegPoly K m₂).card := by
    rw [Finset.card_product, card_lowDegPoly, card_lowDegPoly, card_lowDegPoly, ← pow_add,
      Nat.sub_add_cancel hm]
  have himage : (lowDegPoly K (m₂ - m₁) ×ˢ lowDegPoly K m₁).image φ = lowDegPoly K m₂ := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro g hg
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hg
      exact hmaps p hp
    · rw [Finset.card_image_of_injOn hinj, hcard]
  rw [← himage, Finset.sum_image hinj]

end TopCoeffStability

/-! ### 3. General reciprocal quotient, local CRT splitting, and fixed-`D` correlation bound -/

section FixedDGeneralCorrelation

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- General correlation factor `genCorrFactor A₀ B₀ S f₀ A h B : ℝ` supported on
`Squarefree (A * B) ∧ IsCoprime (A * B) S`. -/
def genCorrFactor (A₀ B₀ S f₀ A h B : K[X]) : ℝ :=
  if Squarefree (A * B) ∧ IsCoprime (A * B) S then
    (psi (resInf (A * B) (h * genRootMod A₀ B₀ S f₀ (A * B))) : ℝ)
  else 0

theorem abs_genCorrFactor_le_one (A₀ B₀ S f₀ A h B : K[X]) :
    |genCorrFactor A₀ B₀ S f₀ A h B| ≤ 1 := by
  unfold genCorrFactor
  split_ifs
  · rcases psi_eq_one_or_neg_one (resInf (A * B) (h * genRootMod A₀ B₀ S f₀ (A * B))) with h1 | h1 <;>
      simp [h1]
  · simp

/-- First-term root representative modulo `L`: `(quadRootMod A₀ B₀ L * modInv L S) % L`. -/
private def firstRootMod (A₀ B₀ S L : K[X]) : K[X] :=
  (quadRootMod A₀ B₀ L * modInv L S) % L

/-- Second-term root representative modulo `L`: `(f₀ * modInv L S) % L`. -/
private def secondRootMod (S f₀ L : K[X]) : K[X] :=
  (f₀ * modInv L S) % L

/-- Splitting `genRootMod A₀ B₀ S f₀ L ≡ firstRootMod A₀ B₀ S L + secondRootMod S f₀ L (mod L)`
in characteristic 2. -/
private theorem dvd_genRootMod_sub_split {A₀ B₀ S f₀ L : K[X]} :
    L ∣ (genRootMod A₀ B₀ S f₀ L - (firstRootMod A₀ B₀ S L + secondRootMod S f₀ L)) := by
  unfold genRootMod firstRootMod secondRootMod
  rw [dvd_sub_iff_mod_eq]
  have h1 : (quadRootMod A₀ B₀ L - f₀) * modInv L S =
      quadRootMod A₀ B₀ L * modInv L S + f₀ * modInv L S := by
    rw [CharTwo.sub_eq_add, add_mul]
  rw [h1]
  rw [← dvd_sub_iff_mod_eq]
  set P₁ := quadRootMod A₀ B₀ L * modInv L S
  set P₂ := f₀ * modInv L S
  have hL1 : L ∣ (P₁ - P₁ % L) := by
    refine ⟨P₁ / L, ?_⟩; have h := EuclideanDomain.div_add_mod P₁ L; linear_combination -h
  have hL2 : L ∣ (P₂ - P₂ % L) := by
    refine ⟨P₂ / L, ?_⟩; have h := EuclideanDomain.div_add_mod P₂ L; linear_combination -h
  have hLsum : L ∣ ((P₁ + P₂) % L - (P₁ + P₂)) := by
    refine ⟨-((P₁ + P₂) / L), ?_⟩
    have h := EuclideanDomain.div_add_mod (P₁ + P₂) L; linear_combination h
  have hid : (P₁ + P₂) % L - (P₁ % L + P₂ % L) =
      ((P₁ + P₂) % L - (P₁ + P₂)) + (P₁ - P₁ % L) + (P₂ - P₂ % L) := by ring
  rw [hid]
  exact dvd_add (dvd_add hLsum hL1) hL2

omit [Fintype K] [CharP K 2] in
/-- Second-term quotient `Q₂ = (secondRootMod S f₀ L * S - f₀) / L` satisfies the exact identity
`secondRootMod S f₀ L * S - f₀ = L * Q₂` when `IsCoprime L S`. -/
private theorem secondRootMod_mul_S_sub_f0 {S f₀ L : K[X]}
    (hL : L.Monic) (hcopS : IsCoprime L S) :
    let R₂ := secondRootMod S f₀ L
    let Q₂ := (R₂ * S - f₀) / L
    R₂ * S - f₀ = L * Q₂ := by
  intro R₂ Q₂
  have hmod : L ∣ (f₀ * modInv L S - R₂) := by
    refine ⟨(f₀ * modInv L S) / L, ?_⟩
    have h := EuclideanDomain.div_add_mod (f₀ * modInv L S) L
    dsimp only [R₂, secondRootMod]
    linear_combination -h
  have hinv : L ∣ (S * modInv L S - 1) := dvd_mul_modInv_sub_one hcopS
  have hdvd : L ∣ (R₂ * S - f₀) := by
    have hid : R₂ * S - f₀ =
        f₀ * (S * modInv L S - 1) - S * (f₀ * modInv L S - R₂) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hinv f₀) (dvd_mul_of_dvd_right hmod S)
  exact (EuclideanDomain.mul_div_cancel' hL.ne_zero hdvd).symm

/-- General reciprocal quotient lemma for the first term `firstRootMod A₀ B₀ S (A * B)`,
directly invoking `GeneralQuadratic.general_reciprocal_identity` with `(A₀ * S^2, B₀, S * u₀, S * v₀)`. -/
private theorem exists_general_reciprocal_quotient
    {b d t : ℕ} {A₀ B₀ u₀ v₀ S A h D Cpoly Astar Q_A w₀ J : K[X]} {cw cD : K}
    (hdecomp : A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2)
    (hSmon : S.Monic) (hSbad : BadModulusContains A₀ B₀ S)
    (hAmon : A.Monic) (hAsq : Squarefree A) (hAcopS : IsCoprime A S)
    (hh : h ∈ lowDegPoly K d)
    (hD : D ∈ goodDSet K b t) (hCbox : Cpoly ∈ coordCBox K b)
    (hgap : d + t + max (S * u₀).natDegree (S * v₀).natDegree < 2 * (b / 2))
    (hcw0 : cw ≠ 0) (hcD0 : cD ≠ 0)
    (_hw_eq : A₀ * S ^ 2 = C cw * w₀)
    (hAstarMon : Astar.Monic) (hJmon : J.Monic)
    (hAQ : A * Q_A = Astar)
    (hden_eq : A * (A₀ * S ^ 2) * D * Q_A = C (cw * cD) * J)
    (hsupp : Squarefree (A * (Cpoly ^ 2 + X * D ^ 2)) ∧
      IsCoprime (A * (Cpoly ^ 2 + X * D ^ 2)) S) :
    let w := A₀ * S ^ 2
    let u := S * u₀
    let v := S * v₀
    let R₁ := firstRootMod A₀ B₀ S (A * (Cpoly ^ 2 + X * D ^ 2))
    let R₁A := firstRootMod A₀ B₀ S A
    ∃ Q₁ : K[X],
      R₁ * w * D - u * D - v * Cpoly = (Cpoly ^ 2 + X * D ^ 2) * Q₁ ∧
      (A * w * D) ∣ ((Cpoly ^ 2 + X * D ^ 2) * Q₁ - (R₁A * w * D - u * D - v * Cpoly)) ∧
      D ∣ (Cpoly * Q₁ - v) ∧
      resInf (A * (Cpoly ^ 2 + X * D ^ 2)) (h * R₁) =
        resInf J (C (cw * cD)⁻¹ * (h * Q_A * Q₁)) := by
  intro w u v R₁ R₁A
  obtain ⟨hDbox, hD0, hDdeg_ge, _⟩ := mem_goodDSet_iff.mp hD
  set B : K[X] := Cpoly ^ 2 + X * D ^ 2
  obtain ⟨hBmon, hBdeg⟩ := CP20.Divisor.mem_monics.mp (char2_decomp_mem_monics hCbox hDbox)
  have hABmon : (A * B).Monic := hAmon.mul hBmon
  have hABcopA0 : IsCoprime (A * B) A₀ :=
    isCoprime_A0_of_isCoprime_S hSmon hSbad hsupp.2
  have hAcopA0 : IsCoprime A A₀ :=
    isCoprime_A0_of_isCoprime_S hSmon hSbad hAcopS
  have hw0_ne : w ≠ 0 := by
    intro h0
    dsimp only [w] at h0
    have hJ0 : C (cw * cD) * J = 0 := by
      rw [← hden_eq, h0]; ring
    exact hJmon.ne_zero ((mul_eq_zero.mp hJ0).resolve_left (C_ne_zero.mpr (mul_ne_zero hcw0 hcD0)))
  -- Congruence `A * B ∣ (S * R₁ - quadRootMod A₀ B₀ (A * B))` and similarly for `A`
  have hSR₁_cong : (A * B) ∣ (S * R₁ - quadRootMod A₀ B₀ (A * B)) := by
    have hmod : (A * B) ∣ (quadRootMod A₀ B₀ (A * B) * modInv (A * B) S - R₁) := by
      refine ⟨(quadRootMod A₀ B₀ (A * B) * modInv (A * B) S) / (A * B), ?_⟩
      have hdiv := EuclideanDomain.div_add_mod (quadRootMod A₀ B₀ (A * B) * modInv (A * B) S) (A * B)
      dsimp only [R₁, firstRootMod]
      linear_combination -hdiv
    have hinv : (A * B) ∣ (S * modInv (A * B) S - 1) := dvd_mul_modInv_sub_one hsupp.2
    have hid : S * R₁ - quadRootMod A₀ B₀ (A * B) =
        quadRootMod A₀ B₀ (A * B) * (S * modInv (A * B) S - 1) -
          S * (quadRootMod A₀ B₀ (A * B) * modInv (A * B) S - R₁) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hinv _) (dvd_mul_of_dvd_right hmod S)
  have hSR₁A_cong : A ∣ (S * R₁A - quadRootMod A₀ B₀ A) := by
    have hmod : A ∣ (quadRootMod A₀ B₀ A * modInv A S - R₁A) := by
      refine ⟨(quadRootMod A₀ B₀ A * modInv A S) / A, ?_⟩
      have hdiv := EuclideanDomain.div_add_mod (quadRootMod A₀ B₀ A * modInv A S) A
      dsimp only [R₁A, firstRootMod]
      linear_combination -hdiv
    have hinv : A ∣ (S * modInv A S - 1) := dvd_mul_modInv_sub_one hAcopS
    have hid : S * R₁A - quadRootMod A₀ B₀ A =
        quadRootMod A₀ B₀ A * (S * modInv A S - 1) -
          S * (quadRootMod A₀ B₀ A * modInv A S - R₁A) := by ring
    rw [hid]
    exact dvd_sub (dvd_mul_of_dvd_right hinv _) (dvd_mul_of_dvd_right hmod S)
  -- Verify `A * B ∣ (w * R₁ ^ 2 + B₀)` (since `w = A₀ * S^2`)
  have hroot_R₁ : (A * B) ∣ (w * R₁ ^ 2 + B₀) := by
    have hRstar_dvd : (A * B) ∣ (A₀ * (quadRootMod A₀ B₀ (A * B)) ^ 2 + B₀) :=
      quadRootMod_dvd hABmon hsupp.1 hABcopA0
    have hid : w * R₁ ^ 2 + B₀ =
        A₀ * (S * R₁ - quadRootMod A₀ B₀ (A * B)) ^ 2 +
          (A₀ * (quadRootMod A₀ B₀ (A * B)) ^ 2 + B₀) := by
      rw [CharTwo.sub_eq_add, CharTwo.add_sq, mul_pow]
      have h2 : A₀ * (quadRootMod A₀ B₀ (A * B)) ^ 2 + A₀ * (quadRootMod A₀ B₀ (A * B)) ^ 2 = 0 :=
        CharTwo.add_self_eq_zero _
      dsimp only [w]
      linear_combination -h2
    rw [hid]
    have hsq1 : (A * B) ∣ (S * R₁ - quadRootMod A₀ B₀ (A * B)) ^ 2 :=
      (dvd_pow_self (A * B) (by decide : 2 ≠ 0)).trans (pow_dvd_pow_of_dvd hSR₁_cong 2)
    exact dvd_add (dvd_mul_of_dvd_right hsq1 A₀) hRstar_dvd
  -- Verify `A ∣ (R₁ - R₁A)`
  have hA_diff : A ∣ (R₁ - R₁A) := by
    have hA_quad : A ∣ (A₀ * (quadRootMod A₀ B₀ (A * B)) ^ 2 + B₀) :=
      (dvd_mul_right A B).trans (quadRootMod_dvd hABmon hsupp.1 hABcopA0)
    have hA_Rstar : A ∣ (quadRootMod A₀ B₀ (A * B) - quadRootMod A₀ B₀ A) :=
      (dvd_quad_iff_dvd_sub_quadRootMod hAmon hAsq hAcopA0 _).mp hA_quad
    have hA_Sdiff : A ∣ S * (R₁ - R₁A) := by
      have hid : S * (R₁ - R₁A) =
          (S * R₁ - quadRootMod A₀ B₀ (A * B)) - (S * R₁A - quadRootMod A₀ B₀ A) +
            (quadRootMod A₀ B₀ (A * B) - quadRootMod A₀ B₀ A) := by ring
      rw [hid]
      exact dvd_add (dvd_sub ((dvd_mul_right A B).trans hSR₁_cong) hSR₁A_cong) hA_Rstar
    exact hAcopS.dvd_of_dvd_mul_left hA_Sdiff
  -- Scaled decomposition `w * B₀ = u ^ 2 + X * v ^ 2`
  have hdecomp_scaled : w * B₀ = u ^ 2 + X * v ^ 2 := by
    dsimp only [w, u, v]
    rw [mul_pow, mul_pow]
    calc
      A₀ * S ^ 2 * B₀ = S ^ 2 * (A₀ * B₀) := by ring
      _ = S ^ 2 * (u₀ ^ 2 + X * v₀ ^ 2) := by rw [hdecomp]
      _ = S ^ 2 * u₀ ^ 2 + X * (S ^ 2 * v₀ ^ 2) := by ring
  have hcop_w1 : IsCoprime (A * B) (w * 1) := by
    rw [mul_one]
    exact (isCoprime_w_of_isCoprime_S hSmon hSbad hsupp.2.symm).symm
  -- Invoke `GeneralQuadratic.general_reciprocal_identity` with `(w, B₀, u, v, S := 1)`
  obtain ⟨Q₁, hQ₁_eq, hQ₁_modAwD, _, _, hQ₁_modD⟩ :=
    general_reciprocal_identity (A₀ := w) (B₀ := B₀) (u₀ := u) (v₀ := v) (S := 1)
      (A := A) (B := B) (C := Cpoly) (D := D) (R := R₁) (R_A := R₁A)
      hdecomp_scaled rfl hBmon.ne_zero hsupp.1 hcop_w1 hroot_R₁ hA_diff
  simp only [mul_one, one_mul] at hQ₁_eq hQ₁_modAwD hQ₁_modD
  -- Residue transfer `resInf (A * B) (h * R₁) = resInf J (C (cw * cD)⁻¹ * (h * Q_A * Q₁))`
  have hres_eq : resInf (A * B) (h * R₁) = resInf J (C (cw * cD)⁻¹ * (h * Q_A * Q₁)) := by
    have hAwD0 : A * w * D ≠ 0 := mul_ne_zero (mul_ne_zero hAmon.ne_zero hw0_ne) hD0
    have hABwD0 : A * B * (w * D) ≠ 0 := mul_ne_zero hABmon.ne_zero (mul_ne_zero hw0_ne hD0)
    have hsum_res :
        resInf (A * B) (h * R₁) + resInf (A * w * D) (h * Q₁) =
          resInf (A * B * (w * D)) (h * (u * D + v * Cpoly)) := by
      have h1 : resInf (A * B) (h * R₁) = resInf (A * B * (w * D)) (h * R₁ * (w * D)) :=
        (resInf_mul_right hABmon.ne_zero (mul_ne_zero hw0_ne hD0) (h * R₁)).symm
      have h2 : resInf (A * w * D) (h * Q₁) = resInf (A * B * (w * D)) (h * Q₁ * B) := by
        rw [show A * B * (w * D) = A * w * D * B by ring]
        exact (resInf_mul_right hAwD0 hBmon.ne_zero (h * Q₁)).symm
      rw [h1, h2, ← resInf_add hABwD0]
      congr 1
      have hmid : R₁ * w * D + Q₁ * B = u * D + v * Cpoly := by
        have h0 := hQ₁_eq
        rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add] at h0
        have hadd : (R₁ * w * D + u * D + v * Cpoly) + B * Q₁ = 0 := by
          rw [h0, CharTwo.add_self_eq_zero]
        have hsum0 : (R₁ * w * D + Q₁ * B) + (u * D + v * Cpoly) = 0 := by
          linear_combination hadd
        have := eq_neg_of_add_eq_zero_left hsum0
        rwa [CharTwo.neg_eq] at this
      calc
        h * R₁ * (w * D) + h * Q₁ * B = h * (R₁ * w * D + Q₁ * B) := by ring
        _ = h * (u * D + v * Cpoly) := by rw [hmid]
    have hzero : resInf (A * B * (w * D)) (h * (u * D + v * Cpoly)) = 0 := by
      refine resInf_eq_zero_of_degree_add_one_lt hABwD0 ?_
      by_cases hnum0 : h * (u * D + v * Cpoly) = 0
      · rw [hnum0, degree_zero, degree_eq_natDegree hABwD0]
        exact WithBot.bot_lt_coe _
      · have hh0 : h ≠ 0 := left_ne_zero_of_mul hnum0
        have hmid0 : u * D + v * Cpoly ≠ 0 := right_ne_zero_of_mul hnum0
        have hh_lt : h.natDegree < d := (natDegree_lt_iff_degree_lt hh0).mpr (mem_lowDegPoly.mp hh)
        have hC_le : Cpoly.natDegree ≤ b / 2 := natDegree_le_of_mem_coordCBox hCbox
        have hD_le : D.natDegree ≤ b / 2 := natDegree_le_of_mem_coordDBox hDbox
        have hmid_le : (u * D + v * Cpoly).natDegree ≤ max (S * u₀).natDegree (S * v₀).natDegree + b / 2 := by
          dsimp only [u, v]
          refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
          · exact natDegree_mul_le.trans (add_le_add (le_max_left _ _) hD_le)
          · exact natDegree_mul_le.trans (add_le_add (le_max_right _ _) hC_le)
        have hden_deg : (A * B * (w * D)).natDegree =
            A.natDegree + b + w.natDegree + D.natDegree := by
          rw [natDegree_mul hABmon.ne_zero (mul_ne_zero hw0_ne hD0),
            natDegree_mul hAmon.ne_zero hBmon.ne_zero,
            natDegree_mul hw0_ne hD0, hBdeg]
          omega
        rw [degree_eq_natDegree hnum0, degree_eq_natDegree hABwD0,
          natDegree_mul hh0 hmid0, hden_deg]
        have hb2 : 2 * (b / 2) ≤ b := Nat.mul_div_le b 2
        exact_mod_cast (show h.natDegree + (u * D + v * Cpoly).natDegree + 1 <
          A.natDegree + b + w.natDegree + D.natDegree by omega)
    rw [hzero] at hsum_res
    have heq1 : resInf (A * B) (h * R₁) = resInf (A * w * D) (h * Q₁) := by
      have := eq_neg_of_add_eq_zero_left hsum_res
      rwa [CharTwo.neg_eq] at this
    rw [heq1]
    have hQA0 : Q_A ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hAQ; exact hAstarMon.ne_zero hAQ.symm
    rw [← resInf_mul_right hAwD0 hQA0 (h * Q₁), hden_eq,
      resInf_C_mul_den hJmon.ne_zero (mul_ne_zero hcw0 hcD0)]
    congr 1; ring
  exact ⟨Q₁, hQ₁_eq, hQ₁_modAwD, hQ₁_modD, hres_eq⟩

omit [Fintype K] in
/-- Bad-modulus congruence for `Q₁`:
`(Ai * w₀ * Dbad) ∣ (Q₁ - (R₁A * w * D - u * D - v * (Cpoly % Jbad)) * modInv (Ai * w₀ * Dbad) Bmod)`. -/
private theorem dvd_Q1_sub_Q1bad
    {Ai w w₀ u v D Dbad Jbad Cpoly R₁A Q₁ : K[X]}
    (hDbadMon : Dbad.Monic)
    (hMod_dvd_Jbad : Ai * w₀ * Dbad ∣ Jbad)
    (hMod_dvd_AwD : Ai * w₀ * Dbad ∣ Ai * w * D)
    (hDbad_dvd_D : Dbad ∣ D)
    (hcop_CDbad : IsCoprime (Cpoly % Jbad) Dbad)
    (hcop_Ai_Bmod : IsCoprime Ai ((Cpoly % Jbad) ^ 2 + X * D ^ 2))
    (hcop_w0_Bmod : IsCoprime w₀ ((Cpoly % Jbad) ^ 2 + X * D ^ 2))
    (hmodAwD : (Ai * w * D) ∣
      ((Cpoly ^ 2 + X * D ^ 2) * Q₁ - (R₁A * w * D - u * D - v * Cpoly))) :
    (Ai * w₀ * Dbad) ∣
      (Q₁ - (R₁A * w * D - u * D - v * (Cpoly % Jbad)) *
        modInv (Ai * w₀ * Dbad) ((Cpoly % Jbad) ^ 2 + X * D ^ 2)) := by
  set M := Ai * w₀ * Dbad
  set B := Cpoly ^ 2 + X * D ^ 2
  set Bmod := (Cpoly % Jbad) ^ 2 + X * D ^ 2
  have hC_sub_Jbad : Jbad ∣ (Cpoly - Cpoly % Jbad) := by
    refine ⟨Cpoly / Jbad, ?_⟩
    have h := EuclideanDomain.div_add_mod Cpoly Jbad
    linear_combination -h
  have hC_sub : M ∣ (Cpoly - Cpoly % Jbad) := hMod_dvd_Jbad.trans hC_sub_Jbad
  have hB_sub : M ∣ (B - Bmod) := by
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
  have hcop_M_Bmod : IsCoprime M Bmod := (hcop_Ai_Bmod.mul_left hcop_w0_Bmod).mul_left hcop_Dbad_Bmod
  have hinv_Bmod : M ∣ (Bmod * modInv M Bmod - 1) := dvd_mul_modInv_sub_one hcop_M_Bmod
  have hBQ : M ∣ (Bmod * Q₁ - (R₁A * w * D - u * D - v * (Cpoly % Jbad))) := by
    have h1 : M ∣ (B * Q₁ - (R₁A * w * D - u * D - v * Cpoly)) := hMod_dvd_AwD.trans hmodAwD
    have hid2 : Bmod * Q₁ - (R₁A * w * D - u * D - v * (Cpoly % Jbad)) =
        (B * Q₁ - (R₁A * w * D - u * D - v * Cpoly)) - (B - Bmod) * Q₁ -
          v * (Cpoly - Cpoly % Jbad) := by ring
    rw [hid2]
    exact dvd_sub (dvd_sub h1 (dvd_mul_of_dvd_left hB_sub _)) (dvd_mul_of_dvd_right hC_sub v)
  have hBmod_diff : M ∣
      (Bmod * (Q₁ - (R₁A * w * D - u * D - v * (Cpoly % Jbad)) * modInv M Bmod)) := by
    have hid3 : Bmod * (Q₁ - (R₁A * w * D - u * D - v * (Cpoly % Jbad)) * modInv M Bmod) =
        (Bmod * Q₁ - (R₁A * w * D - u * D - v * (Cpoly % Jbad))) -
          (R₁A * w * D - u * D - v * (Cpoly % Jbad)) * (Bmod * modInv M Bmod - 1) := by ring
    rw [hid3]
    exact dvd_sub hBQ (dvd_mul_of_dvd_right hinv_Bmod _)
  exact hcop_M_Bmod.dvd_of_dvd_mul_left hBmod_diff

omit [Fintype K] in
/-- Bad-modulus congruence for `Q₂`:
`S ∣ (Q₂ - f₀ * modInv S (Ai * ((Cpoly % Jbad) ^ 2 + X * D ^ 2)))`. -/
private theorem dvd_Q2_sub_Q2bad
    {S f₀ Ai D Jbad Cpoly Q₂ : K[X]}
    (hS_dvd_Jbad : S ∣ Jbad)
    (hcop_S_Ai : IsCoprime S Ai)
    (hcop_S_Bmod : IsCoprime S ((Cpoly % Jbad) ^ 2 + X * D ^ 2))
    (hS_Q2 : S ∣ ((Ai * (Cpoly ^ 2 + X * D ^ 2)) * Q₂ + f₀)) :
    S ∣ (Q₂ - f₀ * modInv S (Ai * ((Cpoly % Jbad) ^ 2 + X * D ^ 2))) := by
  set B := Cpoly ^ 2 + X * D ^ 2
  set Bmod := (Cpoly % Jbad) ^ 2 + X * D ^ 2
  have hC_sub_Jbad : Jbad ∣ (Cpoly - Cpoly % Jbad) := by
    refine ⟨Cpoly / Jbad, ?_⟩
    have h := EuclideanDomain.div_add_mod Cpoly Jbad
    linear_combination -h
  have hC_sub : S ∣ (Cpoly - Cpoly % Jbad) := hS_dvd_Jbad.trans hC_sub_Jbad
  have hB_sub : S ∣ (B - Bmod) := by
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
  have hcop_S_Lmod : IsCoprime S (Ai * Bmod) := hcop_S_Ai.mul_right hcop_S_Bmod
  have hinv : S ∣ ((Ai * Bmod) * modInv S (Ai * Bmod) - 1) := dvd_mul_modInv_sub_one hcop_S_Lmod
  have hLQ : S ∣ ((Ai * Bmod) * Q₂ - f₀) := by
    have h1 : S ∣ ((Ai * B) * Q₂ - f₀) := by simpa only [B, CharTwo.sub_eq_add] using hS_Q2
    have hid : (Ai * Bmod) * Q₂ - f₀ = ((Ai * B) * Q₂ - f₀) - Ai * (B - Bmod) * Q₂ := by ring
    rw [hid]
    exact dvd_sub h1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hB_sub Ai) Q₂)
  have hmul : S ∣ ((Ai * Bmod) * (Q₂ - f₀ * modInv S (Ai * Bmod))) := by
    have hid : (Ai * Bmod) * (Q₂ - f₀ * modInv S (Ai * Bmod)) =
        ((Ai * Bmod) * Q₂ - f₀) - f₀ * ((Ai * Bmod) * modInv S (Ai * Bmod) - 1) := by ring
    rw [hid]
    exact dvd_sub hLQ (dvd_mul_of_dvd_right hinv f₀)
  exact hcop_S_Lmod.dvd_of_dvd_mul_left hmul

/-- CRT splitting of the general support condition `∀ i, Squarefree (A i * B) ∧ IsCoprime (A i * B) S`. -/
private theorem fixed_D_general_support_iff
    {m_tup b : ℕ} {S : K[X]} {A : Fin m_tup → K[X]} {D D₀ G Dbad Astar w₀ Jbad Cpoly : K[X]}
    (hm : m_tup ≠ 0) (hSmon : S.Monic) (hS_dvd_w0 : S ∣ w₀)
    (hAmon : ∀ i, (A i).Monic) (hAsq : ∀ i, Squarefree (A i)) (hAcopS : ∀ i, IsCoprime (A i) S)
    (hD0 : D ≠ 0) (hDbox : D ∈ coordDBox K b) (hCbox : Cpoly ∈ coordCBox K b)
    (hD₀mon : D₀.Monic) (hD₀_assoc : Associated D D₀)
    (hGmon : G.Monic) (hDbadMon : Dbad.Monic) (hAstarMon : Astar.Monic)
    (hAstar_eq : Astar = lcmBlock A) (hD₀_fac : G * Dbad = D₀)
    (hJbad_eq : Jbad = Dbad * Astar * w₀) :
    (∀ i : Fin m_tup, Squarefree (A i * (Cpoly ^ 2 + X * D ^ 2)) ∧
        IsCoprime (A i * (Cpoly ^ 2 + X * D ^ 2)) S) ↔
      IsCoprime (Cpoly % G) G ∧
      (IsCoprime (Cpoly % Jbad) Dbad ∧
        IsCoprime Astar ((Cpoly % Jbad) ^ 2 + X * D ^ 2) ∧
        IsCoprime S ((Cpoly % Jbad) ^ 2 + X * D ^ 2)) := by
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
  have h1 : (∀ i : Fin m_tup, Squarefree (A i * B) ∧ IsCoprime (A i * B) S) ↔
      (Squarefree B ∧ (∀ i : Fin m_tup, IsCoprime (A i) B) ∧ IsCoprime S B) := by
    constructor
    · intro hall
      let i0 : Fin m_tup := ⟨0, Nat.pos_of_ne_zero hm⟩
      have h0 := (squarefree_mul_iff_of_squarefree_left (hAmon i0).ne_zero hBmon.ne_zero (hAsq i0)).mp (hall i0).1
      have hSB : IsCoprime S B := (IsCoprime.mul_left_iff.mp (hall i0).2).2.symm
      exact ⟨h0.1, fun i =>
        ((squarefree_mul_iff_of_squarefree_left (hAmon i).ne_zero hBmon.ne_zero (hAsq i)).mp (hall i).1).2,
        hSB⟩
    · rintro ⟨hBsq, hcopA, hSB⟩ i
      exact ⟨(squarefree_mul_iff_of_squarefree_left (hAmon i).ne_zero hBmon.ne_zero (hAsq i)).mpr
        ⟨hBsq, hcopA i⟩, (hAcopS i).mul_left hSB.symm⟩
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
  have hDbad_dvd_Jbad : Dbad ∣ Jbad := by rw [hJbad_eq, mul_assoc]; exact dvd_mul_right _ _
  have hAstar_dvd_Jbad : Astar ∣ Jbad := by
    rw [hJbad_eq]; exact (dvd_mul_left Astar Dbad).trans (dvd_mul_right _ _)
  have hS_dvd_Jbad : S ∣ Jbad := by
    rw [hJbad_eq]; exact hS_dvd_w0.trans (dvd_mul_left _ _)
  have hDbad_cop : IsCoprime Cpoly Dbad ↔ IsCoprime (Cpoly % Jbad) Dbad := by
    have hsub : Dbad ∣ (Cpoly - Cpoly % Jbad) := hDbad_dvd_Jbad.trans hCsubJbad
    rw [isCoprime_comm, isCoprime_comm (x := Cpoly % Jbad),
      isCoprime_iff_no_irreducible_common_factor (Or.inl hDbadMon.ne_zero),
      isCoprime_iff_no_irreducible_common_factor (Or.inl hDbadMon.ne_zero)]
    refine forall₂_congr fun R _ => ?_
    constructor <;> intro h ⟨hRD, hRC⟩
    · exact h ⟨hRD, by have := dvd_add hRC (hRD.trans hsub); rwa [add_sub_cancel] at this⟩
    · exact h ⟨hRD, by have := dvd_sub hRC (hRD.trans hsub); rwa [sub_sub_cancel] at this⟩
  have hBmod_congr : ∀ M : K[X], M.Monic → M ∣ Jbad →
      (IsCoprime M B ↔ IsCoprime M ((Cpoly % Jbad) ^ 2 + X * D ^ 2)) := by
    intro M hMmon hMJ
    have hsub : M ∣ (B - ((Cpoly % Jbad) ^ 2 + X * D ^ 2)) := by
      have hCM : M ∣ (Cpoly - Cpoly % Jbad) := hMJ.trans hCsubJbad
      have hsq_sub : B - ((Cpoly % Jbad) ^ 2 + X * D ^ 2) = (Cpoly - Cpoly % Jbad) ^ 2 := by
        dsimp only [B]
        rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, CharTwo.add_sq]
        have h2XD2 : X * D ^ 2 + X * D ^ 2 = 0 := CharTwo.add_self_eq_zero _
        calc
          Cpoly ^ 2 + X * D ^ 2 + ((Cpoly % Jbad) ^ 2 + X * D ^ 2)
              = Cpoly ^ 2 + (Cpoly % Jbad) ^ 2 + (X * D ^ 2 + X * D ^ 2) := by ring
          _ = Cpoly ^ 2 + (Cpoly % Jbad) ^ 2 := by rw [h2XD2, add_zero]
      rw [hsq_sub, sq]
      exact dvd_mul_of_dvd_left hCM _
    rw [isCoprime_iff_no_irreducible_common_factor (Or.inl hMmon.ne_zero),
        isCoprime_iff_no_irreducible_common_factor (Or.inl hMmon.ne_zero)]
    refine forall₂_congr fun R _ => ?_
    constructor <;> intro h ⟨hRM, hRB⟩
    · exact h ⟨hRM, by have := dvd_add hRB (hRM.trans hsub); rwa [add_sub_cancel] at this⟩
    · exact h ⟨hRM, by have := dvd_sub hRB (hRM.trans hsub); rwa [sub_sub_cancel] at this⟩
  rw [h1, h2, h3, ← isCoprime_lcmBlock_iff hAmon hAsq, ← hAstar_eq, hcop_mod_left G Cpoly hGmon,
    hDbad_cop, hBmod_congr Astar hAstarMon hAstar_dvd_Jbad, hBmod_congr S hSmon hS_dvd_Jbad,
    and_assoc]

/-- **Unconditional fixed-`D` correlation bound for general `Y = A₀ F² + B₀` (`CP20-Q4 §10`
with referee top-coefficient fix):**
directly injects `BHQ4.weilKloostermanAll_holds` (0 external hypotheses). -/
theorem fixed_D_general_correlation_bound
    {m_tup b d t J : ℕ} {A₀ B₀ u₀ v₀ S f₀ : K[X]} {A h : Fin m_tup → K[X]} {D : K[X]}
    (hA₀ : A₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hdecomp : A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2)
    (hSmon : S.Monic) (hSbad : BadModulusContains A₀ B₀ S)
    (hAmon : ∀ i, (A i).Monic) (hAsq : ∀ i, Squarefree (A i)) (hAcopS : ∀ i, IsCoprime (A i) S)
    (hh : ∀ i, h i ∈ lowDegPoly K d)
    (hD : D ∈ goodDSet K b t)
    (hH : (∑ i : Fin m_tup, h i * (lcmBlock A / A i)) ≠ 0)
    (hJb : J ≤ b)
    (hdeg_hf : ∀ i, (h i * f₀).degree < (((S * A i).natDegree + b + J : ℕ) : WithBot ℕ))
    (hgap : d + t + max (S * u₀).natDegree (S * v₀).natDegree < 2 * (b / 2)) :
    let w := A₀ * S ^ 2
    let v := S * v₀
    let Astar := lcmBlock A
    let H := ∑ i : Fin m_tup, h i * (Astar / A i)
    |(1 / (Fintype.card K : ℝ) ^ coordCDim b) *
        ∑ C ∈ coordCBox K b,
          ∏ i : Fin m_tup, genCorrFactor A₀ B₀ S f₀ (A i) (h i) (C ^ 2 + X * D ^ 2)| ≤
      (Fintype.card K : ℝ) ^ (Astar.natDegree + w.natDegree + J) *
        (2 : ℝ) ^ (goodPrimes D Astar (H * (w * v))).card *
        (Fintype.card K : ℝ) ^
          (-((goodMod D Astar (H * (w * v))).natDegree : ℝ) / 2) := by
  intro w v Astar H
  obtain ⟨hDbox, hD0, _, _⟩ := mem_goodDSet_iff.mp hD
  have hAstarMon : Astar.Monic := lcmBlock_monic hAmon
  set u : K[X] := S * u₀
  set Q_A : Fin m_tup → K[X] := fun i => Astar / A i
  have hAQ : ∀ i, A i * Q_A i = Astar := fun i =>
    EuclideanDomain.mul_div_cancel' (hAmon i).ne_zero (dvd_lcmBlock hAmon hAsq i)
  have hw_ne : w ≠ 0 := mul_ne_zero hA₀ (pow_ne_zero 2 hSmon.ne_zero)
  have hv_ne : v ≠ 0 := mul_ne_zero hSmon.ne_zero hv₀
  set cw : K := w.leadingCoeff
  have hcw0 : cw ≠ 0 := leadingCoeff_ne_zero.mpr hw_ne
  set w₀ : K[X] := C cw⁻¹ * w
  have hw₀mon : w₀.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hcw0]
  have hw_eq : w = C cw * w₀ := by
    dsimp only [w₀]; rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hcw0, C_1, one_mul]
  have hw₀_assoc : Associated w w₀ := by
    obtain ⟨u_unit, hu_unit⟩ := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hcw0))
    exact ⟨u_unit, by rw [hu_unit, mul_comm]⟩
  have hw₀deg : w₀.natDegree = w.natDegree := natDegree_C_mul (inv_ne_zero hcw0)
  have hS_dvd_w0 : S ∣ w₀ := by
    have hSw : S ∣ w := ⟨A₀ * S, by dsimp only [w]; ring⟩
    exact hSw.trans hw₀_assoc.dvd
  set cD : K := D.leadingCoeff
  have hcD0 : cD ≠ 0 := leadingCoeff_ne_zero.mpr hD0
  set D₀ : K[X] := C cD⁻¹ * D
  have hD₀mon : D₀.Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hcD0]
  have hD_eq : D = C cD * D₀ := by
    dsimp only [D₀]; rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hcD0, C_1, one_mul]
  have hD₀_assoc : Associated D D₀ := by
    obtain ⟨u_unit, hu_unit⟩ := isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hcD0))
    exact ⟨u_unit, by rw [hu_unit, mul_comm]⟩
  have hnf_D₀ : normalizedFactors D₀ = normalizedFactors D := by
    dsimp only [D₀]
    rw [normalizedFactors_mul (C_ne_zero.mpr (inv_ne_zero hcD0)) hD0,
      normalizedFactors_of_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hcD0))),
      zero_add]
  have hD₀deg : D₀.natDegree = D.natDegree := natDegree_C_mul (inv_ne_zero hcD0)
  -- Good primes `SG` excluding `Astar` and `H * (w * v)`, good modulus `G`, bad part `Jbad`
  set SG : Finset K[X] := goodPrimes D Astar (H * (w * v))
  set G : K[X] := CP20.Divisor.block SG
  have hSG_prop : ∀ P ∈ SG, Irreducible P ∧ P.Monic := fun P hP => by
    obtain ⟨hPi, hPm, _⟩ := (CP20.Divisor.mem_primes hD0).mp (Finset.mem_filter.mp hP).1
    exact ⟨hPi, hPm⟩
  have hSG_sub_D₀ : SG ⊆ CP20.Divisor.primes D₀ := fun P hP => by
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
      have hPprime : Prime P := irreducible_iff_prime.mp hPirr
      obtain ⟨P₀, hP₀SG, hPP₀⟩ := hPprime.exists_mem_finset_dvd hPG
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
    refine IsCoprime.prod_left fun P hP =>
      (hSG_prop P hP).1.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hP).2.2.1
  have hcopGw0 : IsCoprime G w₀ := by
    rw [show G = CP20.Divisor.block SG from rfl, CP20.Divisor.block]
    refine IsCoprime.prod_left fun P hP => (hSG_prop P hP).1.coprime_iff_not_dvd.mpr fun hPw0 => ?_
    have hPw : P ∣ w := hPw0.trans hw₀_assoc.symm.dvd
    exact (Finset.mem_filter.mp hP).2.2.2 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hPw v) H)
  set Jbad : K[X] := Dbad * Astar * w₀
  have hJbadMon : Jbad.Monic := (hDbadMon.mul hAstarMon).mul hw₀mon
  have hcopGJ : IsCoprime G Jbad := (hcopGDbad.mul_right hcopGAstar).mul_right hcopGw0
  set Jmod : K[X] := G * Jbad
  have hJmodMon : Jmod.Monic := hGmon.mul hJbadMon
  have hJmod_eq : Jmod = D₀ * Astar * w₀ := by
    calc
      Jmod = G * (Dbad * Astar * w₀) := rfl
      _ = (G * Dbad) * Astar * w₀ := by ring
      _ = D₀ * Astar * w₀ := by rw [hD₀_fac]
  have ⟨sG, tG, hbezGJ⟩ := hcopGJ
  -- Define `aP` on `SG`, `φbad`, and `φext`
  let aP : K[X] → K[X] := fun P =>
    modInv P (CP20.Divisor.block (SG.erase P)) * tG * C (cw * cD)⁻¹ * H * v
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
    have h3 : ¬ P ∣ C (cw * cD)⁻¹ := by
      intro hd
      have hunit : IsUnit (C (cw * cD)⁻¹) :=
        isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (mul_ne_zero hcw0 hcD0)))
      exact (hSG_prop P hP).1.not_isUnit (isUnit_of_dvd_unit hd hunit)
    have h45 : ¬ P ∣ H * (w * v) := (Finset.mem_filter.mp hP).2.2.2
    have h4 : ¬ P ∣ H := fun hd => h45 (dvd_mul_of_dvd_left hd _)
    have h5 : ¬ P ∣ v := fun hd => h45 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hd w) H)
    dsimp only [aP]
    intro hd
    rcases hPprime.dvd_or_dvd hd with h1234 | h5'
    · rcases hPprime.dvd_or_dvd h1234 with h123 | h4'
      · rcases hPprime.dvd_or_dvd h123 with h12 | h3'
        · rcases hPprime.dvd_or_dvd h12 with h1' | h2'
          · exact h1 h1'
          · exact h2 h2'
        · exact h3 h3'
      · exact h4 h4'
    · exact h5 h5'
  let Q1bad : Fin m_tup → K[X] → K[X] := fun i y =>
    (firstRootMod A₀ B₀ S (A i) * w * D - u * D - v * y) *
      modInv (A i * w₀ * Dbad) (y ^ 2 + X * D ^ 2)
  let Zbad : K[X] → K[X] := fun y =>
    C (cw * cD)⁻¹ * ∑ i : Fin m_tup, h i * Q_A i * Q1bad i y
  let Q2bad : Fin m_tup → K[X] → K[X] := fun i y =>
    f₀ * modInv S (A i * (y ^ 2 + X * D ^ 2))
  let φbad : K[X] → ℝ := fun y =>
    if IsCoprime y Dbad ∧ IsCoprime Astar (y ^ 2 + X * D ^ 2) ∧
        IsCoprime S (y ^ 2 + X * D ^ 2) then
      (psi (resInf Jbad (sG * Zbad y)) : ℝ) *
        ∏ i : Fin m_tup, (psi (resInf S (h i * Q2bad i y)) : ℝ)
    else 0
  have hφbad_le : ∀ y : K[X], |φbad y| ≤ 1 := by
    intro y
    dsimp only [φbad]
    split_ifs
    · rw [abs_mul, Finset.abs_prod]
      have h1 : |(psi (resInf Jbad (sG * Zbad y)) : ℝ)| = 1 := by
        rcases psi_eq_one_or_neg_one (resInf Jbad (sG * Zbad y)) with h | h <;> simp [h]
      have h2 : ∏ i : Fin m_tup, |(psi (resInf S (h i * Q2bad i y)) : ℝ)| = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        rcases psi_eq_one_or_neg_one (resInf S (h i * Q2bad i y)) with h | h <;> simp [h]
      rw [h1, h2, mul_one]
    · simp
  let φext : K[X] → ℝ := fun x =>
    (if IsCoprime (x % G) G then
      ∏ P ∈ SG, (psi (resInf P (aP P * modInv P (x % G))) : ℝ) else 0) *
    φbad (x % Jbad)
  have hφext_per : ∀ x : K[X], φext (x % Jmod) = φext x := by
    intro x
    have hJsub : Jmod ∣ (x % Jmod - x) := by
      refine ⟨-(x / Jmod), ?_⟩
      have h := EuclideanDomain.div_add_mod x Jmod; linear_combination h
    have hmodG : (x % Jmod) % G = x % G :=
      dvd_sub_iff_mod_eq.mp ((dvd_mul_right G Jbad).trans hJsub)
    have hmodJbad : (x % Jmod) % Jbad = x % Jbad :=
      dvd_sub_iff_mod_eq.mp ((dvd_mul_left Jbad G).trans hJsub)
    simp only [φext, hmodG, hmodJbad]
  -- Pointwise agreement up to the second-term Laurent factor `∏ i, psi (resInf (S * (A i * B)) (h i * f₀))`
  have hagree : ∀ Cpoly ∈ coordCBox K b,
      ∏ i : Fin m_tup, genCorrFactor A₀ B₀ S f₀ (A i) (h i) (Cpoly ^ 2 + X * D ^ 2) =
        (∏ i : Fin m_tup, (psi (resInf (S * (A i * (Cpoly ^ 2 + X * D ^ 2))) (h i * f₀)) : ℝ)) *
          φext Cpoly := by
    intro Cpoly hCbox
    set B : K[X] := Cpoly ^ 2 + X * D ^ 2
    obtain ⟨hBmon, _⟩ := CP20.Divisor.mem_monics.mp (char2_decomp_mem_monics hCbox hDbox)
    have hm0 : m_tup ≠ 0 := by rintro rfl; exact hH (by simp)
    have hsupp_iff := fixed_D_general_support_iff hm0 hSmon hS_dvd_w0 hAmon hAsq hAcopS
      hD0 hDbox hCbox hD₀mon hD₀_assoc hGmon hDbadMon hAstarMon rfl hD₀_fac rfl
    by_cases hsupp : ∀ i : Fin m_tup, Squarefree (A i * B) ∧ IsCoprime (A i * B) S
    · have hsupp_rhs := hsupp_iff.mp hsupp
      -- For each `i`, apply `exists_general_reciprocal_quotient`
      have hQ1_ex : ∀ i : Fin m_tup, ∃ Q₁ : K[X],
          firstRootMod A₀ B₀ S (A i * B) * w * D - u * D - v * Cpoly = B * Q₁ ∧
          (A i * w * D) ∣
            (B * Q₁ - (firstRootMod A₀ B₀ S (A i) * w * D - u * D - v * Cpoly)) ∧
          D ∣ (Cpoly * Q₁ - v) ∧
          resInf (A i * B) (h i * firstRootMod A₀ B₀ S (A i * B)) =
            resInf Jmod (C (cw * cD)⁻¹ * (h i * Q_A i * Q₁)) := by
        intro i
        have hden_eq : A i * w * D * Q_A i = C (cw * cD) * Jmod := by
          rw [hw_eq, hD_eq, hJmod_eq, map_mul]
          calc
            A i * (C cw * w₀) * (C cD * D₀) * Q_A i
                = C cw * C cD * (D₀ * (A i * Q_A i) * w₀) := by ring
            _ = C cw * C cD * (D₀ * Astar * w₀) := by rw [hAQ i]
        exact exists_general_reciprocal_quotient hdecomp hSmon hSbad (hAmon i) (hAsq i)
          (hAcopS i) (hh i) hD hCbox hgap hcw0 hcD0 hw_eq hAstarMon hJmodMon (hAQ i) hden_eq
          (hsupp i)
      let Q₁ : Fin m_tup → K[X] := fun i => (hQ1_ex i).choose
      have hQ₁_spec : ∀ i : Fin m_tup,
          firstRootMod A₀ B₀ S (A i * B) * w * D - u * D - v * Cpoly = B * Q₁ i ∧
          (A i * w * D) ∣
            (B * Q₁ i - (firstRootMod A₀ B₀ S (A i) * w * D - u * D - v * Cpoly)) ∧
          D ∣ (Cpoly * Q₁ i - v) ∧
          resInf (A i * B) (h i * firstRootMod A₀ B₀ S (A i * B)) =
            resInf Jmod (C (cw * cD)⁻¹ * (h i * Q_A i * Q₁ i)) :=
        fun i => (hQ1_ex i).choose_spec
      let Q₂ : Fin m_tup → K[X] := fun i =>
        (secondRootMod S f₀ (A i * B) * S - f₀) / (A i * B)
      have hQ₂_split : ∀ i : Fin m_tup,
          resInf (A i * B) (h i * secondRootMod S f₀ (A i * B)) =
            resInf (S * (A i * B)) (h i * f₀) + resInf S (h i * Q₂ i) ∧
          S ∣ ((A i * B) * Q₂ i + f₀) := by
        intro i
        have hLmon : (A i * B).Monic := (hAmon i).mul hBmon
        have hQ2eq := secondRootMod_mul_S_sub_f0 (S := S) (f₀ := f₀) hLmon (hsupp i).2
        exact general_reciprocal_second_term_resInf hSmon.ne_zero hLmon.ne_zero hQ2eq
      set ZC : K[X] := C (cw * cD)⁻¹ * ∑ i : Fin m_tup, h i * Q_A i * Q₁ i
      -- Combine the product of factors into Laurent part × `psi (resInf Jmod ZC)` × `∏ i, psi (resInf S (h i * Q₂ i))`
      have hprod_eq :
          ∏ i : Fin m_tup, genCorrFactor A₀ B₀ S f₀ (A i) (h i) B =
            (∏ i : Fin m_tup, (psi (resInf (S * (A i * B)) (h i * f₀)) : ℝ)) *
              ((psi (resInf Jmod ZC) : ℝ) *
                ∏ i : Fin m_tup, (psi (resInf S (h i * Q₂ i)) : ℝ)) := by
        have hper_i : ∀ i : Fin m_tup,
            genCorrFactor A₀ B₀ S f₀ (A i) (h i) B =
              (psi (resInf (S * (A i * B)) (h i * f₀)) : ℝ) *
                ((psi (resInf Jmod (C (cw * cD)⁻¹ * (h i * Q_A i * Q₁ i))) : ℝ) *
                  (psi (resInf S (h i * Q₂ i)) : ℝ)) := by
          intro i
          rw [genCorrFactor, ite_eq_left (hsupp i)]
          have hLmon : (A i * B).Monic := (hAmon i).mul hBmon
          have hcongr : resInf (A i * B) (h i * genRootMod A₀ B₀ S f₀ (A i * B)) =
              resInf (A i * B) (h i * firstRootMod A₀ B₀ S (A i * B)) +
                resInf (A i * B) (h i * secondRootMod S f₀ (A i * B)) := by
            rw [← resInf_add hLmon.ne_zero, ← mul_add]
            refine resInf_congr_of_dvd_sub ?_
            rw [← mul_sub]
            exact dvd_mul_of_dvd_right dvd_genRootMod_sub_split (h i)
          rw [hcongr, (hQ₁_spec i).2.2.2, (hQ₂_split i).1, psi_add, psi_add,
            Int.cast_mul, Int.cast_mul]
          ring
        have h1 : ∏ i : Fin m_tup, genCorrFactor A₀ B₀ S f₀ (A i) (h i) B =
            (∏ i : Fin m_tup, (psi (resInf (S * (A i * B)) (h i * f₀)) : ℝ)) *
              ((∏ i : Fin m_tup, (psi (resInf Jmod (C (cw * cD)⁻¹ * (h i * Q_A i * Q₁ i))) : ℝ)) *
                (∏ i : Fin m_tup, (psi (resInf S (h i * Q₂ i)) : ℝ))) := by
          simp_rw [hper_i, Finset.prod_mul_distrib]
        rw [h1]
        congr 2
        rw [← Int.cast_prod]
        congr 1
        have hpsi_sum : ∀ s : Finset (Fin m_tup),
            ∏ i ∈ s, psi (resInf Jmod (C (cw * cD)⁻¹ * (h i * Q_A i * Q₁ i))) =
              psi (resInf Jmod (∑ i ∈ s, C (cw * cD)⁻¹ * (h i * Q_A i * Q₁ i))) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            rw [Finset.prod_insert hi, Finset.sum_insert hi, resInf_add hJmodMon.ne_zero, psi_add, ih]
        rw [hpsi_sum Finset.univ, ← Finset.mul_sum]
      -- Split `resInf Jmod ZC` via `Jmod = G * Jbad`
      have hsplit_J : resInf Jmod ZC = resInf G (tG * ZC) + resInf Jbad (sG * ZC) := by
        have hnum : ZC = (tG * ZC) * Jbad + (sG * ZC) * G := by
          calc
            ZC = ZC * 1 := (mul_one _).symm
            _ = ZC * (sG * G + tG * Jbad) := by rw [hbezGJ]
            _ = (tG * ZC) * Jbad + (sG * ZC) * G := by ring
        conv_lhs => rw [hnum]
        exact resInf_mul_add_eq hGmon.ne_zero hJbadMon.ne_zero (tG * ZC) (sG * ZC)
      -- Evaluate `G`-part via partial fractions and `D ∣ (C * Q₁ i - v)`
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
        have hP_Q1 : ∀ i : Fin m_tup, P ∣ (Q₁ i - v * modInv P (Cpoly % G)) := by
          intro i
          have hP_CQ : P ∣ (Cpoly * Q₁ i - v) := hPD.trans (hQ₁_spec i).2.2.1
          have hP_Cmod : P ∣ (Cpoly - Cpoly % G) := hPG.trans (by
            refine ⟨Cpoly / G, ?_⟩; have h := EuclideanDomain.div_add_mod Cpoly G; linear_combination -h)
          have hcopP : IsCoprime P (Cpoly % G) := by
            obtain ⟨a, b, hab⟩ := hsupp_rhs.1
            obtain ⟨c, hc⟩ := hPG
            exact ⟨b * c, a, by linear_combination hab - b * hc⟩
          have hP_inv : P ∣ ((Cpoly % G) * modInv P (Cpoly % G) - 1) := dvd_mul_modInv_sub_one hcopP
          have hP_mul : P ∣ ((Cpoly % G) * (Q₁ i - v * modInv P (Cpoly % G))) := by
            have hid : (Cpoly % G) * (Q₁ i - v * modInv P (Cpoly % G)) =
                (Cpoly * Q₁ i - v) - v * ((Cpoly % G) * modInv P (Cpoly % G) - 1) -
                  (Cpoly - Cpoly % G) * Q₁ i := by ring
            rw [hid]
            exact dvd_sub (dvd_sub hP_CQ (dvd_mul_of_dvd_right hP_inv v))
              (dvd_mul_of_dvd_left hP_Cmod _)
          exact hcopP.dvd_of_dvd_mul_left hP_mul
        have hP_Z : P ∣ (ZC - C (cw * cD)⁻¹ * H * v * modInv P (Cpoly % G)) := by
          have hid : ZC - C (cw * cD)⁻¹ * H * v * modInv P (Cpoly % G) =
              C (cw * cD)⁻¹ * ∑ i : Fin m_tup, h i * Q_A i * (Q₁ i - v * modInv P (Cpoly % G)) := by
            dsimp only [ZC, H]
            rw [show C (cw * cD)⁻¹ * (∑ i : Fin m_tup, h i * Q_A i) * v * modInv P (Cpoly % G) =
                C (cw * cD)⁻¹ * ((∑ i : Fin m_tup, h i * Q_A i) * (v * modInv P (Cpoly % G))) by ring,
              ← mul_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
            congr 1
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [hid]
          exact dvd_mul_of_dvd_right (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right (hP_Q1 i) _) _
        have hhid : modInv P (CP20.Divisor.block (SG.erase P)) * (tG * ZC) -
            aP P * modInv P (Cpoly % G) =
            modInv P (CP20.Divisor.block (SG.erase P)) * tG *
              (ZC - C (cw * cD)⁻¹ * H * v * modInv P (Cpoly % G)) := by
          dsimp only [aP]; ring
        rw [hhid]
        exact dvd_mul_of_dvd_right hP_Z _
      -- Evaluate `Jbad`-part for `ZC`
      have hJbad_part : resInf Jbad (sG * ZC) = resInf Jbad (sG * Zbad (Cpoly % Jbad)) := by
        refine resInf_congr_of_dvd_sub ?_
        rw [← mul_sub]
        refine dvd_mul_of_dvd_right ?_ sG
        have hid : ZC - Zbad (Cpoly % Jbad) =
            C (cw * cD)⁻¹ * ∑ i : Fin m_tup, h i * (Q_A i * (Q₁ i - Q1bad i (Cpoly % Jbad))) := by
          dsimp only [ZC, Zbad]
          rw [← mul_sub, ← Finset.sum_sub_distrib]
          congr 1
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hid]
        refine dvd_mul_of_dvd_right (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_right ?_ (h i)) _
        have hJbad_fac : Jbad = (A i * w₀ * Dbad) * Q_A i := by
          dsimp only [Jbad]; rw [← hAQ i]; ring
        have hDbad_D : Dbad ∣ D :=
          ((dvd_mul_left Dbad G).trans (hD₀_fac ▸ dvd_rfl)).trans hD₀_assoc.symm.dvd
        have hMod_dvd_Jbad : A i * w₀ * Dbad ∣ Jbad := by
          rw [hJbad_fac]; exact dvd_mul_right _ _
        have hMod_dvd_AwD : A i * w₀ * Dbad ∣ A i * w * D :=
          mul_dvd_mul (mul_dvd_mul_left (A i) hw₀_assoc.symm.dvd) hDbad_D
        have hcop_Ai_Bmod : IsCoprime (A i) ((Cpoly % Jbad) ^ 2 + X * D ^ 2) :=
          (isCoprime_lcmBlock_iff hAmon hAsq _).mp hsupp_rhs.2.2.1 i
        have hcop_w0_Bmod : IsCoprime w₀ ((Cpoly % Jbad) ^ 2 + X * D ^ 2) := by
          have hcop_w := isCoprime_w_of_isCoprime_S hSmon hSbad hsupp_rhs.2.2.2
          rw [isCoprime_iff_no_irreducible_common_factor (Or.inl hw₀mon.ne_zero)]
          rw [isCoprime_iff_no_irreducible_common_factor (Or.inl hw_ne)] at hcop_w
          intro R hR ⟨hRw0, hRB⟩
          exact hcop_w R hR ⟨hRw0.trans hw₀_assoc.symm.dvd, hRB⟩
        have hstep : (A i * w₀ * Dbad) ∣ (Q₁ i - Q1bad i (Cpoly % Jbad)) := by
          dsimp only [Q1bad]
          exact dvd_Q1_sub_Q1bad hDbadMon hMod_dvd_Jbad hMod_dvd_AwD hDbad_D
            hsupp_rhs.2.1 hcop_Ai_Bmod hcop_w0_Bmod (hQ₁_spec i).2.1
        exact (show Jbad ∣ Q_A i * (A i * w₀ * Dbad) by rw [hJbad_fac, mul_comm]).trans
          (mul_dvd_mul_left (Q_A i) hstep)
      -- Evaluate `S`-part for `Q₂`
      have hS_part :
          ∏ i : Fin m_tup, (psi (resInf S (h i * Q₂ i)) : ℝ) =
            ∏ i : Fin m_tup, (psi (resInf S (h i * Q2bad i (Cpoly % Jbad))) : ℝ) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        congr 2
        refine resInf_congr_of_dvd_sub ?_
        rw [← mul_sub]
        have hS_dvd_Jbad : S ∣ Jbad := hS_dvd_w0.trans (dvd_mul_left w₀ (Dbad * Astar))
        exact dvd_mul_of_dvd_right
          (dvd_Q2_sub_Q2bad hS_dvd_Jbad (hAcopS i).symm hsupp_rhs.2.2.2 (hQ₂_split i).2) (h i)
      -- Combine!
      rw [hprod_eq, hsplit_J, psi_add, Int.cast_mul, hG_part, hJbad_part, hS_part]
      dsimp only [φext, φbad]
      rw [ite_eq_left hsupp_rhs.1, ite_eq_left hsupp_rhs.2]
      ring
    · -- Off the support: both sides vanish
      have hnot_rhs : ¬ (IsCoprime (Cpoly % G) G ∧
          (IsCoprime (Cpoly % Jbad) Dbad ∧
            IsCoprime Astar ((Cpoly % Jbad) ^ 2 + X * D ^ 2) ∧
            IsCoprime S ((Cpoly % Jbad) ^ 2 + X * D ^ 2))) :=
        fun hr => hsupp (hsupp_iff.mpr hr)
      push Not at hsupp
      obtain ⟨i₀, hi₀⟩ := hsupp
      have hlhs0 : ∏ i : Fin m_tup, genCorrFactor A₀ B₀ S f₀ (A i) (h i) B = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        unfold genCorrFactor
        have hnot : ¬ (Squarefree (A i₀ * B) ∧ IsCoprime (A i₀ * B) S) := fun hc => hi₀ hc.1 hc.2
        rw [ite_eq_right hnot]
      have hrhs0 : φext Cpoly = 0 := by
        dsimp only [φext, φbad]
        by_cases h1 : IsCoprime (Cpoly % G) G
        · have h2 : ¬ (IsCoprime (Cpoly % Jbad) Dbad ∧
              IsCoprime Astar ((Cpoly % Jbad) ^ 2 + X * D ^ 2) ∧
              IsCoprime S ((Cpoly % Jbad) ^ 2 + X * D ^ 2)) := fun h2 => hnot_rhs ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      rw [hlhs0, hrhs0, mul_zero]
  -- Slice `coordCBox K b` into affine fibers of dimension `mC = (b - J + 1) / 2`!
  set K_C := coordCDim b
  set mC := (b - J + 1) / 2
  have hmC_le : mC ≤ K_C := by
    dsimp only [K_C, mC]
    rw [coordCDim_eq_add_one_div_two]
    omega
  have hsum_slice :
      ∑ C ∈ coordCBox K b,
        ∏ i : Fin m_tup, genCorrFactor A₀ B₀ S f₀ (A i) (h i) (C ^ 2 + X * D ^ 2) =
      ∑ u_hi ∈ lowDegPoly K (K_C - mC),
        (∏ i : Fin m_tup,
          (psi (resInf (S * (A i * ((coordCBase K b + u_hi * X ^ mC) ^ 2 + X * D ^ 2)))
            (h i * f₀)) : ℝ)) *
        ∑ g_lo ∈ lowDegPoly K mC, φext ((coordCBase K b + u_hi * X ^ mC) + g_lo) := by
    rw [coordCBox_eq_image, Finset.sum_image (fun _ _ _ _ heq => add_left_cancel heq),
      sum_lowDegPoly_split hmC_le]
    refine Finset.sum_congr rfl fun u_hi hu_hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g_lo hg_lo => ?_
    have hC₀_mem : coordCBase K b + u_hi * X ^ mC ∈ coordCBox K b := by
      rw [coordCBox_eq_image, Finset.mem_image]
      refine ⟨u_hi * X ^ mC, ?_, rfl⟩
      rw [mem_lowDegPoly] at hu_hi ⊢
      by_cases hu0 : u_hi = 0
      · simp [hu0]
      · have hunat : u_hi.natDegree < K_C - mC := (natDegree_lt_iff_degree_lt hu0).mpr hu_hi
        rw [degree_eq_natDegree (mul_ne_zero hu0 (pow_ne_zero mC X_ne_zero)),
          natDegree_mul_X_pow mC hu0]
        exact_mod_cast (show u_hi.natDegree + mC < K_C by omega)
    have hC_mem : (coordCBase K b + u_hi * X ^ mC) + g_lo ∈ coordCBox K b := by
      rw [coordCBox_eq_image, Finset.mem_image]
      refine ⟨u_hi * X ^ mC + g_lo, ?_, by ring⟩
      rw [mem_lowDegPoly] at hu_hi hg_lo ⊢
      refine (degree_add_le _ _).trans_lt (max_lt ?_ (hg_lo.trans_le (by exact_mod_cast hmC_le)))
      by_cases hu0 : u_hi = 0
      · simp [hu0]
      · have hunat : u_hi.natDegree < K_C - mC := (natDegree_lt_iff_degree_lt hu0).mpr hu_hi
        rw [degree_eq_natDegree (mul_ne_zero hu0 (pow_ne_zero mC X_ne_zero)),
          natDegree_mul_X_pow mC hu0]
        exact_mod_cast (show u_hi.natDegree + mC < K_C by omega)
    have hassoc : coordCBase K b + (u_hi * X ^ mC + g_lo) =
        (coordCBase K b + u_hi * X ^ mC) + g_lo := by ring
    rw [hassoc, hagree _ hC_mem]
    refine congrArg (· * φext ((coordCBase K b + u_hi * X ^ mC) + g_lo)) ?_
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [resInf_second_term_const_on_fiber hSmon (hAmon i) hDbox hC₀_mem hC_mem hJb hg_lo (hdeg_hf i)]
  -- Bound each fiber via `affine_mod_completion_bound` + `fourierCoeffMod_crt_kloosterman_bound` + `weilKloostermanAll_holds`
  have hM_nonneg : 0 ≤ (2 : ℝ) ^ SG.card * (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2) := by
    have : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos (α := K)
    positivity
  have hcodim : Jmod.natDegree - mC ≤ Astar.natDegree + w.natDegree + J := by
    have hJdeg : Jmod.natDegree = D.natDegree + Astar.natDegree + w.natDegree := by
      rw [hJmod_eq, (hD₀mon.mul hAstarMon).natDegree_mul hw₀mon,
        hD₀mon.natDegree_mul hAstarMon, hD₀deg, hw₀deg]
    have hDle : D.natDegree ≤ b / 2 := natDegree_le_of_mem_coordDBox hDbox
    have hmC_gap : b / 2 - mC ≤ J := by omega
    omega
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hq1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  set B_fiber : ℝ :=
    (Fintype.card K : ℝ) ^ (Astar.natDegree + w.natDegree + J) *
      ((2 : ℝ) ^ SG.card * (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2))
  have hfiber_bound : ∀ u_hi : K[X],
      |(1 / (Fintype.card K : ℝ) ^ mC) *
        ∑ g_lo ∈ lowDegPoly K mC, φext ((coordCBase K b + u_hi * X ^ mC) + g_lo)| ≤ B_fiber := by
    intro u_hi
    have hcompl := affine_mod_completion_bound hJmodMon (coordCBase K b + u_hi * X ^ mC) mC
      hφext_per hM_nonneg
      (fun ξ _ => fourierCoeffMod_crt_kloosterman_bound weilKloostermanAll_holds SG hSG_prop
        hJbadMon hcopGJ aP haP hφbad_le (fun _ => rfl) ξ)
    exact hcompl.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq1 hcodim) hM_nonneg)
  -- Average over `u_hi ∈ lowDegPoly K (K_C - mC)`
  rw [hsum_slice]
  have hpow_split : (Fintype.card K : ℝ) ^ K_C =
      (Fintype.card K : ℝ) ^ (K_C - mC) * (Fintype.card K : ℝ) ^ mC := by
    rw [← pow_add, Nat.sub_add_cancel hmC_le]
  have hrew :
      (1 / (Fintype.card K : ℝ) ^ K_C) *
        ∑ u_hi ∈ lowDegPoly K (K_C - mC),
          (∏ i : Fin m_tup,
            (psi (resInf (S * (A i * ((coordCBase K b + u_hi * X ^ mC) ^ 2 + X * D ^ 2)))
              (h i * f₀)) : ℝ)) *
          ∑ g_lo ∈ lowDegPoly K mC, φext ((coordCBase K b + u_hi * X ^ mC) + g_lo) =
      (1 / (Fintype.card K : ℝ) ^ (K_C - mC)) *
        ∑ u_hi ∈ lowDegPoly K (K_C - mC),
          (∏ i : Fin m_tup,
            (psi (resInf (S * (A i * ((coordCBase K b + u_hi * X ^ mC) ^ 2 + X * D ^ 2)))
              (h i * f₀)) : ℝ)) *
          ((1 / (Fintype.card K : ℝ) ^ mC) *
            ∑ g_lo ∈ lowDegPoly K mC, φext ((coordCBase K b + u_hi * X ^ mC) + g_lo)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u_hi _ => ?_
    rw [hpow_split]; ring
  rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr (by positivity : (0 : ℝ) < (Fintype.card K : ℝ) ^ (K_C - mC)))]
  calc
    (1 / (Fintype.card K : ℝ) ^ (K_C - mC)) *
        |∑ u_hi ∈ lowDegPoly K (K_C - mC),
          (∏ i : Fin m_tup,
            (psi (resInf (S * (A i * ((coordCBase K b + u_hi * X ^ mC) ^ 2 + X * D ^ 2)))
              (h i * f₀)) : ℝ)) *
          ((1 / (Fintype.card K : ℝ) ^ mC) *
            ∑ g_lo ∈ lowDegPoly K mC, φext ((coordCBase K b + u_hi * X ^ mC) + g_lo))|
        ≤ (1 / (Fintype.card K : ℝ) ^ (K_C - mC)) *
            ∑ u_hi ∈ lowDegPoly K (K_C - mC),
              |(∏ i : Fin m_tup,
                (psi (resInf (S * (A i * ((coordCBase K b + u_hi * X ^ mC) ^ 2 + X * D ^ 2)))
                  (h i * f₀)) : ℝ)) *
              ((1 / (Fintype.card K : ℝ) ^ mC) *
                ∑ g_lo ∈ lowDegPoly K mC, φext ((coordCBase K b + u_hi * X ^ mC) + g_lo))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (Fintype.card K : ℝ) ^ (K_C - mC)) *
            ∑ _u_hi ∈ lowDegPoly K (K_C - mC), B_fiber := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u_hi _ => ?_) (by positivity)
          rw [abs_mul, Finset.abs_prod]
          have hsign : ∏ i : Fin m_tup,
              |(psi (resInf (S * (A i * ((coordCBase K b + u_hi * X ^ mC) ^ 2 + X * D ^ 2)))
                (h i * f₀)) : ℝ)| = 1 := by
            refine Finset.prod_eq_one fun i _ => ?_
            rcases psi_eq_one_or_neg_one
              (resInf (S * (A i * ((coordCBase K b + u_hi * X ^ mC) ^ 2 + X * D ^ 2))) (h i * f₀))
              with h1 | h1 <;> simp [h1]
          rw [hsign, one_mul]
          exact hfiber_bound u_hi
    _ = B_fiber := by
          rw [Finset.sum_const, nsmul_eq_mul, card_lowDegPoly, Nat.cast_pow,
            ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
    _ = (Fintype.card K : ℝ) ^ (Astar.natDegree + w.natDegree + J) *
          (2 : ℝ) ^ SG.card *
          (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2) := by
          dsimp only [B_fiber]; ring

end FixedDGeneralCorrelation

/-! ### 4. Unconditional general correlation bound eq. (5) and uniform root error eq. (8) -/

section GeneralCorrelationMain

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- **General multi-factor quantitative correlation bound (unconditional):**
combines `bad_D_count_bound`, `fixed_D_general_correlation_bound`, and `two_pow_omega_bound`. -/
theorem general_correlation_bound_multi
    {m_tup b d t J : ℕ} {A₀ B₀ u₀ v₀ S f₀ : K[X]} {A h : Fin m_tup → K[X]} {GdegMin : ℝ}
    (hA₀ : A₀ ≠ 0) (hv₀ : v₀ ≠ 0)
    (hdecomp : A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2)
    (hSmon : S.Monic) (hSbad : BadModulusContains A₀ B₀ S)
    (hAmon : ∀ i, (A i).Monic) (hAsq : ∀ i, Squarefree (A i)) (hAcopS : ∀ i, IsCoprime (A i) S)
    (hh : ∀ i, h i ∈ lowDegPoly K d)
    (hH : (∑ i : Fin m_tup, h i * (lcmBlock A / A i)) ≠ 0)
    (ht : t ≤ b / 2) (hJb : J ≤ b)
    (hdeg_hf : ∀ i, (h i * f₀).degree < (((S * A i).natDegree + b + J : ℕ) : WithBot ℕ))
    (hgap : d + t + max (S * u₀).natDegree (S * v₀).natDegree < 2 * (b / 2))
    (hGmin : ∀ D ∈ goodDSet K b t,
      GdegMin ≤ ((goodMod D (lcmBlock A)
        ((∑ i : Fin m_tup, h i * (lcmBlock A / A i)) * ((A₀ * S ^ 2) * (S * v₀)))).natDegree : ℝ)) :
    |(1 / (Fintype.card K : ℝ) ^ b) *
        ∑ B ∈ CP20.Divisor.monics K b,
          ∏ i : Fin m_tup, genCorrFactor A₀ B₀ S f₀ (A i) (h i) B| ≤
      3 * (Fintype.card K : ℝ) ^ (-(t : ℤ)) +
        (2 : ℝ) ^ (Fintype.card K ^ 20) *
          (Fintype.card K : ℝ) ^
            ((((lcmBlock A).natDegree + (A₀ * S ^ 2).natDegree + J : ℕ) : ℝ) -
              (9 / 20 : ℝ) * GdegMin) := by
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hq1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  set w := A₀ * S ^ 2
  set v := S * v₀
  set Astar := lcmBlock A
  set H := ∑ i : Fin m_tup, h i * (Astar / A i)
  let innerAvg : K[X] → ℝ := fun D =>
    (1 / (Fintype.card K : ℝ) ^ coordCDim b) *
      ∑ C ∈ coordCBox K b,
        ∏ i : Fin m_tup, genCorrFactor A₀ B₀ S f₀ (A i) (h i) (C ^ 2 + X * D ^ 2)
  have hrewrite :
      (1 / (Fintype.card K : ℝ) ^ b) *
        ∑ B ∈ CP20.Divisor.monics K b,
          ∏ i : Fin m_tup, genCorrFactor A₀ B₀ S f₀ (A i) (h i) B =
      (1 / (Fintype.card K : ℝ) ^ (b / 2)) * ∑ D ∈ coordDBox K b, innerAvg D := by
    rw [sum_monics_eq_sum_coord]
    simp only [innerAvg, ← Finset.mul_sum]
    rw [← mul_assoc, one_div_mul_one_div, ← pow_add, add_comm (b / 2), coordCDim_add_half]
  rw [hrewrite]
  have hbad_sub : badDSet K b t ⊆ coordDBox K b := by
    intro D hD
    rcases Finset.mem_union.mp hD with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · exact (Finset.mem_filter.mp h2).1
  have hdisj : Disjoint (badDSet K b t) (goodDSet K b t) := Finset.disjoint_sdiff
  have hunion : badDSet K b t ∪ goodDSet K b t = coordDBox K b :=
    Finset.union_sdiff_of_subset hbad_sub
  rw [← hunion, Finset.sum_union hdisj, mul_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Bad `D` contribution via `bad_D_count_bound`
    have hinner_le1 : ∀ D : K[X], |innerAvg D| ≤ 1 := by
      intro D
      dsimp only [innerAvg]
      rw [abs_mul, abs_of_pos (one_div_pos.mpr (by positivity : (0 : ℝ) < (Fintype.card K : ℝ) ^ coordCDim b))]
      calc
        (1 / (Fintype.card K : ℝ) ^ coordCDim b) *
            |∑ C ∈ coordCBox K b,
              ∏ i : Fin m_tup, genCorrFactor A₀ B₀ S f₀ (A i) (h i) (C ^ 2 + X * D ^ 2)|
            ≤ (1 / (Fintype.card K : ℝ) ^ coordCDim b) *
                ∑ C ∈ coordCBox K b,
                  |∏ i : Fin m_tup, genCorrFactor A₀ B₀ S f₀ (A i) (h i) (C ^ 2 + X * D ^ 2)| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
        _ ≤ (1 / (Fintype.card K : ℝ) ^ coordCDim b) * ∑ _C ∈ coordCBox K b, (1 : ℝ) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun C _ => ?_) (by positivity)
              rw [Finset.abs_prod]
              have hprod1 : ∀ s : Finset (Fin m_tup),
                  ∏ i ∈ s, |genCorrFactor A₀ B₀ S f₀ (A i) (h i) (C ^ 2 + X * D ^ 2)| ≤ 1 := by
                intro s
                induction s using Finset.induction_on with
                | empty => simp
                | @insert i s hi ih =>
                  rw [Finset.prod_insert hi]
                  calc
                    |genCorrFactor A₀ B₀ S f₀ (A i) (h i) (C ^ 2 + X * D ^ 2)| *
                        ∏ j ∈ s, |genCorrFactor A₀ B₀ S f₀ (A j) (h j) (C ^ 2 + X * D ^ 2)|
                        ≤ 1 * 1 := mul_le_mul (abs_genCorrFactor_le_one _ _ _ _ _ _ _) ih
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
      _ ≤ 3 * (Fintype.card K : ℝ) ^ (-(t : ℤ)) := (bad_D_count_bound ht).2.2.1
  · -- Good `D` contribution
    set D_exp : ℕ := Astar.natDegree + w.natDegree + J
    set Bgood : ℝ :=
      (2 : ℝ) ^ (Fintype.card K ^ 20) *
        (Fintype.card K : ℝ) ^ ((D_exp : ℝ) - (9 / 20 : ℝ) * GdegMin)
    have hBgood_nonneg : 0 ≤ Bgood := by positivity
    have hgood_term : ∀ D ∈ goodDSet K b t, |innerAvg D| ≤ Bgood := by
      intro D hD
      obtain ⟨_, hD0, _, _⟩ := mem_goodDSet_iff.mp hD
      have hfix := fixed_D_general_correlation_bound hA₀ hv₀ hdecomp hSmon hSbad
        hAmon hAsq hAcopS hh hD hH hJb hdeg_hf hgap
      set SG := goodPrimes D Astar (H * (w * v))
      set G := goodMod D Astar (H * (w * v))
      have hSG_prop : ∀ P ∈ SG, Irreducible P ∧ P.Monic := fun P hP => by
        obtain ⟨hPi, hPm, _⟩ := (CP20.Divisor.mem_primes hD0).mp (Finset.mem_filter.mp hP).1
        exact ⟨hPi, hPm⟩
      have hom := two_pow_omega_bound SG hSG_prop
      have hGge : GdegMin ≤ (G.natDegree : ℝ) := hGmin D hD
      have hexp_le : (D_exp : ℝ) + ((G.natDegree : ℝ) / 20) + (-(G.natDegree : ℝ) / 2) ≤
          (D_exp : ℝ) - (9 / 20 : ℝ) * GdegMin := by linarith
      calc
        |innerAvg D|
            ≤ (Fintype.card K : ℝ) ^ D_exp * (2 : ℝ) ^ SG.card *
                (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2) := hfix
        _ ≤ (Fintype.card K : ℝ) ^ D_exp *
              ((2 : ℝ) ^ (Fintype.card K ^ 20) * (Fintype.card K : ℝ) ^ ((G.natDegree : ℝ) / 20)) *
              (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul_of_nonneg_left hom (by positivity)
        _ = (2 : ℝ) ^ (Fintype.card K ^ 20) *
              ((Fintype.card K : ℝ) ^ (D_exp : ℝ) *
                (Fintype.card K : ℝ) ^ ((G.natDegree : ℝ) / 20) *
                (Fintype.card K : ℝ) ^ (-(G.natDegree : ℝ) / 2)) := by
            rw [Real.rpow_natCast]; ring
        _ = (2 : ℝ) ^ (Fintype.card K ^ 20) *
              (Fintype.card K : ℝ) ^
                ((D_exp : ℝ) + ((G.natDegree : ℝ) / 20) + (-(G.natDegree : ℝ) / 2)) := by
            rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
        _ ≤ Bgood :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp_le) (by positivity)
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

omit [Fintype K] in
/-- Degree bounds on `(u₀, v₀)` from `A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2` in characteristic 2. -/
private theorem decomp_natDegree_le {A₀ B₀ u₀ v₀ : K[X]}
    (hdecomp : A₀ * B₀ = u₀ ^ 2 + X * v₀ ^ 2) :
    u₀.natDegree ≤ A₀.natDegree + B₀.natDegree ∧
      v₀.natDegree ≤ A₀.natDegree + B₀.natDegree := by
  have hAB : (u₀ ^ 2 + X * v₀ ^ 2).natDegree ≤ A₀.natDegree + B₀.natDegree := by
    rw [← hdecomp]; exact natDegree_mul_le
  constructor
  · by_cases hu : u₀ = 0
    · simp [hu]
    · have hcoeff : (u₀ ^ 2 + X * v₀ ^ 2).coeff (2 * u₀.natDegree) ≠ 0 := by
        rw [coeff_char2_decomp_even]
        exact pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hu)
      have hle : 2 * u₀.natDegree ≤ (u₀ ^ 2 + X * v₀ ^ 2).natDegree :=
        le_natDegree_of_ne_zero hcoeff
      omega
  · by_cases hv : v₀ = 0
    · simp [hv]
    · have hcoeff : (u₀ ^ 2 + X * v₀ ^ 2).coeff (2 * v₀.natDegree + 1) ≠ 0 := by
        rw [coeff_char2_decomp_odd]
        exact pow_ne_zero 2 (leadingCoeff_ne_zero.mpr hv)
      have hle : 2 * v₀.natDegree + 1 ≤ (u₀ ^ 2 + X * v₀ ^ 2).natDegree :=
        le_natDegree_of_ne_zero hcoeff
      omega

/-- Explicit threshold `N₀(A₀, B₀, S, J) = max 1000 (1000 * (deg A₀ + deg B₀ + deg S + J + 1))`
for the general quadratic correlation and uniform root error bounds. -/
def genThreshold (A₀ B₀ S : K[X]) (J : ℕ) : ℕ :=
  max 1000 (1000 * (A₀.natDegree + B₀.natDegree + S.natDegree + J + 1))

omit [CharP K 2] in
/-- Numeric conversion of the explicit multi-factor bound to `corrConst K * q ^ (-n / 100)`. -/
private theorem general_correlation_numeric {n D_exp : ℕ}
    (hD_exp : 1000 * D_exp ≤ 10 * n) :
    3 * (Fintype.card K : ℝ) ^ (-((n / 50 : ℕ) : ℤ)) +
      (2 : ℝ) ^ (Fintype.card K ^ 20) *
        (Fintype.card K : ℝ) ^ ((D_exp : ℝ) - (9 / 20 : ℝ) * ((0.40 : ℝ) * (n : ℝ))) ≤
      corrConst K * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100) := by
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hq1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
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
  have hterm2 : (Fintype.card K : ℝ) ^ ((D_exp : ℝ) - (9 / 20 : ℝ) * ((0.40 : ℝ) * (n : ℝ))) ≤
      (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100) := by
    have hD_r : 1000 * (D_exp : ℝ) ≤ 10 * (n : ℝ) := by exact_mod_cast hD_exp
    have hexp : (D_exp : ℝ) - (9 / 20 : ℝ) * ((0.40 : ℝ) * (n : ℝ)) ≤ -(n : ℝ) / 100 := by
      linarith
    exact Real.rpow_le_rpow_of_exponent_le hq1 hexp
  unfold corrConst
  calc
    3 * (Fintype.card K : ℝ) ^ (-((n / 50 : ℕ) : ℤ)) +
        (2 : ℝ) ^ (Fintype.card K ^ 20) *
          (Fintype.card K : ℝ) ^ ((D_exp : ℝ) - (9 / 20 : ℝ) * ((0.40 : ℝ) * (n : ℝ)))
        ≤ 3 * ((Fintype.card K : ℝ) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100)) +
          (2 : ℝ) ^ (Fintype.card K ^ 20) * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100) :=
          add_le_add (mul_le_mul_of_nonneg_left hterm1 (by norm_num))
            (mul_le_mul_of_nonneg_left hterm2 (by positivity))
    _ = (3 * (Fintype.card K : ℝ) + (2 : ℝ) ^ (Fintype.card K ^ 20)) *
          (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100) := by ring

/-- **Unconditional general two-factor correlation bound (explicit constant & threshold):**
for any `n ≥ genThreshold A₀ B₀ S J`, `m = n - S.natDegree - J`, `d ≤ n / 10^6`, `r ≤ n / 1000`,
monic squarefree `A, A'` of degree `r` coprime to `S`, `h, h' ∈ lowDegPoly K d` with
`h * A' ≠ h' * A`, and any `f₀` with `f₀.natDegree ≤ n`:
`|(1 / q^(m + d - r)) * ∑ B ∈ monics K (m + d - r), genCorrFactor ... A h B * genCorrFactor ... A' h' B|
  ≤ corrConst K * q ^ (-n / 100)`. -/
theorem general_correlation_bound_eq5_explicit
    {A₀ B₀ S f₀ A A' h h' : K[X]} {n d r J : ℕ}
    (hA₀ : A₀ ≠ 0) (hcopAB : IsCoprime A₀ B₀)
    (hnsq : ¬ ∃ q : RatFunc K,
      algebraMap K[X] (RatFunc K) B₀ / algebraMap K[X] (RatFunc K) A₀ = q ^ 2)
    (hSmon : S.Monic) (hSbad : BadModulusContains A₀ B₀ S)
    (hn : genThreshold A₀ B₀ S J ≤ n)
    (hf₀ : f₀.natDegree ≤ n)
    (hd : d ≤ n / 1000000) (hr : r ≤ n / 1000)
    (hAmon : A.Monic) (hA'mon : A'.Monic)
    (hAsq : Squarefree A) (hA'sq : Squarefree A')
    (hAcopS : IsCoprime A S) (hA'copS : IsCoprime A' S)
    (hAdeg : A.natDegree = r) (hA'deg : A'.natDegree = r)
    (hh : h ∈ lowDegPoly K d) (hh' : h' ∈ lowDegPoly K d)
    (hne : h * A' ≠ h' * A) :
    let m := n - S.natDegree - J
    |(1 / (Fintype.card K : ℝ) ^ (m + d - r)) *
        ∑ B ∈ CP20.Divisor.monics K (m + d - r),
          genCorrFactor A₀ B₀ S f₀ A h B * genCorrFactor A₀ B₀ S f₀ A' h' B| ≤
      corrConst K * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100) := by
  intro m
  obtain ⟨⟨u₀, v₀⟩, hdecomp, _⟩ := exists_unique_quad_decomp A₀ B₀
  dsimp only at hdecomp
  have hv₀ : v₀ ≠ 0 := by
    intro hv0
    exact hnsq ((decomp_v_eq_zero_iff_div_isSquare_ratFunc hA₀ hcopAB hdecomp).mp hv0)
  obtain ⟨hu₀_le, hv₀_le⟩ := decomp_natDegree_le hdecomp
  set K₀ := A₀.natDegree + B₀.natDegree + S.natDegree + J + 1
  have hn1000 : 1000 ≤ n := (le_max_left _ _).trans hn
  have hK0_mul : 1000 * K₀ ≤ n := (le_max_right _ _).trans hn
  let At : Fin 2 → K[X] := ![A, A']
  let ht' : Fin 2 → K[X] := ![h, h']
  have hAtMon : ∀ i : Fin 2, (At i).Monic := fun i => by fin_cases i <;> assumption
  have hAtSq : ∀ i : Fin 2, Squarefree (At i) := fun i => by fin_cases i <;> assumption
  have hAtCopS : ∀ i : Fin 2, IsCoprime (At i) S := fun i => by fin_cases i <;> assumption
  have hht : ∀ i : Fin 2, ht' i ∈ lowDegPoly K d := fun i => by fin_cases i <;> assumption
  set Astar := lcmBlock At
  have hAstarMon : Astar.Monic := lcmBlock_monic hAtMon
  have hAstarDeg : Astar.natDegree ≤ 2 * r := by
    have hle := lcmBlock_natDegree_le hAtMon hAtSq
    rw [Fin.sum_univ_two] at hle
    have h0 : (At 0).natDegree = r := hAdeg
    have h1 : (At 1).natDegree = r := hA'deg
    rw [h0, h1] at hle
    change (lcmBlock At).natDegree ≤ 2 * r
    omega
  set H := ∑ i : Fin 2, ht' i * (Astar / At i)
  have hne_add : h * A' + h' * A ≠ 0 := by
    rw [← CharTwo.sub_eq_add]
    exact sub_ne_zero.mpr hne
  have hH_rel : H * (A * A') = Astar * (h * A' + h' * A) := by
    have h0 : A * (Astar / A) = Astar :=
      EuclideanDomain.mul_div_cancel' hAmon.ne_zero (dvd_lcmBlock hAtMon hAtSq 0)
    have h1 : A' * (Astar / A') = Astar :=
      EuclideanDomain.mul_div_cancel' hA'mon.ne_zero (dvd_lcmBlock hAtMon hAtSq 1)
    dsimp only [H]
    rw [Fin.sum_univ_two]
    simp only [At, ht', Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      (h * (Astar / A) + h' * (Astar / A')) * (A * A')
          = h * (A * (Astar / A)) * A' + h' * (A' * (Astar / A')) * A := by ring
      _ = h * Astar * A' + h' * Astar * A := by rw [h0, h1]
      _ = Astar * (h * A' + h' * A) := by ring
  have hH0 : H ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hH_rel
    exact mul_ne_zero hAstarMon.ne_zero hne_add hH_rel.symm
  have hHDeg : H.natDegree ≤ d + 2 * r := by
    have hterm_le : ∀ i : Fin 2, (ht' i * (Astar / At i)).natDegree ≤ d + 2 * r := by
      intro i
      by_cases hi0 : ht' i = 0
      · simp [hi0]
      · have hhi : (ht' i).natDegree < d :=
          (natDegree_lt_iff_degree_lt hi0).mpr (mem_lowDegPoly.mp (hht i))
        have hQle : (Astar / At i).natDegree ≤ Astar.natDegree := by
          have hdvd : (Astar / At i) ∣ Astar :=
            ⟨At i, by rw [mul_comm]; exact (EuclideanDomain.mul_div_cancel' (hAtMon i).ne_zero
              (dvd_lcmBlock hAtMon hAtSq i)).symm⟩
          exact natDegree_le_of_dvd hdvd hAstarMon.ne_zero
        exact natDegree_mul_le.trans (by omega)
    dsimp only [H]
    rw [Fin.sum_univ_two]
    exact (natDegree_add_le _ _).trans (max_le (hterm_le 0) (hterm_le 1))
  set w := A₀ * S ^ 2
  set v := S * v₀
  have hw0 : w ≠ 0 := mul_ne_zero hA₀ (pow_ne_zero 2 hSmon.ne_zero)
  have hv0 : v ≠ 0 := mul_ne_zero hSmon.ne_zero hv₀
  have hwDeg : w.natDegree ≤ 2 * K₀ := by
    dsimp only [w]
    have h1 : (A₀ * S ^ 2).natDegree ≤ A₀.natDegree + (S ^ 2).natDegree := natDegree_mul_le
    have h2 : (S ^ 2).natDegree ≤ 2 * S.natDegree := natDegree_pow_le
    omega
  have huDeg : (S * u₀).natDegree ≤ 2 * K₀ :=
    natDegree_mul_le.trans (by omega)
  have hvDeg : v.natDegree ≤ 2 * K₀ :=
    natDegree_mul_le.trans (by omega)
  have hd_mul : d * 1000000 ≤ n := Nat.mul_le_of_le_div 1000000 d n hd
  have hr_mul : r * 1000 ≤ n := Nat.mul_le_of_le_div 1000 r n hr
  have ht_mul : 50 * (n / 50) ≤ n := Nat.mul_div_le n 50
  set b := m + d - r
  have hu_mul : b - 1 ≤ 2 * (b / 2) := by
    have := Nat.div_add_mod b 2
    have := Nat.mod_lt b (by decide : 0 < 2)
    omega
  have ht : n / 50 ≤ b / 2 := by omega
  have hJb : J ≤ b := by omega
  have hgap : d + n / 50 + max (S * u₀).natDegree (S * v₀).natDegree < 2 * (b / 2) := by
    have hmax : max (S * u₀).natDegree (S * v₀).natDegree ≤ 2 * K₀ := max_le huDeg hvDeg
    omega
  have hdeg_hf : ∀ i : Fin 2, (ht' i * f₀).degree < (((S * At i).natDegree + b + J : ℕ) : WithBot ℕ) := by
    intro i
    by_cases h0 : ht' i * f₀ = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    · have hh0 : ht' i ≠ 0 := left_ne_zero_of_mul h0
      have hf0 : f₀ ≠ 0 := right_ne_zero_of_mul h0
      have hhlt : (ht' i).natDegree < d := (natDegree_lt_iff_degree_lt hh0).mpr (mem_lowDegPoly.mp (hht i))
      have hAiDeg : (At i).natDegree = r := by fin_cases i <;> assumption
      have hSAdeg : (S * At i).natDegree = S.natDegree + r := by
        rw [hSmon.natDegree_mul (hAtMon i), hAiDeg]
      rw [degree_eq_natDegree h0, natDegree_mul hh0 hf0, hSAdeg]
      exact_mod_cast (show (ht' i).natDegree + f₀.natDegree < S.natDegree + r + b + J by omega)
  have hGmin : ∀ D ∈ goodDSet K b (n / 50),
      (0.40 : ℝ) * (n : ℝ) ≤ ((goodMod D Astar (H * (w * v))).natDegree : ℝ) := by
    intro D hD
    obtain ⟨_, hD0, hDdeg, _⟩ := mem_goodDSet_iff.mp hD
    have hH_wv_ne : H * (w * v) ≠ 0 := mul_ne_zero hH0 (mul_ne_zero hw0 hv0)
    have hge := (bad_D_count_bound ht).2.2.2 D hD Astar (H * (w * v)) hAstarMon.ne_zero hH_wv_ne
    have hHwv_deg : (H * (w * v)).natDegree ≤ d + 2 * r + 4 * K₀ := by
      have h1 : (H * (w * v)).natDegree ≤ H.natDegree + (w * v).natDegree := natDegree_mul_le
      have h2 : (w * v).natDegree ≤ w.natDegree + v.natDegree := natDegree_mul_le
      omega
    have hnat : 40 * n ≤ 100 * (goodMod D Astar (H * (w * v))).natDegree := by omega
    have hreal : (40 : ℝ) * (n : ℝ) ≤ 100 * ((goodMod D Astar (H * (w * v))).natDegree : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hgen := general_correlation_bound_multi hA₀ hv₀ hdecomp hSmon hSbad
    hAtMon hAtSq hAtCopS hht hH0 ht hJb hdeg_hf hgap hGmin
  have hprod_simp :
      (∑ B ∈ CP20.Divisor.monics K b,
          ∏ i : Fin 2, genCorrFactor A₀ B₀ S f₀ (At i) (ht' i) B) =
        ∑ B ∈ CP20.Divisor.monics K b,
          genCorrFactor A₀ B₀ S f₀ A h B * genCorrFactor A₀ B₀ S f₀ A' h' B := by
    refine Finset.sum_congr rfl fun B _ => ?_
    simp [At, ht', Fin.prod_univ_two]
  rw [hprod_simp] at hgen
  have hD_exp : 1000 * (Astar.natDegree + w.natDegree + J) ≤ 10 * n := by omega
  exact hgen.trans (general_correlation_numeric hD_exp)

/-- **Unconditional general two-factor correlation bound (`general_correlation_bound_eq5`,
`CP20-Q4 §10` generalized Eq. (5)):**
for any general inseparable quadratic `Y = A₀ F² + B₀` (`A₀ ≠ 0`, `IsCoprime A₀ B₀`,
`B₀ / A₀` non-square in `RatFunc K`), fixed monic `S` containing all prime factors of
`A₀ * wronskian A₀ B₀`, and fixed top-coefficient count `J`, there exist `C₅ > 0` and `N₅ : ℕ`
(depending only on `K, A₀, B₀, S, J`) such that for all `n ≥ N₅`, `f₀` with `f₀.natDegree ≤ n`,
`m = n - S.natDegree - J`, `1 ≤ d ≤ n / 10^6`, `r ≤ n / 1000`, monic squarefree `A, A'`
coprime to `S` of degree `r`, and nonzero `h, h' ∈ lowDegPoly K d` with `h * A' ≠ h' * A`:
`|(1 / q^(m + d - r)) * ∑ B ∈ monics K (m + d - r), genCorrFactor A₀ B₀ S f₀ A h B *
    genCorrFactor A₀ B₀ S f₀ A' h' B| ≤ C₅ * q ^ (-(n : ℝ) / 100)`. -/
theorem general_correlation_bound_eq5
    {A₀ B₀ S : K[X]} (J : ℕ)
    (hA₀ : A₀ ≠ 0) (hcopAB : IsCoprime A₀ B₀)
    (hnsq : ¬ ∃ q : RatFunc K,
      algebraMap K[X] (RatFunc K) B₀ / algebraMap K[X] (RatFunc K) A₀ = q ^ 2)
    (hSmon : S.Monic) (hSbad : BadModulusContains A₀ B₀ S) :
    ∃ C₅ : ℝ, 0 < C₅ ∧ ∃ N₅ : ℕ,
      ∀ {n d r : ℕ} {f₀ A A' h h' : K[X]},
        N₅ ≤ n → f₀.natDegree ≤ n →
        1 ≤ d → d ≤ n / 1000000 → r ≤ n / 1000 →
        A.Monic → A'.Monic → Squarefree A → Squarefree A' →
        IsCoprime A S → IsCoprime A' S →
        A.natDegree = r → A'.natDegree = r →
        h ∈ lowDegPoly K d → h' ∈ lowDegPoly K d →
        h ≠ 0 → h' ≠ 0 → h * A' ≠ h' * A →
        let m := n - S.natDegree - J
        |(1 / (Fintype.card K : ℝ) ^ (m + d - r)) *
            ∑ B ∈ CP20.Divisor.monics K (m + d - r),
              genCorrFactor A₀ B₀ S f₀ A h B * genCorrFactor A₀ B₀ S f₀ A' h' B| ≤
          C₅ * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100) := by
  refine ⟨corrConst K, corrConst_pos K, genThreshold A₀ B₀ S J, ?_⟩
  intro n d r f₀ A A' h h' hn hf₀ _ hd hr hAmon hA'mon hAsq hA'sq hAcopS hA'copS
    hAdeg hA'deg hh hh' _ _ hne
  exact general_correlation_bound_eq5_explicit hA₀ hcopAB hnsq hSmon hSbad hn hf₀ hd hr
    hAmon hA'mon hAsq hA'sq hAcopS hA'copS hAdeg hA'deg hh hh' hne

/-- **Unconditional general single-factor correlation bound (explicit constant & threshold).** -/
theorem general_correlation_bound_eq5_single_explicit
    {A₀ B₀ S f₀ A h : K[X]} {n d r J : ℕ}
    (hA₀ : A₀ ≠ 0) (hcopAB : IsCoprime A₀ B₀)
    (hnsq : ¬ ∃ q : RatFunc K,
      algebraMap K[X] (RatFunc K) B₀ / algebraMap K[X] (RatFunc K) A₀ = q ^ 2)
    (hSmon : S.Monic) (hSbad : BadModulusContains A₀ B₀ S)
    (hn : genThreshold A₀ B₀ S J ≤ n)
    (hf₀ : f₀.natDegree ≤ n)
    (hd : d ≤ n / 1000000) (hr : r ≤ n / 1000)
    (hAmon : A.Monic) (hAsq : Squarefree A) (hAcopS : IsCoprime A S)
    (hAdeg : A.natDegree = r)
    (hh : h ∈ lowDegPoly K d) (hh0 : h ≠ 0) :
    let m := n - S.natDegree - J
    |(1 / (Fintype.card K : ℝ) ^ (m + d - r)) *
        ∑ B ∈ CP20.Divisor.monics K (m + d - r), genCorrFactor A₀ B₀ S f₀ A h B| ≤
      corrConst K * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100) := by
  intro m
  obtain ⟨⟨u₀, v₀⟩, hdecomp, _⟩ := exists_unique_quad_decomp A₀ B₀
  dsimp only at hdecomp
  have hv₀ : v₀ ≠ 0 := by
    intro hv0
    exact hnsq ((decomp_v_eq_zero_iff_div_isSquare_ratFunc hA₀ hcopAB hdecomp).mp hv0)
  obtain ⟨hu₀_le, hv₀_le⟩ := decomp_natDegree_le hdecomp
  set K₀ := A₀.natDegree + B₀.natDegree + S.natDegree + J + 1
  have hn1000 : 1000 ≤ n := (le_max_left _ _).trans hn
  have hK0_mul : 1000 * K₀ ≤ n := (le_max_right _ _).trans hn
  let At : Fin 1 → K[X] := fun _ => A
  let ht' : Fin 1 → K[X] := fun _ => h
  have hAtMon : ∀ i : Fin 1, (At i).Monic := fun _ => hAmon
  have hAtSq : ∀ i : Fin 1, Squarefree (At i) := fun _ => hAsq
  have hAtCopS : ∀ i : Fin 1, IsCoprime (At i) S := fun _ => hAcopS
  have hht : ∀ i : Fin 1, ht' i ∈ lowDegPoly K d := fun _ => hh
  have hAstar_eq : lcmBlock At = A := by
    dsimp only [lcmBlock, At]
    have hbi : (Finset.univ.biUnion fun _ : Fin 1 => CP20.Divisor.primes A) =
        CP20.Divisor.primes A := by ext P; simp
    rw [hbi, CP20.Divisor.squarefree_block hAmon hAsq]
  have hH_eq : (∑ i : Fin 1, ht' i * (lcmBlock At / At i)) = h := by
    rw [Fin.sum_univ_one]
    dsimp only [At, ht']
    rw [hAstar_eq, EuclideanDomain.div_self hAmon.ne_zero, mul_one]
  have hH0 : (∑ i : Fin 1, ht' i * (lcmBlock At / At i)) ≠ 0 := by rwa [hH_eq]
  set w := A₀ * S ^ 2
  set v := S * v₀
  have hw0 : w ≠ 0 := mul_ne_zero hA₀ (pow_ne_zero 2 hSmon.ne_zero)
  have hv0 : v ≠ 0 := mul_ne_zero hSmon.ne_zero hv₀
  have hwDeg : w.natDegree ≤ 2 * K₀ := by
    dsimp only [w]
    have h1 : (A₀ * S ^ 2).natDegree ≤ A₀.natDegree + (S ^ 2).natDegree := natDegree_mul_le
    have h2 : (S ^ 2).natDegree ≤ 2 * S.natDegree := natDegree_pow_le
    omega
  have huDeg : (S * u₀).natDegree ≤ 2 * K₀ := natDegree_mul_le.trans (by omega)
  have hvDeg : v.natDegree ≤ 2 * K₀ := natDegree_mul_le.trans (by omega)
  have hd_mul : d * 1000000 ≤ n := Nat.mul_le_of_le_div 1000000 d n hd
  have hr_mul : r * 1000 ≤ n := Nat.mul_le_of_le_div 1000 r n hr
  have ht_mul : 50 * (n / 50) ≤ n := Nat.mul_div_le n 50
  set b := m + d - r
  have hu_mul : b - 1 ≤ 2 * (b / 2) := by
    have := Nat.div_add_mod b 2
    have := Nat.mod_lt b (by decide : 0 < 2)
    omega
  have ht : n / 50 ≤ b / 2 := by omega
  have hJb : J ≤ b := by omega
  have hgap : d + n / 50 + max (S * u₀).natDegree (S * v₀).natDegree < 2 * (b / 2) := by
    have hmax : max (S * u₀).natDegree (S * v₀).natDegree ≤ 2 * K₀ := max_le huDeg hvDeg
    omega
  have hdeg_hf : ∀ i : Fin 1, (ht' i * f₀).degree < (((S * At i).natDegree + b + J : ℕ) : WithBot ℕ) := by
    intro _
    dsimp only [At, ht']
    by_cases h0 : h * f₀ = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
    · have hf0 : f₀ ≠ 0 := right_ne_zero_of_mul h0
      have hhlt : h.natDegree < d := (natDegree_lt_iff_degree_lt hh0).mpr (mem_lowDegPoly.mp hh)
      have hSAdeg : (S * A).natDegree = S.natDegree + r := by
        rw [hSmon.natDegree_mul hAmon, hAdeg]
      rw [degree_eq_natDegree h0, natDegree_mul hh0 hf0, hSAdeg]
      exact_mod_cast (show h.natDegree + f₀.natDegree < S.natDegree + r + b + J by omega)
  have hGmin : ∀ D ∈ goodDSet K b (n / 50),
      (0.40 : ℝ) * (n : ℝ) ≤
        ((goodMod D (lcmBlock At)
          ((∑ i : Fin 1, ht' i * (lcmBlock At / At i)) * (w * v))).natDegree : ℝ) := by
    intro D hD
    obtain ⟨_, _, hDdeg, _⟩ := mem_goodDSet_iff.mp hD
    have hH_wv_ne : (∑ i : Fin 1, ht' i * (lcmBlock At / At i)) * (w * v) ≠ 0 :=
      mul_ne_zero hH0 (mul_ne_zero hw0 hv0)
    have hge := (bad_D_count_bound ht).2.2.2 D hD (lcmBlock At)
      ((∑ i : Fin 1, ht' i * (lcmBlock At / At i)) * (w * v))
      (lcmBlock_monic hAtMon).ne_zero hH_wv_ne
    have hhh_lt : h.natDegree < d := (natDegree_lt_iff_degree_lt hh0).mpr (mem_lowDegPoly.mp hh)
    have hHwv_deg : ((∑ i : Fin 1, ht' i * (lcmBlock At / At i)) * (w * v)).natDegree ≤
        d + 4 * K₀ := by
      rw [hH_eq]
      have h1 : (h * (w * v)).natDegree ≤ h.natDegree + (w * v).natDegree := natDegree_mul_le
      have h2 : (w * v).natDegree ≤ w.natDegree + v.natDegree := natDegree_mul_le
      omega
    have hnat : 40 * n ≤ 100 * (goodMod D (lcmBlock At)
      ((∑ i : Fin 1, ht' i * (lcmBlock At / At i)) * (w * v))).natDegree := by
      have hAdeg_lcm : (lcmBlock At).natDegree = r := by rw [hAstar_eq, hAdeg]
      have hge' := (bad_D_count_bound ht).2.2.2 D hD (lcmBlock At)
        ((∑ i : Fin 1, ht' i * (lcmBlock At / At i)) * (w * v))
        (lcmBlock_monic hAtMon).ne_zero hH_wv_ne
      omega
    have hreal : (40 : ℝ) * (n : ℝ) ≤ 100 * ((goodMod D (lcmBlock At)
      ((∑ i : Fin 1, ht' i * (lcmBlock At / At i)) * (w * v))).natDegree : ℝ) := by
      exact_mod_cast hnat
    linarith
  have hgen := general_correlation_bound_multi hA₀ hv₀ hdecomp hSmon hSbad
    hAtMon hAtSq hAtCopS hht hH0 ht hJb hdeg_hf hgap hGmin
  have hprod_simp :
      (∑ B ∈ CP20.Divisor.monics K b,
          ∏ i : Fin 1, genCorrFactor A₀ B₀ S f₀ (At i) (ht' i) B) =
        ∑ B ∈ CP20.Divisor.monics K b, genCorrFactor A₀ B₀ S f₀ A h B := by
    refine Finset.sum_congr rfl fun B _ => ?_
    simp [At, ht']
  rw [hprod_simp] at hgen
  have hD_exp : 1000 * ((lcmBlock At).natDegree + w.natDegree + J) ≤ 10 * n := by
    rw [hAstar_eq, hAdeg]; omega
  exact hgen.trans (general_correlation_numeric hD_exp)

/-- **Unconditional general uniform single-factor root error bound (explicit constant & threshold):**
for any `n ≥ genThreshold A₀ B₀ S J`, `f₀.natDegree ≤ n`, `m = n - S.natDegree - J`,
`1 ≤ d ≤ n / 10^6`, and monic squarefree `U` coprime to `S` with `U.natDegree ≤ n / 1000`:
`|#{L ∈ sqfMultiples K U (m + d) : IsCoprime L S ∧ genRootInClass A₀ B₀ S f₀ m L} / q ^ m -
    #{L ∈ sqfMultiples K U (m + d) : IsCoprime L S} / q ^ (m + d)|
  ≤ corrConst K * q ^ (-(U.natDegree : ℝ) + d - (n : ℝ) / 100)`. -/
theorem general_uniform_root_error_eq8_explicit
    {A₀ B₀ S f₀ U : K[X]} {n d J : ℕ}
    (hA₀ : A₀ ≠ 0) (hcopAB : IsCoprime A₀ B₀)
    (hnsq : ¬ ∃ q : RatFunc K,
      algebraMap K[X] (RatFunc K) B₀ / algebraMap K[X] (RatFunc K) A₀ = q ^ 2)
    (hSmon : S.Monic) (hSbad : BadModulusContains A₀ B₀ S)
    (hn : genThreshold A₀ B₀ S J ≤ n)
    (hf₀ : f₀.natDegree ≤ n)
    (_hd1 : 1 ≤ d) (hd : d ≤ n / 1000000)
    (hUmon : U.Monic) (hUsq : Squarefree U) (hUcopS : IsCoprime U S)
    (hUdeg : U.natDegree ≤ n / 1000) :
    let m := n - S.natDegree - J
    |((((sqfMultiples K U (m + d)).filter
          (fun L => IsCoprime L S ∧ genRootInClass A₀ B₀ S f₀ m L)).card : ℝ) /
        (Fintype.card K : ℝ) ^ m) -
      ((((sqfMultiples K U (m + d)).filter (fun L => IsCoprime L S)).card : ℝ) /
        (Fintype.card K : ℝ) ^ (m + d))| ≤
      corrConst K * (Fintype.card K : ℝ) ^ (-(U.natDegree : ℝ) + (d : ℝ) - (n : ℝ) / 100) := by
  intro m
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  set r := U.natDegree
  set b := m + d - r
  set K₀ := A₀.natDegree + B₀.natDegree + S.natDegree + J + 1
  have hn1000 : 1000 ≤ n := (le_max_left _ _).trans hn
  have hK0_mul : 1000 * K₀ ≤ n := (le_max_right _ _).trans hn
  have hr_mul : r * 1000 ≤ n := Nat.mul_le_of_le_div 1000 r n hUdeg
  have hr_le : r ≤ m + d := by omega
  have hrb : r + b = m + d := by omega
  set T := (sqfMultiples K U (m + d)).filter (fun L => IsCoprime L S)
  -- Express LHS as `(1 / q ^ (m + d)) * ∑ L ∈ T, (q ^ d * genIndicator L - 1)`
  have hcard_in :
      (((sqfMultiples K U (m + d)).filter
          (fun L => IsCoprime L S ∧ genRootInClass A₀ B₀ S f₀ m L)).card : ℝ) =
        ∑ L ∈ T, (genIndicator A₀ B₀ S f₀ m L : ℝ) := by
    have hfilt : (sqfMultiples K U (m + d)).filter
        (fun L => IsCoprime L S ∧ genRootInClass A₀ B₀ S f₀ m L) =
        T.filter (fun L => genRootInClass A₀ B₀ S f₀ m L) := by
      ext L; simp [T, Finset.mem_filter, and_assoc]
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun L _ => ?_
    unfold genIndicator
    split_ifs <;> simp
  have hcard_all : ((T.card : ℝ)) = ∑ _L ∈ T, (1 : ℝ) := by
    simp
  have hlhs_eq :
      ((((sqfMultiples K U (m + d)).filter
          (fun L => IsCoprime L S ∧ genRootInClass A₀ B₀ S f₀ m L)).card : ℝ) /
        (Fintype.card K : ℝ) ^ m) -
      ((T.card : ℝ) / (Fintype.card K : ℝ) ^ (m + d)) =
      (1 / (Fintype.card K : ℝ) ^ (m + d)) *
        ∑ L ∈ T, ((Fintype.card K : ℝ) ^ d * (genIndicator A₀ B₀ S f₀ m L : ℝ) - 1) := by
    rw [hcard_in, hcard_all, pow_add, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp [hqpos.ne']
  rw [hlhs_eq]
  -- Reindex `L ∈ T` as `L = U * B`, `B ∈ monics K b` with `Squarefree (U * B) ∧ IsCoprime (U * B) S`
  have hsum_T_eq_B :
      ∑ L ∈ T, ((Fintype.card K : ℝ) ^ d * (genIndicator A₀ B₀ S f₀ m L : ℝ) - 1) =
      ∑ B ∈ CP20.Divisor.monics K b,
        (if Squarefree (U * B) ∧ IsCoprime (U * B) S then
          ((Fintype.card K : ℝ) ^ d * (genIndicator A₀ B₀ S f₀ m (U * B) : ℝ) - 1) else 0) := by
    rw [← Finset.sum_filter (p := fun B => Squarefree (U * B) ∧ IsCoprime (U * B) S)]
    have himage : T = ((CP20.Divisor.monics K b).filter
        (fun B => Squarefree (U * B) ∧ IsCoprime (U * B) S)).image (fun B => U * B) := by
      ext L
      rw [Finset.mem_filter, mem_sqfMultiples, Finset.mem_image]
      constructor
      · rintro ⟨⟨hLmon, hLdeg, hLsq, B, rfl⟩, hLcopS⟩
        have hBmon : B.Monic := hUmon.of_mul_monic_left hLmon
        rw [hUmon.natDegree_mul hBmon] at hLdeg
        refine ⟨B, Finset.mem_filter.mpr
          ⟨CP20.Divisor.mem_monics.mpr ⟨hBmon, by omega⟩, hLsq, hLcopS⟩, rfl⟩
      · rintro ⟨B, hB, rfl⟩
        obtain ⟨hBmon_mem, hsq, hcopS⟩ := Finset.mem_filter.mp hB
        obtain ⟨hBmon, hBdeg⟩ := CP20.Divisor.mem_monics.mp hBmon_mem
        exact ⟨⟨hUmon.mul hBmon, by rw [hUmon.natDegree_mul hBmon, hBdeg]; omega,
          hsq, dvd_mul_right U B⟩, hcopS⟩
    have hinj : Set.InjOn (fun B => U * B)
        ↑((CP20.Divisor.monics K b).filter (fun B => Squarefree (U * B) ∧ IsCoprime (U * B) S)) :=
      fun _ _ _ _ heq => mul_left_cancel₀ hUmon.ne_zero heq
    rw [himage, Finset.sum_image hinj]
  -- Expand each `B` via `general_fourier_detector_sub_one`
  have hdet_B : ∀ B ∈ CP20.Divisor.monics K b,
      (if Squarefree (U * B) ∧ IsCoprime (U * B) S then
          ((Fintype.card K : ℝ) ^ d * (genIndicator A₀ B₀ S f₀ m (U * B) : ℝ) - 1) else 0) =
      ∑ h ∈ (lowDegPoly K d).erase 0, genCorrFactor A₀ B₀ S f₀ U h B := by
    intro B hB
    obtain ⟨hBmon, hBdeg⟩ := CP20.Divisor.mem_monics.mp hB
    by_cases hsupp : Squarefree (U * B) ∧ IsCoprime (U * B) S
    · rw [ite_eq_left hsupp]
      have hUBmon : (U * B).Monic := hUmon.mul hBmon
      have hUBdeg : (U * B).natDegree = m + d := by rw [hUmon.natDegree_mul hBmon, hBdeg]; omega
      have hint := general_fourier_detector_sub_one (A₀ := A₀) (B₀ := B₀) (S := S) (f₀ := f₀)
        hUBmon hUBdeg
      have hcast : ((Fintype.card K : ℝ) ^ d * (genIndicator A₀ B₀ S f₀ m (U * B) : ℝ) - 1) =
          ∑ h ∈ (lowDegPoly K d).erase 0,
            (psi (resInf (U * B) (h * genRootMod A₀ B₀ S f₀ (U * B))) : ℝ) := by
        have := congrArg (Int.cast : ℤ → ℝ) hint
        push_cast at this
        exact this
      rw [hcast]
      refine Finset.sum_congr rfl fun h _ => ?_
      unfold genCorrFactor
      rw [ite_eq_left hsupp]
    · rw [ite_eq_right hsupp]
      symm
      refine Finset.sum_eq_zero fun h _ => ?_
      unfold genCorrFactor
      rw [ite_eq_right hsupp]
  rw [hsum_T_eq_B, Finset.sum_congr rfl hdet_B, Finset.sum_comm]
  have hrew :
      (1 / (Fintype.card K : ℝ) ^ (m + d)) *
        ∑ h ∈ (lowDegPoly K d).erase 0, ∑ B ∈ CP20.Divisor.monics K b,
          genCorrFactor A₀ B₀ S f₀ U h B =
      (Fintype.card K : ℝ) ^ (-(r : ℝ)) *
        ∑ h ∈ (lowDegPoly K d).erase 0,
          ((1 / (Fintype.card K : ℝ) ^ b) *
            ∑ B ∈ CP20.Divisor.monics K b, genCorrFactor A₀ B₀ S f₀ U h B) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Real.rpow_neg hqpos.le, Real.rpow_natCast]
    have hpow : (Fintype.card K : ℝ) ^ (m + d) =
        (Fintype.card K : ℝ) ^ r * (Fintype.card K : ℝ) ^ b := by
      rw [← pow_add, hrb]
    rw [hpow]
    field_simp [hqpos.ne']
  rw [hrew, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hqpos _)]
  calc
    (Fintype.card K : ℝ) ^ (-(r : ℝ)) *
        |∑ h ∈ (lowDegPoly K d).erase 0,
          ((1 / (Fintype.card K : ℝ) ^ b) *
            ∑ B ∈ CP20.Divisor.monics K b, genCorrFactor A₀ B₀ S f₀ U h B)|
        ≤ (Fintype.card K : ℝ) ^ (-(r : ℝ)) *
            ∑ h ∈ (lowDegPoly K d).erase 0,
              |(1 / (Fintype.card K : ℝ) ^ b) *
                ∑ B ∈ CP20.Divisor.monics K b, genCorrFactor A₀ B₀ S f₀ U h B| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (Fintype.card K : ℝ) ^ (-(r : ℝ)) *
          ∑ _h ∈ (lowDegPoly K d).erase 0,
            (corrConst K * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h hh => ?_) (by positivity)
          obtain ⟨hh0, hhmem⟩ := Finset.mem_erase.mp hh
          exact general_correlation_bound_eq5_single_explicit hA₀ hcopAB hnsq hSmon hSbad
            hn hf₀ hd hUdeg hUmon hUsq hUcopS rfl hhmem hh0
    _ ≤ (Fintype.card K : ℝ) ^ (-(r : ℝ)) *
          ((Fintype.card K : ℝ) ^ d * (corrConst K * (Fintype.card K : ℝ) ^ (-(n : ℝ) / 100))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by
            have := corrConst_pos K; positivity)) (by positivity)
          have hcard : ((lowDegPoly K d).erase 0).card ≤ Fintype.card K ^ d :=
            Finset.card_erase_le.trans (le_of_eq (card_lowDegPoly K d))
          exact_mod_cast hcard
    _ = corrConst K * (Fintype.card K : ℝ) ^ (-(r : ℝ) + (d : ℝ) - (n : ℝ) / 100) := by
          rw [← Real.rpow_natCast (Fintype.card K : ℝ) d,
            show -(r : ℝ) + (d : ℝ) - (n : ℝ) / 100 =
              (-(r : ℝ) + (d : ℝ)) + (-(n : ℝ) / 100) by ring,
            Real.rpow_add hqpos, Real.rpow_add hqpos]
          ring

/-- **Unconditional general uniform single-factor root error bound
(`general_uniform_root_error_eq8`, `CP20-Q4 §10` generalized Eq. (8)):**
for any general inseparable quadratic `Y = A₀ F² + B₀` (`A₀ ≠ 0`, `IsCoprime A₀ B₀`,
`B₀ / A₀` non-square in `RatFunc K`), fixed monic `S` containing all prime factors of
`A₀ * wronskian A₀ B₀`, and fixed top-coefficient count `J`, there exist `C₈ > 0` and `N₈ : ℕ`
(depending only on `K, A₀, B₀, S, J`) such that for all `n ≥ N₈`, `f₀` with `f₀.natDegree ≤ n`,
`m = n - S.natDegree - J`, `1 ≤ d ≤ n / 10^6`, and monic squarefree `U` coprime to `S` with
`U.natDegree ≤ n / 1000`:
`|#{L ∈ sqfMultiples K U (m + d) : IsCoprime L S ∧ genRootInClass A₀ B₀ S f₀ m L} / q ^ m -
    #{L ∈ sqfMultiples K U (m + d) : IsCoprime L S} / q ^ (m + d)|
  ≤ C₈ * q ^ (-(U.natDegree : ℝ) + d - (n : ℝ) / 100)`. -/
theorem general_uniform_root_error_eq8
    {A₀ B₀ S : K[X]} (J : ℕ)
    (hA₀ : A₀ ≠ 0) (hcopAB : IsCoprime A₀ B₀)
    (hnsq : ¬ ∃ q : RatFunc K,
      algebraMap K[X] (RatFunc K) B₀ / algebraMap K[X] (RatFunc K) A₀ = q ^ 2)
    (hSmon : S.Monic) (hSbad : BadModulusContains A₀ B₀ S) :
    ∃ C₈ : ℝ, 0 < C₈ ∧ ∃ N₈ : ℕ,
      ∀ {n d : ℕ} {f₀ U : K[X]},
        N₈ ≤ n → f₀.natDegree ≤ n →
        1 ≤ d → d ≤ n / 1000000 →
        U.Monic → Squarefree U → IsCoprime U S → U.natDegree ≤ n / 1000 →
        let m := n - S.natDegree - J
        |((((sqfMultiples K U (m + d)).filter
              (fun L => IsCoprime L S ∧ genRootInClass A₀ B₀ S f₀ m L)).card : ℝ) /
            (Fintype.card K : ℝ) ^ m) -
          ((((sqfMultiples K U (m + d)).filter (fun L => IsCoprime L S)).card : ℝ) /
            (Fintype.card K : ℝ) ^ (m + d))| ≤
          C₈ * (Fintype.card K : ℝ) ^ (-(U.natDegree : ℝ) + (d : ℝ) - (n : ℝ) / 100) := by
  refine ⟨corrConst K, corrConst_pos K, genThreshold A₀ B₀ S J, ?_⟩
  intro n d f₀ U hn hf₀ hd1 hd hUmon hUsq hUcopS hUdeg
  exact general_uniform_root_error_eq8_explicit hA₀ hcopAB hnsq hSmon hSbad
    hn hf₀ hd1 hd hUmon hUsq hUcopS hUdeg

end GeneralCorrelationMain

end BHQ4

#print axioms BHQ4.general_large_divisor_iff
#print axioms BHQ4.card_corrAdmissibleClass_large_divisor
#print axioms BHQ4.general_fourier_detector
#print axioms BHQ4.general_fourier_detector_sub_one
#print axioms BHQ4.resInf_eq_of_sub_degree_lt
#print axioms BHQ4.resInf_second_term_const_on_fiber
#print axioms BHQ4.fixed_D_general_correlation_bound
#print axioms BHQ4.general_correlation_bound_multi
#print axioms BHQ4.general_correlation_bound_eq5_explicit
#print axioms BHQ4.general_correlation_bound_eq5
#print axioms BHQ4.general_correlation_bound_eq5_single_explicit
#print axioms BHQ4.general_uniform_root_error_eq8_explicit
#print axioms BHQ4.general_uniform_root_error_eq8
