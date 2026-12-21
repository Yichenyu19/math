import BHQ4.GeneralOuterBound
import BHQ4.GeneralCorrelation
import BHQ4.GeneralInnerClosure

/-!
# 一般不可分二次式的不可约值计数

在特征二有限域上组合外区、相关和与内区三个估计。最终定理只要求系数、非平方性和首项条件。
-/

noncomputable section
open scoped Classical
open Polynomial

namespace BHQ4

section GeneralUnconditionalAssembly

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- 规范首一坏模数 `monicBadMod A₀ B₀ := monicPart (badModQuad A₀ B₀)`。 -/
def monicBadMod (A₀ B₀ : K[X]) : K[X] :=
  monicPart (badModQuad A₀ B₀)

theorem monicBadMod_monic (A₀ B₀ : K[X]) : (monicBadMod A₀ B₀).Monic :=
  monicPart_monic _

/-- `badModQuad A₀ B₀` 包含 `A₀ * wronskian A₀ B₀` 的全部不可约因子。 -/
theorem badModQuad_contains_primes {A₀ B₀ : K[X]} (hA₀ : A₀ ≠ 0)
    (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2) :
    BadModulusContains A₀ B₀ (monicBadMod A₀ B₀) := by
  obtain ⟨_, _, _, hfac, hUV⟩ := quad_decomp_spec (B₀ := B₀) hA₀
  have hbad_ne : badModQuad A₀ B₀ ≠ 0 := badModQuad_ne_zero hA₀ hnonsq
  intro P hP hPdvd
  rw [monicBadMod, dvd_monicPart_iff hbad_ne]
  have hW : wronskian A₀ B₀ = quadE A₀ ^ 2 * quadV1 A₀ B₀ ^ 2 := by
    have hAB : A₀ * B₀ = (quadE A₀ * quadU1 A₀ B₀) ^ 2 + X * (quadE A₀ * quadV1 A₀ B₀) ^ 2 := by
      calc A₀ * B₀ = (quadA1 A₀ * quadE A₀ ^ 2) * B₀ := congrArg (· * B₀) hfac
        _ = quadE A₀ ^ 2 * (quadA1 A₀ * B₀) := by ring
        _ = quadE A₀ ^ 2 * (quadU1 A₀ B₀ ^ 2 + X * quadV1 A₀ B₀ ^ 2) := by rw [hUV]
        _ = (quadE A₀ * quadU1 A₀ B₀) ^ 2 + X * (quadE A₀ * quadV1 A₀ B₀) ^ 2 := by ring
    have hd := wronskian_eq_sq_of_decomp hAB
    rw [hd]; ring
  have hmul : A₀ * wronskian A₀ B₀ =
      quadA1 A₀ * quadE A₀ ^ 4 * quadV1 A₀ B₀ ^ 2 := by
    calc A₀ * wronskian A₀ B₀
        = (quadA1 A₀ * quadE A₀ ^ 2) * (quadE A₀ ^ 2 * quadV1 A₀ B₀ ^ 2) := by
            rw [hW]; exact congrArg (· * _) hfac
      _ = quadA1 A₀ * quadE A₀ ^ 4 * quadV1 A₀ B₀ ^ 2 := by ring
  rw [hmul] at hPdvd
  unfold badModQuad quadM0
  rcases hP.prime.dvd_or_dvd hPdvd with h1 | hV2
  · rcases hP.prime.dvd_or_dvd h1 with hA1 | hE4
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hA1 _) _
    · have hE : P ∣ quadE A₀ := hP.prime.dvd_of_dvd_pow hE4
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hE _) _
  · exact dvd_mul_of_dvd_right hV2 _

/-- 非平方假设等价于 `wronskian A₀ B₀ ≠ 0`。 -/
theorem wronskian_ne_zero_of_nonsq {A₀ B₀ : K[X]} (_hA₀ : A₀ ≠ 0)
    (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2) :
    wronskian A₀ B₀ ≠ 0 := by
  obtain ⟨⟨u₀, v₀⟩, hdecomp, _⟩ := exists_unique_quad_decomp A₀ B₀
  dsimp only at hdecomp
  rw [wronskian_eq_sq_of_decomp hdecomp]
  intro hv2
  have hv0 : v₀ = 0 := by simpa [sq] using hv2
  exact hnonsq ((decomp_v_eq_zero_iff_exists_sq hdecomp).mp hv0)

/-- 同步满足 `GeneralInnerClosure` 的 `primes` 版本坏素因子包含条件。 -/
theorem monicBadMod_primes_dvd {A₀ B₀ : K[X]} (hA₀ : A₀ ≠ 0)
    (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2) :
    ∀ P ∈ CP20.Divisor.primes (A₀ * wronskian A₀ B₀), P ∣ monicBadMod A₀ B₀ := by
  intro P hP
  have hne : A₀ * wronskian A₀ B₀ ≠ 0 :=
    mul_ne_zero hA₀ (wronskian_ne_zero_of_nonsq hA₀ hnonsq)
  have hPmem := (CP20.Divisor.mem_primes hne (P := P)).mp hP
  exact badModQuad_contains_primes hA₀ hnonsq P hPmem.1 hPmem.2.2

omit [CharP K 2] in
/-- 精确集合相等：`congrClass K γ n S f₀ = polyClass K S f₀ (n - S.natDegree)`。 -/
theorem congrClass_eq_polyClass {γ : K} (_hγ : γ ≠ 0) {n : ℕ} {S f₀ : K[X]}
    (hSmon : S.Monic) (hSn : S.natDegree ≤ n) (hf₀ : f₀ ∈ polyBox K γ n) :
    congrClass K γ n S f₀ = polyClass K S f₀ (n - S.natDegree) := by
  ext F
  simp only [congrClass, Finset.mem_filter, polyClass, Finset.mem_image]
  constructor
  · rintro ⟨hFbox, ⟨T, hFT⟩⟩
    have hFsub : (F - f₀).degree < (n : WithBot ℕ) := by
      obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.mp hFbox
      obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hf₀
      have hrew : C γ * X ^ n + g₁ - (C γ * X ^ n + g₀) = g₁ - g₀ := by ring
      rw [hrew]
      exact (degree_sub_le g₁ g₀).trans_lt
        (max_lt ((mem_lowDegPoly).mp hg₁) ((mem_lowDegPoly).mp hg₀))
    have hTmem : T ∈ lowDegPoly K (n - S.natDegree) := by
      rw [mem_lowDegPoly]
      by_cases hT0 : T = 0
      · subst hT0; simp
      · have hST0 : S * T ≠ 0 := mul_ne_zero hSmon.ne_zero hT0
        rw [hFT, degree_eq_natDegree hST0, natDegree_mul hSmon.ne_zero hT0] at hFsub
        have hlt : S.natDegree + T.natDegree < n := by exact_mod_cast hFsub
        rw [degree_eq_natDegree hT0]
        exact_mod_cast (show T.natDegree < n - S.natDegree by omega)
    refine ⟨T, hTmem, ?_⟩
    linear_combination -hFT
  · rintro ⟨T, hTmem, rfl⟩
    refine ⟨?_, ⟨T, by ring⟩⟩
    have hSTdeg : (S * T).degree < (n : WithBot ℕ) := by
      rw [mem_lowDegPoly] at hTmem
      by_cases hT0 : T = 0
      · subst hT0; simp
      · have hST0 : S * T ≠ 0 := mul_ne_zero hSmon.ne_zero hT0
        rw [degree_eq_natDegree hT0] at hTmem
        have hlt : T.natDegree < n - S.natDegree := by exact_mod_cast hTmem
        rw [degree_eq_natDegree hST0, natDegree_mul hSmon.ne_zero hT0]
        exact_mod_cast (show S.natDegree + T.natDegree < n by omega)
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hf₀
    have hsum_mem : g₀ + S * T ∈ lowDegPoly K n := by
      rw [mem_lowDegPoly]
      exact (degree_add_le g₀ (S * T)).trans_lt (max_lt ((mem_lowDegPoly).mp hg₀) hSTdeg)
    rw [show C γ * X ^ n + g₀ + S * T = C γ * X ^ n + (g₀ + S * T) by ring]
    exact Finset.mem_image.mpr ⟨g₀ + S * T, hsum_mem, rfl⟩

/-- `genRootMod` 与 `classRootMod` 在合法无平方模数上逐点相等。 -/
theorem genRootMod_eq_classRootMod {A₀ B₀ S f₀ L : K[X]}
    (hL : L.Monic) (hsq : Squarefree L) (hcopA : IsCoprime L A₀) (hcopS : IsCoprime L S) :
    genRootMod A₀ B₀ S f₀ L = classRootMod A₀ B₀ S f₀ L := by
  have huniq := existsUnique_classRootMod (A₀ := A₀) (B₀ := B₀) (S := S) (f₀ := f₀)
    hL hsq hcopA hcopS
  have h1 : (genRootMod A₀ B₀ S f₀ L).degree < L.degree ∧
      L ∣ (A₀ * (f₀ + S * genRootMod A₀ B₀ S f₀ L) ^ 2 + B₀) := by
    refine ⟨genRootMod_degree_lt hL, ?_⟩
    have hdvd := dvd_quad_admissible_iff_dvd_sub_genRootMod (A₀ := A₀) (B₀ := B₀) (S := S) (f₀ := f₀)
      hL hsq hcopA hcopS (genRootMod A₀ B₀ S f₀ L)
    exact hdvd.mpr (by simp)
  have h2 := classRootMod_spec (A₀ := A₀) (B₀ := B₀) (S := S) (f₀ := f₀) hL hsq hcopA hcopS
  exact huniq.unique h1 h2

/-- `genCorrFactor` 与 `fGen` 在首一互素支集上逐点一致。 -/
theorem genCorrFactor_eq_fGen {A₀ B₀ S f₀ A h B : K[X]}
    (hSmon : S.Monic) (hSbad : BadModulusContains A₀ B₀ S)
    (hAmon : A.Monic) (hBmon : B.Monic) :
    genCorrFactor A₀ B₀ S f₀ A h B = fGen A₀ B₀ S f₀ A h B := by
  unfold genCorrFactor fGen
  split_ifs with hcond
  · have hABmon : (A * B).Monic := hAmon.mul hBmon
    have hcopA : IsCoprime (A * B) A₀ := isCoprime_A0_of_isCoprime_S hSmon hSbad hcond.2
    rw [genRootMod_eq_classRootMod hABmon hcond.1 hcopA hcond.2]
  · rfl

/-- 非平方条件在 `K[X]` 与 `RatFunc K` 之间的无参数等价转换。 -/
theorem nonsq_ratFunc_iff {A₀ B₀ : K[X]} (hA₀ : A₀ ≠ 0) :
    (¬ ∃ R : K[X], A₀ * B₀ = R ^ 2) ↔
      (¬ ∃ q : RatFunc K,
        algebraMap K[X] (RatFunc K) B₀ / algebraMap K[X] (RatFunc K) A₀ = q ^ 2) := by
  obtain ⟨⟨u₀, v₀⟩, hdecomp, _⟩ := exists_unique_quad_decomp A₀ B₀
  dsimp only at hdecomp
  exact not_congr (exists_sq_mul_iff_div_isSquare_fractionRing (F := RatFunc K) hA₀ hdecomp)

/-- 由 `GeneralOuterBound` 无条件构造 `GeneralOuterHyp K A₀ B₀ (monicBadMod A₀ B₀)`（取 `J = 0`）。 -/
theorem generalOuterHyp_holds {A₀ B₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀) (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2) :
    GeneralOuterHyp K A₀ B₀ (monicBadMod A₀ B₀) where
  wronskian_ne_zero := wronskian_ne_zero_of_nonsq hA₀ hnonsq
  outer_decay := by
    set S := monicBadMod A₀ B₀
    have hSmon : S.Monic := monicBadMod_monic A₀ B₀
    have hS0 : S ≠ 0 := hSmon.ne_zero
    have hbad_ne : badModQuad A₀ B₀ ≠ 0 := badModQuad_ne_zero hA₀ hnonsq
    have hbad : badModQuad A₀ B₀ ∣ S := (dvd_monicPart_iff hbad_ne).mpr dvd_rfl
    obtain ⟨c, hcpos, N₀, hbound⟩ := general_outer_coeff_full_deg_bound (K := K) hA₀ hcop hnonsq
    refine ⟨0, 1, zero_lt_one, c, hcpos, max N₀ S.natDegree, ?_⟩
    intro n hn γ hγ f₀ hf₀ hadm m d hd_lo hd_hi
    have hSn : S.natDegree ≤ n := le_trans (le_max_right N₀ S.natDegree) hn
    have hN₀ : N₀ ≤ n := le_trans (le_max_left N₀ S.natDegree) hn
    have hm_eq : m = n - S.natDegree := by simp [m]
    have hcoeff_eq : genOuterCoeff K A₀ B₀ S f₀ m (n - d) =
        generalOuterCoeffAtDeg K A₀ B₀ γ n S f₀ (n - d) := by
      unfold genOuterCoeff generalOuterCoeffAtDeg
      rw [hm_eq, congrClass_eq_polyClass hγ hSmon hSn hf₀]
    rw [hcoeff_eq, one_mul]
    exact hbound n hN₀ hγ hS0 hbad hadm d hd_lo hd_hi

/-- 由 `GeneralCorrelation`（内嵌 `WeilKloosterman`）绝对无条件构造 `GeneralCorrelationHyp K A₀ B₀ (monicBadMod A₀ B₀)`。 -/
theorem generalCorrelationHyp_holds {A₀ B₀ : K[X]}
    (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀) (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2) :
    GeneralCorrelationHyp K A₀ B₀ (monicBadMod A₀ B₀) where
  corr_eq5 := by
    intro J
    set S := monicBadMod A₀ B₀
    have hSmon : S.Monic := monicBadMod_monic A₀ B₀
    have hSbad : BadModulusContains A₀ B₀ S := badModQuad_contains_primes hA₀ hnonsq
    have hnsq_rat := (nonsq_ratFunc_iff hA₀).mp hnonsq
    obtain ⟨C₅, hC₅, N₅, hbound⟩ :=
      general_correlation_bound_eq5 (K := K) (A₀ := A₀) (B₀ := B₀) (S := S) J
        hA₀ hcop hnsq_rat hSmon hSbad
    refine ⟨C₅, hC₅, N₅, ?_⟩
    intro n d r hn hd1 hd hr γ hγ f₀ hf₀ _hadm m A A' hA hA' h h' hh hh' hh0 hh'0 hne
    have hf₀_deg : f₀.natDegree ≤ n := ((mem_polyBox hγ).mp hf₀).1.le
    have hmn : m ≤ n := by omega
    have hd_n : d ≤ n / 1000000 := le_trans hd (Nat.div_le_div_right hmn)
    have hr_n : r ≤ n / 1000 := le_trans hr (Nat.div_le_div_right hmn)
    rw [sqfMonicsCoprime, Finset.mem_filter, mem_sqfMonics] at hA hA'
    have h5 := hbound hn hf₀_deg hd1 hd_n hr_n
      hA.1.1 hA'.1.1 hA.1.2.2 hA'.1.2.2 hA.2 hA'.2 hA.1.2.1 hA'.1.2.1 hh hh' hh0 hh'0 hne
    dsimp only at h5
    have hsum_eq :
        ∑ B ∈ CP20.Divisor.monics K (m + d - r),
          genCorrFactor A₀ B₀ S f₀ A h B * genCorrFactor A₀ B₀ S f₀ A' h' B =
        ∑ B ∈ CP20.Divisor.monics K (m + d - r),
          fGen A₀ B₀ S f₀ A h B * fGen A₀ B₀ S f₀ A' h' B := by
      refine Finset.sum_congr rfl fun B hB => ?_
      have hBmon : B.Monic := (CP20.Divisor.mem_monics.mp hB).1
      rw [genCorrFactor_eq_fGen hSmon hSbad hA.1.1 hBmon,
          genCorrFactor_eq_fGen hSmon hSbad hA'.1.1 hBmon]
    rw [show n - S.natDegree - J = m from rfl] at h5
    rw [hsum_eq] at h5
    have hq1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := K)
    have hexp : -(n : ℝ) / 100 ≤ -(m : ℝ) / 100 := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    exact h5.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp) (le_of_lt hC₅))
  unif_eq8 := by
    intro J
    set S := monicBadMod A₀ B₀
    have hSmon : S.Monic := monicBadMod_monic A₀ B₀
    have hSbad : BadModulusContains A₀ B₀ S := badModQuad_contains_primes hA₀ hnonsq
    have hnsq_rat := (nonsq_ratFunc_iff hA₀).mp hnonsq
    obtain ⟨C₈, hC₈, N₈, hbound⟩ :=
      general_uniform_root_error_eq8 (K := K) (A₀ := A₀) (B₀ := B₀) (S := S) J
        hA₀ hcop hnsq_rat hSmon hSbad
    refine ⟨C₈, hC₈, N₈, ?_⟩
    intro n d hn hd1 hd γ hγ f₀ hf₀ _hadm m U hUmon hUsq hUcopS hUdeg
    have hf₀_deg : f₀.natDegree ≤ n := ((mem_polyBox hγ).mp hf₀).1.le
    have hmn : m ≤ n := by omega
    have hd_n : d ≤ n / 1000000 := le_trans hd (Nat.div_le_div_right hmn)
    have hUdeg_n : U.natDegree ≤ n / 1000 := le_trans hUdeg (Nat.div_le_div_right hmn)
    have h8 := hbound hn hf₀_deg hd1 hd_n hUmon hUsq hUcopS hUdeg_n
    dsimp only at h8
    rw [show n - S.natDegree - J = m from rfl] at h8
    have hfilt_eq :
        ((sqfMultiples K U (m + d)).filter
          (fun L => IsCoprime L S ∧ genRootInClass A₀ B₀ S f₀ m L)) =
        ((sqfMultiplesCoprime K S U (m + d)).filter
          (fun L => classRootMod A₀ B₀ S f₀ L ∈ lowDegPoly K m)) := by
      ext L
      rw [sqfMultiplesCoprime, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      unfold genRootInClass
      constructor
      · rintro ⟨hL1, hLcopS, hgen⟩
        have hLmem := mem_sqfMultiples.mp hL1
        have hLcopA : IsCoprime L A₀ := isCoprime_A0_of_isCoprime_S hSmon hSbad hLcopS
        rw [genRootMod_eq_classRootMod hLmem.1 hLmem.2.2.1 hLcopA hLcopS] at hgen
        exact ⟨⟨hL1, hLcopS⟩, hgen⟩
      · rintro ⟨⟨hL1, hLcopS⟩, hcls⟩
        have hLmem := mem_sqfMultiples.mp hL1
        have hLcopA : IsCoprime L A₀ := isCoprime_A0_of_isCoprime_S hSmon hSbad hLcopS
        rw [← genRootMod_eq_classRootMod hLmem.1 hLmem.2.2.1 hLcopA hLcopS] at hcls
        exact ⟨hL1, hLcopS, hcls⟩
    have hcop_eq :
        ((sqfMultiples K U (m + d)).filter (fun L => IsCoprime L S)) =
        sqfMultiplesCoprime K S U (m + d) := rfl
    rw [hfilt_eq, hcop_eq] at h8
    have hq1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := K)
    have hexp : -(U.natDegree : ℝ) + (d : ℝ) - (n : ℝ) / 100 ≤
        -(U.natDegree : ℝ) + (d : ℝ) - (m : ℝ) / 100 := by
      have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      linarith
    exact h8.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp) (le_of_lt hC₈))

/--
**`CP20-Q4 §10` 绝对无条件一般主定理（0 外部假设、仅 Lean 三条标准公理）**：
对任意固定特征二有限域 `K = 𝔽_q`（含 `𝔽_2`）、任意互素不可分二次式 `A₀ F^2 + B₀`
（`A₀ ≠ 0`、`A₀ * B₀` 非多项式平方）及任意非零首项系数 `γ ∈ K×`，存在 `C > 0` 使对一切 `n ≥ 2`：
`#{F ∈ K[T] : deg F = n, lc F = γ, Irreducible (A₀ F^2 + B₀)} = (q^n / (2n + deg A₀)) * ∏_{P ∣ A₀} (1 - |P|^{-1})^{-1} * (1 + O(n^{-1/3} (log n)^3))`。
-/
theorem q4_general_asymptotic_unconditional
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ : K[X]) (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀)
    (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2)
    (γ : K) (hγ : γ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |((countIrredGeneralQuad K A₀ B₀ γ n : ℝ) -
          ((Fintype.card K : ℝ) ^ n / ((2 * n + A₀.natDegree : ℝ))) * bhSingularFactor K A₀)| ≤
        C * (((Fintype.card K : ℝ) ^ n / ((2 * n + A₀.natDegree : ℝ))) * bhSingularFactor K A₀) *
          ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) :=
  q4_general_asymptotic_of_hyps K A₀ B₀ (monicBadMod A₀ B₀) hA₀ hcop
    (monicBadMod_monic A₀ B₀) (monicBadMod_primes_dvd hA₀ hnonsq)
    (generalOuterHyp_holds hA₀ hcop hnonsq)
    (generalCorrelationHyp_holds hA₀ hcop hnonsq) γ hγ

/-- **等价 `RatFunc K` 不可分假设版本**：以 `B₀ / A₀` 在分式域 `RatFunc K` 中非平方陈述。 -/
theorem q4_general_asymptotic_unconditional_ratFunc
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ : K[X]) (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀)
    (hnsq : ¬ ∃ q : RatFunc K,
      algebraMap K[X] (RatFunc K) B₀ / algebraMap K[X] (RatFunc K) A₀ = q ^ 2)
    (γ : K) (hγ : γ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |((countIrredGeneralQuad K A₀ B₀ γ n : ℝ) -
          ((Fintype.card K : ℝ) ^ n / ((2 * n + A₀.natDegree : ℝ))) * bhSingularFactor K A₀)| ≤
        C * (((Fintype.card K : ℝ) ^ n / ((2 * n + A₀.natDegree : ℝ))) * bhSingularFactor K A₀) *
          ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) :=
  q4_general_asymptotic_unconditional K A₀ B₀ hA₀ hcop
    ((nonsq_ratFunc_iff hA₀).mpr hnsq) γ hγ

/-- **绝对无条件无穷多不可约值推论（整族一般不可分二次式 `A₀ F^2 + B₀`）**。 -/
theorem q4_general_exists_irreducible_eventually_unconditional
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (A₀ B₀ : K[X]) (hA₀ : A₀ ≠ 0) (hcop : IsCoprime A₀ B₀)
    (hnonsq : ¬ ∃ R : K[X], A₀ * B₀ = R ^ 2)
    (γ : K) (hγ : γ ≠ 0) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ F : K[X], F.natDegree = n ∧ F.leadingCoeff = γ ∧ Irreducible (A₀ * F ^ 2 + B₀) :=
  q4_general_exists_irreducible_eventually_of_hyps K A₀ B₀ (monicBadMod A₀ B₀) hA₀ hcop
    (monicBadMod_monic A₀ B₀) (monicBadMod_primes_dvd hA₀ hnonsq)
    (generalOuterHyp_holds hA₀ hcop hnonsq)
    (generalCorrelationHyp_holds hA₀ hcop hnonsq) γ hγ

end GeneralUnconditionalAssembly

end BHQ4

#print axioms BHQ4.generalOuterHyp_holds
#print axioms BHQ4.generalCorrelationHyp_holds
#print axioms BHQ4.q4_general_asymptotic_unconditional
#print axioms BHQ4.q4_general_asymptotic_unconditional_ratFunc
#print axioms BHQ4.q4_general_exists_irreducible_eventually_unconditional
