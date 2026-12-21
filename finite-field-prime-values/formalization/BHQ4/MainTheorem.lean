import BHQ4.Correlation
import BHQ4.InnerClosure

/-!
# CP20-Q4 端到端主定理总装（任意固定特征二有限域 `F^2 + T` 不可约值渐近公式）

本模块将已形式化的全部 15 个前置模块无缝总装，给出 **`CP20-Q4` 式 (1)** 的端到端
Lean 4 主定理：

> 对任意固定特征二有限域 `K = 𝔽_q`（包含最小域 `𝔽_2`）与任意固定非零首项系数 `γ ∈ K×`，
> 在唯一的经典有限域输入 `WeilKloostermanAll`（特征二有限域上的经典 Weil / Carlitz–Uchiyama
> Kloosterman 和界 `|Kl_L(u, v)| ≤ 2 √|L|`）下，存在常数 `C > 0` 使对所有整数 `n ≥ 2`：
>
> `| #{F ∈ K[T] : deg F = n, lc F = γ, Irreducible (F^2 + T)} - q^n / (2n) | ≤ C · (q^n / (2n)) · (log n)^3 / n^(1/3)`。

同时导出：
- `BHQ4.correlationHyp_of_weilKloosterman`：由 `WeilKloostermanAll` 推出 `CorrelationHyp K`；
- `BHQ4.q4_main_asymptotic`：一般固定特征二有限域主渐近定理；
- `BHQ4.q4_main_asymptotic_F2`：最小域 `𝔽_2`（`ZMod 2`）上首一多项式 `F^2 + T` 主渐近定理；
- `BHQ4.q4_exists_irreducible_eventually`：对充分大次数 `n` 均存在使 `F^2 + T` 不可约的 `n` 次多项式（无穷多不可约值）。

全链路 **0 自定义 `axiom`**，仅依赖 Lean 三条标准公理 `[propext, Classical.choice, Quot.sound]`。
-/

noncomputable section
open scoped Classical
open Polynomial

namespace BHQ4

section MainAssembly

variable {K : Type} [Field K] [Fintype K] [CharP K 2]

/-- `Correlation.corrFactor` 实数化与 `InnerClosure.fAh` 逐点一致。 -/
lemma corrFactor_cast_eq_fAh (A h B : K[X]) :
    (corrFactor A h B : ℝ) = fAh A h B := by
  unfold corrFactor fAh
  split_ifs <;> simp

/-- 由 `BHQ4.Correlation` 的式 (5) 与式 (8) 直接构造 `BHQ4.CorrelationHyp K`。 -/
theorem correlationHyp_of_weilKloosterman (hWeil : WeilKloostermanAll) :
    CorrelationHyp K where
  corr_eq5 := by
    refine ⟨corrConst K, corrConst_pos K, 1000, ?_⟩
    intro n d r hn _hd1 hd hr A A' hA hA' h h' hh hh' _hh0 _hh'0 hne
    rw [mem_sqfMonics] at hA hA'
    have hne_add : h * A' + h' * A ≠ 0 := by
      intro hzero
      exact hne ((CharTwo.add_eq_zero.mp hzero))
    have hbound := correlation_bound_eq5 (K := K) hWeil hn hd hr
      hA.1 hA'.1 hA.2.2 hA'.2.2 hA.2.1 hA'.2.1 hh hh' hne_add
    simpa only [corrFactor_cast_eq_fAh] using hbound
  unif_eq8 := by
    refine ⟨corrConst K, corrConst_pos K, 1000, ?_⟩
    intro n d hn hd1 hd γ _hγ U hUmon hUsq hUdeg
    have h8 := uniform_root_error_eq8 (K := K) (γ := γ) hWeil hn hd1 hd hUmon hUsq hUdeg
    have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := K)
    have hqne : (Fintype.card K : ℝ) ≠ 0 := ne_of_gt hqpos
    -- 对齐左端求和：将 `if U ∣ L ∧ Squarefree L` 化为 `sqfMultiples K U (n + d)` 上的滤波计数差
    have hlhs :
        (1 / (Fintype.card K : ℝ) ^ (n + d)) *
          ∑ L ∈ CP20.Divisor.monics K (n + d),
            (if U ∣ L ∧ Squarefree L then
              ((Fintype.card K : ℝ) ^ d * (indicatorI K γ n L : ℝ) - 1)
            else 0) =
        (((sqfMultiples K U (n + d)).filter (fun L => sqrtMod L ∈ polyBox K γ n)).card : ℝ) /
            (Fintype.card K : ℝ) ^ n -
          ((sqfMultiples K U (n + d)).card : ℝ) / (Fintype.card K : ℝ) ^ (n + d) := by
      have hfilt :
          (CP20.Divisor.monics K (n + d)).filter (fun L => U ∣ L ∧ Squarefree L) =
            sqfMultiples K U (n + d) := by
        ext L
        simp only [Finset.mem_filter, sqfMultiples, sqfMonics]
        tauto
      rw [← Finset.sum_filter, hfilt, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hind :
          ∑ L ∈ sqfMultiples K U (n + d), (indicatorI K γ n L : ℝ) =
            (((sqfMultiples K U (n + d)).filter (fun L => sqrtMod L ∈ polyBox K γ n)).card : ℝ) := by
        have hpt : ∀ L ∈ sqfMultiples K U (n + d),
            (indicatorI K γ n L : ℝ) =
              if sqrtMod L ∈ polyBox K γ n then (1 : ℝ) else 0 := by
          intro L _
          unfold indicatorI
          split_ifs <;> simp
        rw [Finset.sum_congr rfl hpt, Finset.sum_boole]
      rw [hind, mul_sub, pow_add]
      field_simp [hqne]
    -- 对齐右端幂指数：`q ^ (-(U.natDegree : ℤ)) * q ^ (d - n/100) = q ^ (-U.natDegree + d - n/100)`
    have hrhs :
        corrConst K * (Fintype.card K : ℝ) ^ (-(U.natDegree : ℤ)) *
          (Fintype.card K : ℝ) ^ ((d : ℝ) - (n : ℝ) / 100) =
        corrConst K * (Fintype.card K : ℝ) ^ (-(U.natDegree : ℝ) + (d : ℝ) - (n : ℝ) / 100) := by
      rw [mul_assoc, ← Real.rpow_intCast (Fintype.card K : ℝ) (-(U.natDegree : ℤ)),
          ← Real.rpow_add hqpos]
      congr 2
      push_cast
      ring
    rw [hlhs, hrhs] at h8
    exact h8

/--
**`CP20-Q4` 主定理（式 (1)）**：
对任意固定特征二有限域 `K = 𝔽_q`（包含 `𝔽_2`）与任意固定非零首项系数 `γ ∈ K×`，
在单条显式经典假设 `WeilKloostermanAll` 下，有
`#{F ∈ K[T] : deg F = n, lc F = γ, Irreducible (F^2 + T)} = (q^n / (2n)) * (1 + O_q(n^{-1/3} (log n)^3))`。
-/
theorem q4_main_asymptotic
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (hWeil : WeilKloostermanAll) (γ : K) (hγ : γ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |((countIrredFsqAddX K γ n : ℝ) - (Fintype.card K : ℝ) ^ n / (2 * (n : ℝ)))| ≤
        C * ((Fintype.card K : ℝ) ^ n / (2 * (n : ℝ))) *
          ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) :=
  q4_main_asymptotic_of_correlation K (correlationHyp_of_weilKloosterman (K := K) hWeil) γ hγ

/-- **特例：`𝔽_2[T]`（`ZMod 2`）上首一多项式 `F^2 + T` 的不可约值精确渐近公式**。 -/
theorem q4_main_asymptotic_F2 (hWeil : WeilKloostermanAll) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |((countIrredFsqAddX (ZMod 2) (1 : ZMod 2) n : ℝ) - (2 : ℝ) ^ n / (2 * (n : ℝ)))| ≤
        C * ((2 : ℝ) ^ n / (2 * (n : ℝ))) *
          ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) := by
  have h := q4_main_asymptotic (ZMod 2) hWeil (1 : ZMod 2) one_ne_zero
  simpa [ZMod.card] using h

/-- **推论（定性无穷多不可约值）**：
对任意固定特征二有限域 `K` 与非零首项 `γ`，存在阈值 `N₀` 使所有 `n ≥ N₀` 均有
`countIrredFsqAddX K γ n ≥ 1`（特别地存在无穷多个首一 `F` 使 `F^2 + T` 在 `K[T]` 中不可约）。 -/
theorem q4_exists_irreducible_eventually
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (hWeil : WeilKloostermanAll) (γ : K) (hγ : γ ≠ 0) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ F : K[X], F.natDegree = n ∧ F.leadingCoeff = γ ∧ Irreducible (F ^ 2 + X) := by
  obtain ⟨C, hCpos, hbound⟩ := q4_main_asymptotic K hWeil γ hγ
  -- 对充分大 n，C * (log n)^3 / n^(1/3) ≤ 1/2
  -- 利用初等界：对 x > 0，log x ≤ x^(1/12) / (1/12) = 12 * x^(1/12)
  -- 故 (log n)^3 / n^(1/3) ≤ 1728 * n^(1/4) / n^(1/3) = 1728 / n^(1/12)
  set N₀ : ℕ := max 2 (Nat.ceil ((3456 * C) ^ 12) + 1)
  refine ⟨N₀, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hmain_pos : (0 : ℝ) < (Fintype.card K : ℝ) ^ n / (2 * (n : ℝ)) := by positivity
  have hlog_le : Real.log (n : ℝ) ≤ 12 * (n : ℝ) ^ ((1 : ℝ) / 12) := by
    have h1 : Real.log ((n : ℝ) ^ ((1 : ℝ) / 12)) ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := by
      have := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 12))
      linarith
    rw [Real.log_rpow hn_pos] at h1
    linarith
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hpow12_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 12) := Real.rpow_pos_of_pos hn_pos _
  have hpow3_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have hratio_le : C * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) ≤ 1 / 2 := by
    have hcube : (Real.log (n : ℝ)) ^ 3 ≤ (12 * (n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 :=
      pow_le_pow_left₀ hlog_nn hlog_le 3
    have hrpow_id : ((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3) =
        1 / (n : ℝ) ^ ((1 : ℝ) / 12) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 12)) 3, ← Real.rpow_mul (le_of_lt hn_pos),
          div_eq_div_iff (ne_of_gt hpow3_pos) (ne_of_gt hpow12_pos), one_mul,
          ← Real.rpow_add hn_pos]
      congr 1
      norm_num
    have hfrac : (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3) ≤
        1728 / (n : ℝ) ^ ((1 : ℝ) / 12) := by
      calc (Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)
          ≤ (12 * (n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3) :=
            div_le_div_of_nonneg_right hcube (le_of_lt hpow3_pos)
        _ = 1728 * (((n : ℝ) ^ ((1 : ℝ) / 12)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = 1728 * (1 / (n : ℝ) ^ ((1 : ℝ) / 12)) := by rw [hrpow_id]
        _ = 1728 / (n : ℝ) ^ ((1 : ℝ) / 12) := by ring
    have hn_big : (3456 * C) ^ 12 ≤ (n : ℝ) := by
      have hnat : Nat.ceil ((3456 * C) ^ 12) ≤ n := by
        have := le_trans (le_max_right 2 _) hn
        omega
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast hnat)
    have hn12_big : 3456 * C ≤ (n : ℝ) ^ ((1 : ℝ) / 12) := by
      have hpos3456 : (0 : ℝ) ≤ 3456 * C := by positivity
      have h1 := Real.rpow_le_rpow (pow_nonneg hpos3456 12) hn_big (by norm_num : (0 : ℝ) ≤ 1 / 12)
      rw [← Real.rpow_natCast (3456 * C) 12, ← Real.rpow_mul hpos3456] at h1
      simpa using h1
    have hfinal : C * (1728 / (n : ℝ) ^ ((1 : ℝ) / 12)) ≤ 1 / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hpow12_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hfrac (le_of_lt hCpos)) hfinal
  have herr := hbound n hn2
  have hcount_pos : (0 : ℝ) < (countIrredFsqAddX K γ n : ℝ) := by
    have hlow : (Fintype.card K : ℝ) ^ n / (2 * (n : ℝ)) -
        C * ((Fintype.card K : ℝ) ^ n / (2 * (n : ℝ))) *
          ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) ≤
        (countIrredFsqAddX K γ n : ℝ) := by
      linarith [(abs_le.mp herr).1]
    have hhalf : (1 / 2 : ℝ) * ((Fintype.card K : ℝ) ^ n / (2 * (n : ℝ))) ≤
        (Fintype.card K : ℝ) ^ n / (2 * (n : ℝ)) -
          C * ((Fintype.card K : ℝ) ^ n / (2 * (n : ℝ))) *
            ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) := by
      have hmul : C * ((Fintype.card K : ℝ) ^ n / (2 * (n : ℝ))) *
          ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) =
          ((Fintype.card K : ℝ) ^ n / (2 * (n : ℝ))) *
            (C * ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3))) := by ring
      rw [hmul]
      nlinarith
    linarith
  have hcard_pos : 0 < countIrredFsqAddX K γ n := by
    by_contra h0
    have hzero : countIrredFsqAddX K γ n = 0 := by omega
    rw [hzero] at hcount_pos
    norm_num at hcount_pos
  unfold countIrredFsqAddX at hcard_pos
  obtain ⟨F, hFmem⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter, mem_polyBox hγ] at hFmem
  exact ⟨F, hFmem.1.1, hFmem.1.2, hFmem.2⟩

end MainAssembly

end BHQ4

#print axioms BHQ4.correlationHyp_of_weilKloosterman
#print axioms BHQ4.q4_main_asymptotic
#print axioms BHQ4.q4_main_asymptotic_F2
#print axioms BHQ4.q4_exists_irreducible_eventually
