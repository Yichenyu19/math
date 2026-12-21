import BHQ4.MainTheorem
import BHQ4.WeilKloosterman

/-!
# 特征二有限域上的单式不可约值计数

将已证明的特征和界代入计数定理。
-/

noncomputable section
open Polynomial

namespace BHQ4

/-- **绝对无条件主定理（`CP20-Q4` 式 (1)，零外部假设）**：
任意固定特征二有限域 `K = 𝔽_q`（含 `𝔽_2`）与任意非零首项 `γ` 上，`F^2 + T` 不可约值计数的精确渐近公式。 -/
theorem q4_main_asymptotic_unconditional
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (γ : K) (hγ : γ ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |((countIrredFsqAddX K γ n : ℝ) - (Fintype.card K : ℝ) ^ n / (2 * (n : ℝ)))| ≤
        C * ((Fintype.card K : ℝ) ^ n / (2 * (n : ℝ))) *
          ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) :=
  q4_main_asymptotic K weilKloostermanAll_holds γ hγ

/-- **绝对无条件特例：`𝔽_2[T]` 上首一 `F^2 + T` 不可约值精确渐近公式（零外部假设）**。 -/
theorem q4_main_asymptotic_F2_unconditional :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      |((countIrredFsqAddX (ZMod 2) (1 : ZMod 2) n : ℝ) - (2 : ℝ) ^ n / (2 * (n : ℝ)))| ≤
        C * ((2 : ℝ) ^ n / (2 * (n : ℝ))) *
          ((Real.log (n : ℝ)) ^ 3 / (n : ℝ) ^ ((1 : ℝ) / 3)) :=
  q4_main_asymptotic_F2 weilKloostermanAll_holds

/-- **绝对无条件推论（无穷多不可约值，零外部假设）**：
对任意固定特征二有限域 `K` 与非零首项 `γ`，所有充分大次数 `n` 均存在使 `F^2 + T` 不可约的 `n` 次多项式。 -/
theorem q4_exists_irreducible_eventually_unconditional
    (K : Type) [Field K] [Fintype K] [CharP K 2]
    (γ : K) (hγ : γ ≠ 0) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ F : K[X], F.natDegree = n ∧ F.leadingCoeff = γ ∧ Irreducible (F ^ 2 + X) :=
  q4_exists_irreducible_eventually K weilKloostermanAll_holds γ hγ

end BHQ4

#print axioms BHQ4.q4_main_asymptotic_unconditional
#print axioms BHQ4.q4_main_asymptotic_F2_unconditional
#print axioms BHQ4.q4_exists_irreducible_eventually_unconditional
