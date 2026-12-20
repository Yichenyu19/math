import CohnModel
import CohnJacobson

/-! 在四坐标模型中，p−1 次迭代只剩下一个非零候选系数，包括 p = 2。 -/
noncomputable section
namespace Cohn.W

variable {K : Type*} [CommRing K] (α β γ : K)

lemma model_word (n i : ℕ) :
    word (A α β γ) (B α β γ) (n + 1) i =
      if i = n then E α β γ ((-(α * γ)) ^ n * (-(α * β * γ))) else 0 := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => simp [word, BA]
    | succ i => cases i <;> simp [word]
  | succ n ih =>
    cases i with
    | zero => rw [word, ih]; split <;> simp [BE]
    | succ i =>
      rw [word, ih, ih]
      have hx (z : K) : ⁅B α β γ,
          if i + 1 = n then E α β γ z else 0⁆ = 0 := by
        split <;> simp [BE]
      simp only [hx, add_zero, Nat.succ.injEq]
      split
      · rw [AE, pow_succ']
        simp only [mul_assoc]
      · rw [lie_zero]

lemma model_jac (w : ℕ → K) (p : ℕ) (hp : 2 ≤ p) (hc : (p : K) = 0)
    (hw : ∀ i, i + 1 < p → w i * ((i + 1 : ℕ) : K) = 1) :
    jac w p (A α β γ) (B α β γ) =
      E α β γ ((-1 : K) ^ (p - 2) * (α ^ (p - 1) * β * γ ^ (p - 1))) := by
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
  have he : ((n + 1 : ℕ) : K) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_succ]
    exact hc
  have hw' := hw n (Nat.lt_succ_self _)
  rw [he, mul_neg, mul_one] at hw'
  have hneg : w n = -1 := by simpa only [neg_neg] using congrArg Neg.neg hw'
  unfold jac
  change (∑ i ∈ Finset.range (n + 1), w i • word (A α β γ) (B α β γ) (n + 1) i)
      = E α β γ ((-1 : K) ^ n * (α ^ (n + 1) * β * γ ^ (n + 1)))
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
  · rw [model_word, if_pos rfl, hneg, smul_E]
    congr 1
    rw [neg_eq_neg_one_mul (α * γ), mul_pow, mul_pow, pow_succ α, pow_succ γ]
    ring
  · intro i _ hi
    rw [model_word, if_neg hi, smul_zero]

end Cohn.W

