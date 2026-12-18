import Std

/-!
CP20 的两个有限步骤。符号来自何种多项式、如何计算判别式，以及渐近估计均不在本文件中。
-/
namespace CP20

variable {α : Type}

private theorem permSum {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- 平移置换列表且翻转各项符号时，总和为零。 -/
theorem cancel (xs : List α) (w : α → Int) (τ : α → α)
    (hp : (xs.map τ).Perm xs) (hf : ∀ x, w (τ x) = -w x) :
    (xs.map w).sum = 0 := by
  have h : ((xs.map τ).map w).sum = (xs.map w).sum := permSum (hp.map w)
  have hneg : ((xs.map τ).map w).sum = -(xs.map w).sum := by
    clear h hp
    induction xs with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, hf]; omega
  omega

/-- 第 1 节中单个合格类的二分。列表枚举关系，w 是乘上目标符号后的权。 -/
theorem classSum (xs : List α) (w : α → Int) (add : α → α → α)
    (hp : ∀ a ∈ xs, (xs.map (add a)).Perm xs)
    (hs : ∀ a ∈ xs, w a = 1 ∨ w a = -1)
    (hm : ∀ a ∈ xs, ∀ x, w (add a x) = w a * w x) :
    ((∀ a ∈ xs, w a = 1) ∧ (xs.map w).sum = (xs.length : Int)) ∨
    ((∃ a ∈ xs, w a = -1) ∧ (xs.map w).sum = 0) := by
  classical
  by_cases h : ∃ a ∈ xs, w a = -1
  · refine Or.inr ⟨h, ?_⟩
    obtain ⟨a, ha, hn⟩ := h
    exact cancel xs w (add a) (hp a ha) (fun x ↦ by rw [hm a ha x, hn]; simp)
  · have hall : ∀ a ∈ xs, w a = 1 :=
      fun a ha ↦ (hs a ha).resolve_right (fun hn ↦ h ⟨a, ha, hn⟩)
    refine Or.inl ⟨hall, ?_⟩
    clear h hp hs hm
    induction xs with
    | nil => simp
    | cons a l ih =>
      simp only [List.mem_cons, forall_eq_or_imp] at hall
      simp only [List.map_cons, List.sum_cons, hall.1, ih hall.2, List.length_cons]
      omega

/-- 第 2 节中的预测符号。尚未把它与真实多项式的 Möbius 函数联系起来。 -/
def predicted (f n : Nat) : Int := if f * (n / 2) % 2 = 0 then 1 else -1

theorem predictedPos {f n : Nat} (caseOK : f % 2 = 0 ∨ n % 4 = 0 ∨ n % 4 = 1) :
    predicted f n = 1 := by
  unfold predicted
  rw [Nat.mul_mod]
  rcases caseOK with he | hn
  · simp [he]
  · have hz : n / 2 % 2 = 0 := by omega
    simp [hz]

/-- 以三式恒等式和不可约时各符号为负一为前提，推出指定次数不可能同时不可约。 -/
theorem tripleExcluded {f n : Nat} {a b c : Int} (identity : a * b * c = predicted f n)
    (caseOK : f % 2 = 0 ∨ n % 4 = 0 ∨ n % 4 = 1) :
    ¬ (a = -1 ∧ b = -1 ∧ c = -1) := by
  rintro ⟨rfl, rfl, rfl⟩
  rw [predictedPos caseOK] at identity
  contradiction

end CP20

#print axioms CP20.cancel
#print axioms CP20.classSum
#print axioms CP20.predictedPos
#print axioms CP20.tripleExcluded
