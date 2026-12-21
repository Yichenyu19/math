import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# CP20-Q4 §6：最小过线前缀拆分、循环群秩分离与对角线有理分数计数

本文件形式化论文第 6 节的三个定理。

1. **最小过线前缀唯一性双射（`unique_crossing_prefix`、`crossingPrefixEquiv`）**：
   对任意严格全序集 `(α, <)` 上的带权有限集 `S`（权函数 `w : α → ℕ`）和正阈值 `T > 0`，
   只要总权 `∑ x ∈ S, w x ≥ T`，就存在且唯一存在不交拆分 `S = A ∪ B`，满足：
   - `T ≤ ∑ x ∈ A, w x`；
   - `A` 非空且去掉最大元后权和 `< T`（若 `∀ x ∈ S, w x ≤ Z`，则自动落在窗口 `[T, T + Z)`）；
   - `∀ a ∈ A, ∀ b ∈ B, a < b`（若 `B` 非空，等价于 `max' A < min' B`）。
   进而建立过线子集族与合法前缀拆分族之间的精确双射 `Equiv`。

2. **循环群 `ZMod (2 * J0 + 1)` 排序比较等价、精确有限傅里叶展开与几何和界
   （`cyclic_order_iff`、`cyclic_order_zmod_iff`、`indicator_cyclic_fourier_expansion`、
   `geom_sum_zeta_norm_le`、`norm_fourierCoeff_le_inv_min`）**：
   - 对 `1 ≤ x, y ≤ J0`，证明 `x < y ↔ (y - x : ZMod (2 * J0 + 1)).val ∈ Finset.Icc 1 J0`；
   - 给出指示函数 `1_{1 ≤ u.val ≤ J0}` 与比较指示函数 `1_{x < y}` 的精确有限傅里叶展开与秩分离；
   - 证明离散几何和的精确等式与模长上界：对 `j ≠ 0`，
     `‖∑_{t=1}^{J0} ζ^{j t}‖ ≤ 2 / ‖1 - ζ^j‖ = 1 / |sin (π j / (2 J0 + 1))|`
     （注：当 `J0 = 1, M = 3, j = 1` 时 `‖∑‖ = 1 > 1 / √3 = 1 / ‖1 - ζ‖`，
     故 `2 / ‖1 - ζ^j‖` 与 `1 / |sin (π j / M)|` 为精确常数），
     进而导出傅里叶系数界 `‖c_j‖ ≤ 1 / (2 * min(j, 2 J0 + 1 - j))`
     以及 `L¹` 范数界 `∑_j ‖c_j‖ ≤ 1 / 2 + ∑_{k=1}^{J0} 1 / k`。

3. **对角线相同有理分数 `h / A = h' / A'` 精确计数上界（`diagonal_fraction_count_eq17`）**：
   在有限域 `K`（`q = Fintype.card K`）上，给定 `1 ≤ d ≤ r`，对所有满足
   `A, A'` 首一且次数为 `r`、`h, h'` 非零且次数 `< d`、且 `h * A' = h' * A` 的四元组 `(A, h, A', h')`，
   按 `j = deg (gcd h A) ∈ [0, d - 1]` 纤维分解，证明每个纤维计数 `≤ q ^ (r + d)`，
   从而总四元组数 `≤ d * q ^ (r + d)`（对应 `CP20-Q4.tex` 式 (17)）。
-/

noncomputable section

open scoped Classical
open Polynomial

namespace BHQ4

/-! ### 1. 最小过线前缀唯一性双射（`CP20-Q4 §6`） -/

section MinimalCrossingPrefix

variable {α : Type*} [LinearOrder α]

/-- 合法过线前缀拆分 `(A, B)` 的结构性刻画：
1. `A` 与 `B` 不交；
2. `A` 的总权不小于阈值 `T`；
3. `A` 非空，且删去最大元后总权严格小于 `T`；
4. `A` 中每个元素严格小于 `B` 中每个元素。 -/
structure IsCrossingSplit (w : α → ℕ) (T : ℕ) (A B : Finset α) : Prop where
  disjoint : Disjoint A B
  sum_ge : T ≤ ∑ x ∈ A, w x
  nonempty : A.Nonempty
  erase_max_lt : ∑ x ∈ A.erase (A.max' nonempty), w x < T
  lt_right : ∀ a ∈ A, ∀ b ∈ B, a < b

/-- 若 `B` 非空，则 `IsCrossingSplit` 等价地蕴含 `max' A < min' B`。 -/
theorem IsCrossingSplit.max_lt_min {w : α → ℕ} {T : ℕ} {A B : Finset α}
    (h : IsCrossingSplit w T A B) (hB : B.Nonempty) :
    A.max' h.nonempty < B.min' hB :=
  h.lt_right _ (Finset.max'_mem A h.nonempty) _ (Finset.min'_mem B hB)

/-- 由 `max' A < min' B`（当 `B` 非空时）可反推不交性与全序分离，从而构成 `IsCrossingSplit`。 -/
theorem IsCrossingSplit.of_max_lt_min {w : α → ℕ} {T : ℕ} {A B : Finset α}
    (hge : T ≤ ∑ x ∈ A, w x) (hA : A.Nonempty)
    (herase : ∑ x ∈ A.erase (A.max' hA), w x < T)
    (hsep : ∀ hB : B.Nonempty, A.max' hA < B.min' hB) :
    IsCrossingSplit w T A B := by
  have hlt : ∀ a ∈ A, ∀ b ∈ B, a < b := by
    intro a ha b hb
    have hB : B.Nonempty := ⟨b, hb⟩
    calc
      a ≤ A.max' hA := Finset.le_max' A a ha
      _ < B.min' hB := hsep hB
      _ ≤ b := Finset.min'_le B b hb
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    exact lt_irrefl x (hlt x hxA x hxB)
  exact ⟨hdisj, hge, hA, herase, hlt⟩

/-- 过线前缀的权和窗口界：若所有权 `≤ Z`，则 `T ≤ ∑_{x ∈ A} w x < T + Z`。 -/
theorem IsCrossingSplit.sum_bounds {w : α → ℕ} {T Z : ℕ} {A B : Finset α}
    (h : IsCrossingSplit w T A B) (hw : ∀ x ∈ A, w x ≤ Z) :
    T ≤ ∑ x ∈ A, w x ∧ ∑ x ∈ A, w x < T + Z := by
  refine ⟨h.sum_ge, ?_⟩
  have hmem : A.max' h.nonempty ∈ A := Finset.max'_mem A h.nonempty
  have hsplit : ∑ x ∈ A.erase (A.max' h.nonempty), w x + w (A.max' h.nonempty) =
      ∑ x ∈ A, w x :=
    Finset.sum_erase_add A w hmem
  have hmax_le : w (A.max' h.nonempty) ≤ Z := hw _ hmem
  have hlt := h.erase_max_lt
  omega

/-- 合法过线前缀拆分的逆向唯一性：若两个合法拆分具有相同并集，则它们必完全一致。 -/
theorem crossing_split_unique {w : α → ℕ} {T : ℕ} {A₁ B₁ A₂ B₂ : Finset α}
    (h₁ : IsCrossingSplit w T A₁ B₁) (h₂ : IsCrossingSplit w T A₂ B₂)
    (hU : A₁ ∪ B₁ = A₂ ∪ B₂) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  -- 辅助引理：两个合法前缀之一必包含于另一个
  have hsub_or : A₁ ⊆ A₂ ∨ A₂ ⊆ A₁ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨h12, h21⟩ := hnot
    rw [Finset.not_subset] at h12 h21
    obtain ⟨a₁, ha₁A, ha₁n⟩ := h12
    obtain ⟨a₂, ha₂A, ha₂n⟩ := h21
    have ha₁U : a₁ ∈ A₂ ∪ B₂ := hU ▸ Finset.mem_union_left B₁ ha₁A
    have ha₁B₂ : a₁ ∈ B₂ := (Finset.mem_union.mp ha₁U).resolve_left ha₁n
    have ha₂U : a₂ ∈ A₁ ∪ B₁ := hU.symm ▸ Finset.mem_union_left B₂ ha₂A
    have ha₂B₁ : a₂ ∈ B₁ := (Finset.mem_union.mp ha₂U).resolve_left ha₂n
    have hlt₁ : a₁ < a₂ := h₁.lt_right a₁ ha₁A a₂ ha₂B₁
    have hlt₂ : a₂ < a₁ := h₂.lt_right a₂ ha₂A a₁ ha₁B₂
    exact lt_asymm hlt₁ hlt₂
  -- 辅助引理：若一合法前缀包含于另一合法前缀，则两者必相等
  have eq_of_subset : ∀ {X Y X' Y' : Finset α},
      IsCrossingSplit w T X Y → IsCrossingSplit w T X' Y' →
      X ∪ Y = X' ∪ Y' → X ⊆ X' → X = X' := by
    intro X Y X' Y' hX hX' hXY hsub
    by_contra hne
    have hssub : X ⊂ X' := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩
    set m := X'.max' hX'.nonempty
    have hm_not : m ∉ X := by
      intro hmX
      obtain ⟨z, hzX', hznX⟩ := Finset.exists_of_ssubset hssub
      have hzU : z ∈ X ∪ Y := hXY.symm ▸ Finset.mem_union_left Y' hzX'
      have hzY : z ∈ Y := (Finset.mem_union.mp hzU).resolve_left hznX
      have hmz : m < z := hX.lt_right m hmX z hzY
      have hzm : z ≤ m := Finset.le_max' X' z hzX'
      exact not_lt_of_ge hzm hmz
    have hsub_erase : X ⊆ X'.erase m := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun hxm => hm_not (hxm ▸ hx), hsub hx⟩
    have hsum_le : ∑ x ∈ X, w x ≤ ∑ x ∈ X'.erase m, w x :=
      Finset.sum_le_sum_of_subset hsub_erase
    have hcontra : T < T := lt_of_le_of_lt (le_trans hX.sum_ge hsum_le) hX'.erase_max_lt
    exact lt_irrefl T hcontra
  have hA : A₁ = A₂ := by
    rcases hsub_or with h12 | h21
    · exact eq_of_subset h₁ h₂ hU h12
    · exact (eq_of_subset h₂ h₁ hU.symm h21).symm
  subst hA
  have hB : B₁ = B₂ := by
    have h1 : (A₁ ∪ B₁) \ A₁ = B₁ := Finset.union_sdiff_cancel_left h₁.disjoint
    have h2 : (A₁ ∪ B₂) \ A₁ = B₂ := Finset.union_sdiff_cancel_left h₂.disjoint
    rw [← h1, ← h2, hU]
  exact ⟨rfl, hB⟩

/-- 候选过线终点集合：`c ∈ S` 使得截断前缀 `{x ∈ S | x ≤ c}` 的权和 `≥ T`。 -/
def crossingCandidates (w : α → ℕ) (T : ℕ) (S : Finset α) : Finset α :=
  S.filter (fun c => T ≤ ∑ x ∈ S.filter (· ≤ c), w x)

/-- 当 `0 < T ≤ ∑_{x ∈ S} w x` 时，候选过线终点集合非空。 -/
lemma crossingCandidates_nonempty {w : α → ℕ} {T : ℕ} (hT : 0 < T)
    {S : Finset α} (hS : T ≤ ∑ x ∈ S, w x) :
    (crossingCandidates w T S).Nonempty := by
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hS
    omega
  refine ⟨S.max' hSne, Finset.mem_filter.mpr ⟨Finset.max'_mem S hSne, ?_⟩⟩
  have hfilt : S.filter (· ≤ S.max' hSne) = S := by
    ext x
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact fun hx => Finset.le_max' S x hx
  rwa [hfilt]

/-- 显式构造最小过线前缀：取最小过线终点 `c₀` 截断出的 `{x ∈ S | x ≤ c₀}`。 -/
def crossingPrefix (w : α → ℕ) (T : ℕ) (S : Finset α) : Finset α :=
  if h : (crossingCandidates w T S).Nonempty then
    S.filter (· ≤ (crossingCandidates w T S).min' h)
  else
    ∅

/-- 显式构造互补后缀 `S \ crossingPrefix w T S`。 -/
def crossingSuffix (w : α → ℕ) (T : ℕ) (S : Finset α) : Finset α :=
  S \ crossingPrefix w T S

/-- 显式构造的 `(crossingPrefix w T S, crossingSuffix w T S)` 满足 `IsCrossingSplit` 且并集为 `S`。 -/
theorem crossingPrefix_spec {w : α → ℕ} {T : ℕ} (hT : 0 < T)
    {S : Finset α} (hS : T ≤ ∑ x ∈ S, w x) :
    crossingPrefix w T S ∪ crossingSuffix w T S = S ∧
      IsCrossingSplit w T (crossingPrefix w T S) (crossingSuffix w T S) := by
  have hcand : (crossingCandidates w T S).Nonempty := crossingCandidates_nonempty hT hS
  set c₀ := (crossingCandidates w T S).min' hcand
  have hc₀_mem : c₀ ∈ crossingCandidates w T S := Finset.min'_mem _ hcand
  have hc₀_S : c₀ ∈ S := (Finset.mem_filter.mp hc₀_mem).1
  have hc₀_ge : T ≤ ∑ x ∈ S.filter (· ≤ c₀), w x := (Finset.mem_filter.mp hc₀_mem).2
  have hA_eq : crossingPrefix w T S = S.filter (· ≤ c₀) := by
    simp [crossingPrefix, hcand, c₀]
  have hB_eq : crossingSuffix w T S = S \ S.filter (· ≤ c₀) := by
    simp [crossingSuffix, hA_eq]
  rw [hA_eq, hB_eq]
  have hsubA : S.filter (· ≤ c₀) ⊆ S := Finset.filter_subset _ _
  refine ⟨Finset.union_sdiff_of_subset hsubA, ?_⟩
  have hdisj : Disjoint (S.filter (· ≤ c₀)) (S \ S.filter (· ≤ c₀)) :=
    Finset.disjoint_sdiff
  have hc₀_in_A : c₀ ∈ S.filter (· ≤ c₀) := Finset.mem_filter.mpr ⟨hc₀_S, le_rfl⟩
  have hAne : (S.filter (· ≤ c₀)).Nonempty := ⟨c₀, hc₀_in_A⟩
  have hmax : (S.filter (· ≤ c₀)).max' hAne = c₀ := by
    apply le_antisymm
    · exact Finset.max'_le _ _ _ (fun x hx => (Finset.mem_filter.mp hx).2)
    · exact Finset.le_max' _ _ hc₀_in_A
  have herase_eq : (S.filter (· ≤ c₀)).erase ((S.filter (· ≤ c₀)).max' hAne) =
      S.filter (· < c₀) := by
    rw [hmax]
    ext x
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hne, hxS, hle⟩
      exact ⟨hxS, lt_of_le_of_ne hle hne⟩
    · rintro ⟨hxS, hlt⟩
      exact ⟨ne_of_lt hlt, hxS, le_of_lt hlt⟩
  have herase_lt : ∑ x ∈ (S.filter (· ≤ c₀)).erase ((S.filter (· ≤ c₀)).max' hAne), w x < T := by
    rw [herase_eq]
    by_cases hlt_ne : (S.filter (· < c₀)).Nonempty
    · set c₁ := (S.filter (· < c₀)).max' hlt_ne
      have hc₁_mem : c₁ ∈ S.filter (· < c₀) := Finset.max'_mem _ hlt_ne
      have hc₁_S : c₁ ∈ S := (Finset.mem_filter.mp hc₁_mem).1
      have hc₁_lt : c₁ < c₀ := (Finset.mem_filter.mp hc₁_mem).2
      have hfilt_eq : S.filter (· < c₀) = S.filter (· ≤ c₁) := by
        ext x
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hxS, hxlt⟩
          exact ⟨hxS, Finset.le_max' _ x (Finset.mem_filter.mpr ⟨hxS, hxlt⟩)⟩
        · rintro ⟨hxS, hxle⟩
          exact ⟨hxS, lt_of_le_of_lt hxle hc₁_lt⟩
      rw [hfilt_eq]
      by_contra hnot
      push Not at hnot
      have hc₁_cand : c₁ ∈ crossingCandidates w T S :=
        Finset.mem_filter.mpr ⟨hc₁_S, hnot⟩
      have hc₀_le_c₁ : c₀ ≤ c₁ := Finset.min'_le _ c₁ hc₁_cand
      exact not_lt_of_ge hc₀_le_c₁ hc₁_lt
    · rw [Finset.not_nonempty_iff_eq_empty] at hlt_ne
      rw [hlt_ne, Finset.sum_empty]
      exact hT
  have hlt_right : ∀ a ∈ S.filter (· ≤ c₀), ∀ b ∈ S \ S.filter (· ≤ c₀), a < b := by
    intro a ha b hb
    have ha_le : a ≤ c₀ := (Finset.mem_filter.mp ha).2
    have hb_S : b ∈ S := (Finset.mem_sdiff.mp hb).1
    have hb_not : b ∉ S.filter (· ≤ c₀) := (Finset.mem_sdiff.mp hb).2
    have hb_gt : c₀ < b := by
      by_contra hle
      push Not at hle
      exact hb_not (Finset.mem_filter.mpr ⟨hb_S, hle⟩)
    exact lt_of_le_of_lt ha_le hb_gt
  exact ⟨hdisj, hc₀_ge, hAne, herase_lt, hlt_right⟩

/-- **定理 1（最小过线前缀唯一性，`CP20-Q4 §6`）**：
对任意正阈值 `T > 0` 与总权 `≥ T` 的有限集 `S`，存在且唯一存在不交拆分 `S = A ∪ B`
满足 `IsCrossingSplit w T A B`。 -/
theorem unique_crossing_prefix {w : α → ℕ} {T : ℕ} (hT : 0 < T)
    {S : Finset α} (hS : T ≤ ∑ x ∈ S, w x) :
    ∃! p : Finset α × Finset α, p.1 ∪ p.2 = S ∧ IsCrossingSplit w T p.1 p.2 := by
  refine ⟨(crossingPrefix w T S, crossingSuffix w T S), crossingPrefix_spec hT hS, ?_⟩
  rintro ⟨A, B⟩ ⟨hU, hsplit⟩
  have hspec := crossingPrefix_spec hT hS
  have heq := crossing_split_unique hsplit hspec.2 (hU.trans hspec.1.symm)
  exact Prod.ext heq.1 heq.2

/-- 带有权上界 `≤ Z` 与 `max' A < min' B` 推论的完整版本。 -/
theorem unique_crossing_prefix_window {w : α → ℕ} {T Z : ℕ} (hT : 0 < T)
    {S : Finset α} (hS : T ≤ ∑ x ∈ S, w x) (hw : ∀ x ∈ S, w x ≤ Z) :
    ∃! p : Finset α × Finset α,
      p.1 ∪ p.2 = S ∧ IsCrossingSplit w T p.1 p.2 ∧
        (T ≤ ∑ x ∈ p.1, w x ∧ ∑ x ∈ p.1, w x < T + Z) ∧
        (∀ hA : p.1.Nonempty, ∀ hB : p.2.Nonempty, p.1.max' hA < p.2.min' hB) := by
  obtain ⟨p, ⟨hU, hsp⟩, huniq⟩ := unique_crossing_prefix hT hS
  refine ⟨p, ⟨hU, hsp, hsp.sum_bounds (fun x hx => hw x (hU ▸ Finset.mem_union_left _ hx)),
    fun _ hB => hsp.max_lt_min hB⟩, ?_⟩
  rintro q ⟨hUq, hspq, _, _⟩
  exact huniq q ⟨hUq, hspq⟩

/-- **精确双射（全空间版本）**：
所有总权 `≥ T` 的有限集 `S` 与所有合法过线拆分 `(A, B)` 之间存在自然双射，
逆映射即为不交并 `(A, B) ↦ A ∪ B`。 -/
def crossingPrefixEquiv (w : α → ℕ) {T : ℕ} (hT : 0 < T) :
    { S : Finset α // T ≤ ∑ x ∈ S, w x } ≃
      { p : Finset α × Finset α // IsCrossingSplit w T p.1 p.2 } where
  toFun S := ⟨(crossingPrefix w T S.1, crossingSuffix w T S.1), (crossingPrefix_spec hT S.2).2⟩
  invFun p := ⟨p.1.1 ∪ p.1.2, by
    rw [Finset.sum_union p.2.disjoint]
    exact le_trans p.2.sum_ge (Nat.le_add_right _ _)⟩
  left_inv S := Subtype.ext (crossingPrefix_spec hT S.2).1
  right_inv p := by
    apply Subtype.ext
    have hS : T ≤ ∑ x ∈ p.1.1 ∪ p.1.2, w x := by
      rw [Finset.sum_union p.2.disjoint]
      exact le_trans p.2.sum_ge (Nat.le_add_right _ _)
    have hspec := crossingPrefix_spec hT hS
    have heq := crossing_split_unique hspec.2 p.2 hspec.1
    exact Prod.ext heq.1 heq.2

/-- **精确双射（限定在给定素因子全集 `U` 内）**：
`U` 的所有总权 `≥ T` 的子集 `S ⊆ U` 与所有满足 `A ⊆ U, B ⊆ U` 的合法过线拆分 `(A, B)` 双射。 -/
def crossingPrefixEquivSubset (U : Finset α) (w : α → ℕ) {T : ℕ} (hT : 0 < T) :
    { S : Finset α // S ⊆ U ∧ T ≤ ∑ x ∈ S, w x } ≃
      { p : Finset α × Finset α // p.1 ⊆ U ∧ p.2 ⊆ U ∧ IsCrossingSplit w T p.1 p.2 } where
  toFun S := ⟨(crossingPrefix w T S.1, crossingSuffix w T S.1), by
    have hspec := crossingPrefix_spec hT S.2.2
    have hAsubS : crossingPrefix w T S.1 ⊆ S.1 := by
      unfold crossingPrefix
      split_ifs
      · exact Finset.filter_subset _ _
      · exact Finset.empty_subset _
    have hBsubS : crossingSuffix w T S.1 ⊆ S.1 := Finset.sdiff_subset
    exact ⟨Finset.Subset.trans hAsubS S.2.1, Finset.Subset.trans hBsubS S.2.1, hspec.2⟩⟩
  invFun p := ⟨p.1.1 ∪ p.1.2, ⟨Finset.union_subset p.2.1 p.2.2.1, by
    rw [Finset.sum_union p.2.2.2.disjoint]
    exact le_trans p.2.2.2.sum_ge (Nat.le_add_right _ _)⟩⟩
  left_inv S := Subtype.ext (crossingPrefix_spec hT S.2.2).1
  right_inv p := by
    apply Subtype.ext
    have hS : T ≤ ∑ x ∈ p.1.1 ∪ p.1.2, w x := by
      rw [Finset.sum_union p.2.2.2.disjoint]
      exact le_trans p.2.2.2.sum_ge (Nat.le_add_right _ _)
    have hspec := crossingPrefix_spec hT hS
    have heq := crossing_split_unique hspec.2 p.2.2.2 hspec.1
    exact Prod.ext heq.1 heq.2

end MinimalCrossingPrefix

/-! ### 2. 循环群 `ZMod (2 * J0 + 1)` 排序等价、有限傅里叶展开与离散几何和界 -/

section CyclicOrderSeparation

/-- **定理 2a（循环群排序比较精确等价，自然数取模形式，`CP20-Q4 §6`）**：
设 `J0 ≥ 1`，对 `1 ≤ x, y ≤ J0`，有
`x < y ↔ ∃ k, 1 ≤ k ∧ k ≤ J0 ∧ (y + (2 * J0 + 1) - x) % (2 * J0 + 1) = k`。 -/
theorem cyclic_order_iff {J0 x y : ℕ} (hJ0 : 1 ≤ J0)
    (hx1 : 1 ≤ x) (hx2 : x ≤ J0) (hy1 : 1 ≤ y) (hy2 : y ≤ J0) :
    x < y ↔ ∃ k : ℕ, 1 ≤ k ∧ k ≤ J0 ∧ (y + (2 * J0 + 1) - x) % (2 * J0 + 1) = k := by
  constructor
  · intro hxy
    refine ⟨y - x, by omega, by omega, ?_⟩
    have hrew : y + (2 * J0 + 1) - x = (y - x) + (2 * J0 + 1) := by omega
    rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rintro ⟨k, hk1, hk2, hmod⟩
    by_contra hnot
    have hle : y ≤ x := Nat.le_of_not_lt hnot
    by_cases heq : x = y
    · subst heq
      have hrew : x + (2 * J0 + 1) - x = 2 * J0 + 1 := by omega
      rw [hrew, Nat.mod_self] at hmod
      omega
    · have hlt : y < x := lt_of_le_of_ne hle (Ne.symm heq)
      have hsmall : y + (2 * J0 + 1) - x < 2 * J0 + 1 := by omega
      rw [Nat.mod_eq_of_lt hsmall] at hmod
      omega

/-- 辅助：`((y : ZMod M) - (x : ZMod M)).val` 在 `x < M` 时等于 `(y + M - x) % M`。 -/
lemma zmod_sub_natCast_val {M x y : ℕ} [NeZero M] (hx : x ≤ M) :
    ((y : ZMod M) - (x : ZMod M)).val = (y + M - x) % M := by
  have hcast : ((y : ZMod M) - (x : ZMod M)) = ((y + M - x : ℕ) : ZMod M) := by
    apply eq_of_sub_eq_zero
    have hadd : (y + M - x : ℕ) + x = y + M := by omega
    have h1 : (((y + M - x : ℕ) : ZMod M) + (x : ZMod M)) = (y : ZMod M) := by
      rw [← Nat.cast_add, hadd, Nat.cast_add, ZMod.natCast_self, add_zero]
    linear_combination h1.symm
  rw [hcast, ZMod.val_natCast]

/-- **定理 2b（循环群排序比较精确等价，`ZMod (2 * J0 + 1)` 形式）**：
对 `1 ≤ x, y ≤ J0`，有 `((y : ZMod (2 * J0 + 1)) - (x : ZMod (2 * J0 + 1))).val ∈ Finset.Icc 1 J0 ↔ x < y`。 -/
theorem cyclic_order_zmod_iff {J0 x y : ℕ} (hJ0 : 1 ≤ J0)
    (hx1 : 1 ≤ x) (hx2 : x ≤ J0) (hy1 : 1 ≤ y) (hy2 : y ≤ J0) :
    ((y : ZMod (2 * J0 + 1)) - (x : ZMod (2 * J0 + 1))).val ∈ Finset.Icc 1 J0 ↔ x < y := by
  have : NeZero (2 * J0 + 1) := ⟨by omega⟩
  rw [zmod_sub_natCast_val (by omega), Finset.mem_Icc, cyclic_order_iff hJ0 hx1 hx2 hy1 hy2]
  constructor
  · intro h
    exact ⟨_, h.1, h.2, rfl⟩
  · rintro ⟨k, hk1, hk2, hmod⟩
    rw [hmod]
    exact ⟨hk1, hk2⟩

/-- 模 `M` 的本原单位根 `ζ_M = exp(2πi / M)`。 -/
def zeta (M : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi / (M : ℝ) : ℝ) * Complex.I)

/-- 循环群 `ZMod M` 上的标准加性特征 `e_M(a) = exp(2πi · a.val / M)`。 -/
def cyclicChar (M : ℕ) (a : ZMod M) : ℂ :=
  Complex.exp ((2 * Real.pi * (a.val : ℝ) / (M : ℝ) : ℝ) * Complex.I)

lemma norm_exp_real_mul_I (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

/-- 精确弦长公式：`‖1 - exp(i θ)‖ = 2 * |sin (θ / 2)|`。 -/
theorem norm_one_sub_exp_I (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ = 2 * |Real.sin (θ / 2)| := by
  have h1 : 0 ≤ ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  have hsq : ‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have h2t : 2 * (θ / 2) = θ := by ring
      rw [h2t] at h
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hscθ := Real.sin_sq_add_cos_sq θ
    have hsq_abs : |Real.sin (θ / 2)| ^ 2 = Real.sin (θ / 2) ^ 2 := sq_abs _
    calc
      (1 - Real.cos θ) * (1 - Real.cos θ) + -Real.sin θ * -Real.sin θ
          = 1 - 2 * Real.cos θ + (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = 2 - 2 * Real.cos θ := by rw [hscθ]; ring
      _ = 4 * Real.sin (θ / 2) ^ 2 := by rw [hcos]; ring
      _ = (2 * |Real.sin (θ / 2)|) ^ 2 := by rw [mul_pow, hsq_abs]; ring
  nlinarith [sq_nonneg (‖(1 : ℂ) - Complex.exp ((θ : ℂ) * Complex.I)‖ - 2 * |Real.sin (θ / 2)|)]

lemma norm_cyclicChar (M : ℕ) (a : ZMod M) : ‖cyclicChar M a‖ = 1 :=
  norm_exp_real_mul_I _

lemma norm_zeta (M : ℕ) : ‖zeta M‖ = 1 :=
  norm_exp_real_mul_I _

lemma cyclicChar_zero (M : ℕ) [NeZero M] : cyclicChar M 0 = 1 := by
  simp [cyclicChar]

lemma exp_nat_mul_two_pi_I (q : ℕ) :
    Complex.exp (((q : ℝ) * (2 * Real.pi) : ℝ) * Complex.I) = 1 := by
  have h : (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      (q : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- `cyclicChar M` 为循环群加性同态：`e_M(a + b) = e_M(a) * e_M(b)`。 -/
theorem cyclicChar_add {M : ℕ} [NeZero M] (a b : ZMod M) :
    cyclicChar M (a + b) = cyclicChar M a * cyclicChar M b := by
  unfold cyclicChar
  rw [← Complex.exp_add]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hdiv : a.val + b.val = (a + b).val + M * ((a.val + b.val) / M) := by
    rw [ZMod.val_add]
    exact (Nat.mod_add_div (a.val + b.val) M).symm
  have hreal : (a.val : ℝ) + (b.val : ℝ) =
      ((a + b).val : ℝ) + (M : ℝ) * (((a.val + b.val) / M : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  have hexp :
      ((2 * Real.pi * (a.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I +
      ((2 * Real.pi * (b.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * ((a + b).val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I +
      ((((((a.val + b.val) / M : ℕ) : ℝ) * (2 * Real.pi)) : ℝ) : ℂ) * Complex.I := by
    have hr : 2 * Real.pi * (a.val : ℝ) / (M : ℝ) + 2 * Real.pi * (b.val : ℝ) / (M : ℝ) =
        2 * Real.pi * ((a + b).val : ℝ) / (M : ℝ) +
          (((a.val + b.val) / M : ℕ) : ℝ) * (2 * Real.pi) := by
      have h1 : 2 * Real.pi * (a.val : ℝ) / (M : ℝ) + 2 * Real.pi * (b.val : ℝ) / (M : ℝ) =
          2 * Real.pi * ((a.val : ℝ) + (b.val : ℝ)) / (M : ℝ) := by ring
      rw [h1, hreal]
      field_simp [hM]
    have hc : (((2 * Real.pi * (a.val : ℝ) / (M : ℝ) +
        2 * Real.pi * (b.val : ℝ) / (M : ℝ) : ℝ) : ℂ)) =
        (((2 * Real.pi * ((a + b).val : ℝ) / (M : ℝ) +
          (((a.val + b.val) / M : ℕ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) :=
      congrArg (fun r : ℝ => (r : ℂ)) hr
    push_cast at hc ⊢
    linear_combination hc * Complex.I
  rw [hexp, Complex.exp_add, exp_nat_mul_two_pi_I, mul_one]

lemma cyclicChar_neg {M : ℕ} [NeZero M] (a : ZMod M) :
    cyclicChar M (-a) = (cyclicChar M a)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← cyclicChar_add, neg_add_cancel, cyclicChar_zero]

lemma cyclicChar_sub {M : ℕ} [NeZero M] (a b : ZMod M) :
    cyclicChar M (a - b) = cyclicChar M a * cyclicChar M (-b) := by
  rw [sub_eq_add_neg, cyclicChar_add]

lemma cyclicChar_nsmul {M : ℕ} [NeZero M] (n : ℕ) (a : ZMod M) :
    cyclicChar M (n • a) = (cyclicChar M a) ^ n := by
  induction n with
  | zero => simp [cyclicChar_zero]
  | succ k ih =>
    rw [succ_nsmul, cyclicChar_add, ih, pow_succ]

lemma cyclicChar_natCast {M : ℕ} [NeZero M] (n : ℕ) :
    cyclicChar M (n : ZMod M) = (zeta M) ^ n := by
  have h1 : cyclicChar M (1 : ZMod M) = zeta M := by
    by_cases hM1 : M = 1
    · subst hM1
      have hv0 : (1 : ZMod 1).val = 0 := Nat.lt_one_iff.mp (ZMod.val_lt _)
      simp only [cyclicChar, zeta, hv0, Nat.cast_zero, mul_zero,
        Nat.cast_one, div_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      have h : (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [h, Complex.exp_two_pi_mul_I]
    · have hv : (1 : ZMod M).val = 1 := ZMod.val_one'' hM1
      simp [cyclicChar, zeta, hv]
  have hn : (n : ZMod M) = n • (1 : ZMod M) := by simp
  rw [hn, cyclicChar_nsmul, h1]

lemma cyclicChar_natCast_mul {M : ℕ} [NeZero M] (j t : ℕ) :
    cyclicChar M ((j : ZMod M) * (t : ZMod M)) = (zeta M) ^ (j * t) := by
  rw [← Nat.cast_mul, cyclicChar_natCast]

/-- `‖1 - e_M(a)‖ = 2 * |sin (π * a.val / M)|`。 -/
theorem norm_one_sub_cyclicChar {M : ℕ} (a : ZMod M) :
    ‖(1 : ℂ) - cyclicChar M a‖ = 2 * |Real.sin (Real.pi * (a.val : ℝ) / (M : ℝ))| := by
  unfold cyclicChar
  rw [norm_one_sub_exp_I]
  have harg : 2 * Real.pi * (a.val : ℝ) / (M : ℝ) / 2 =
      Real.pi * (a.val : ℝ) / (M : ℝ) := by ring
  rw [harg]

/-- 非零元处的特征值不等于 `1`。 -/
theorem cyclicChar_ne_one {M : ℕ} [NeZero M] {a : ZMod M} (ha : a ≠ 0) :
    cyclicChar M a ≠ 1 := by
  intro heq
  have hnorm : ‖(1 : ℂ) - cyclicChar M a‖ = 0 := by rw [heq, sub_self, norm_zero]
  rw [norm_one_sub_cyclicChar] at hnorm
  have hval_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
  have hval_lt : a.val < M := ZMod.val_lt a
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hθ_pos : 0 < Real.pi * (a.val : ℝ) / (M : ℝ) := by
    apply div_pos (mul_pos Real.pi_pos (Nat.cast_pos.mpr hval_pos)) hM_pos
  have hθ_lt : Real.pi * (a.val : ℝ) / (M : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hM_pos]
    have hlt_r : (a.val : ℝ) < (M : ℝ) := Nat.cast_lt.mpr hval_lt
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * (a.val : ℝ) / (M : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hpos : 0 < 2 * |Real.sin (Real.pi * (a.val : ℝ) / (M : ℝ))| := by
    rw [abs_of_pos hsin_pos]; linarith
  linarith

/-- 循环群特征的正交关系：`∑_{j ∈ ZMod M} e_M(j * a) = if a = 0 then M else 0`。 -/
theorem sum_cyclicChar_eq {M : ℕ} [NeZero M] (a : ZMod M) :
    ∑ j : ZMod M, cyclicChar M (j * a) = if a = 0 then (M : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [cyclicChar_zero, ZMod.card]
  · rw [ite_eq_right ha]
    have hbij : ∑ j : ZMod M, cyclicChar M (j * a) =
        ∑ k ∈ Finset.range M, (cyclicChar M a) ^ k := by
      refine Finset.sum_bij (fun (j : ZMod M) _ => j.val) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_range.mpr (ZMod.val_lt j)
      · intro j₁ _ j₂ _ h
        exact ZMod.val_injective M h
      · intro k hk
        refine ⟨(k : ZMod M), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
      · intro j _
        have hj : j * a = j.val • a := by
          rw [nsmul_eq_mul, ZMod.natCast_zmod_val]
        rw [hj, cyclicChar_nsmul]
    rw [hbij]
    have hgeom : (∑ k ∈ Finset.range M, (cyclicChar M a) ^ k) * (cyclicChar M a - 1) =
        (cyclicChar M a) ^ M - 1 :=
      geom_sum_mul (cyclicChar M a) M
    have hpow : (cyclicChar M a) ^ M = 1 := by
      rw [← cyclicChar_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, cyclicChar_zero]
    rw [hpow, sub_self] at hgeom
    have hne : cyclicChar M a - 1 ≠ 0 := sub_ne_zero.mpr (cyclicChar_ne_one ha)
    exact (mul_eq_zero.mp hgeom).resolve_right hne

/-- 循环群 `ZMod (2 * J0 + 1)` 上指示函数 `1_{1 ≤ t ≤ J0}` 的有限傅里叶系数。 -/
def fourierCoeff (J0 : ℕ) (j : ZMod (2 * J0 + 1)) : ℂ :=
  (((2 * J0 + 1 : ℕ) : ℂ))⁻¹ *
    ∑ t ∈ Finset.Icc 1 J0, cyclicChar (2 * J0 + 1) (-(j * (t : ZMod (2 * J0 + 1))))

/-- **定理 2c（循环群指示函数的精确有限傅里叶展开）**：
对任意 `u : ZMod (2 * J0 + 1)`，
`1_{u.val ∈ [1, J0]} = ∑_{j ∈ ZMod (2 * J0 + 1)} fourierCoeff J0 j * cyclicChar (2 * J0 + 1) (j * u)`。 -/
theorem indicator_cyclic_fourier_expansion (J0 : ℕ) (u : ZMod (2 * J0 + 1)) :
    (if u.val ∈ Finset.Icc 1 J0 then (1 : ℂ) else 0) =
      ∑ j : ZMod (2 * J0 + 1), fourierCoeff J0 j * cyclicChar (2 * J0 + 1) (j * u) := by
  let M : ℕ := 2 * J0 + 1
  have : NeZero M := ⟨by omega⟩
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hrew : ∀ j : ZMod M,
      fourierCoeff J0 j * cyclicChar M (j * u) =
        (M : ℂ)⁻¹ * ∑ t ∈ Finset.Icc 1 J0, cyclicChar M (j * (u - (t : ZMod M))) := by
    intro j
    unfold fourierCoeff
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← cyclicChar_add]
    congr 1
    ring
  change (if u.val ∈ Finset.Icc 1 J0 then (1 : ℂ) else 0) =
    ∑ j : ZMod M, fourierCoeff J0 j * cyclicChar M (j * u)
  simp_rw [hrew, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ t ∈ Finset.Icc 1 J0,
      ∑ j : ZMod M, cyclicChar M (j * (u - (t : ZMod M))) =
        if u.val = t then (M : ℂ) else 0 := by
    intro t ht
    rw [sum_cyclicChar_eq]
    have ht_lt : t < M := by
      have := (Finset.mem_Icc.mp ht).2
      omega
    have hiff : u - (t : ZMod M) = 0 ↔ u.val = t := by
      rw [sub_eq_zero]
      constructor
      · intro h
        rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt]
      · intro h
        apply ZMod.val_injective M
        rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt ht_lt]
    simp only [hiff]
  rw [Finset.sum_congr rfl hinner]
  by_cases hu : u.val ∈ Finset.Icc 1 J0
  · rw [ite_eq_left hu, Finset.sum_ite_eq (Finset.Icc 1 J0) u.val (fun _ => (M : ℂ)),
      ite_eq_left hu, inv_mul_cancel₀ hM_ne]
  · rw [ite_eq_right hu, Finset.sum_ite_eq (Finset.Icc 1 J0) u.val (fun _ => (M : ℂ)),
      ite_eq_right hu, mul_zero]

/-- **定理 2d（`CP20-Q4 §6` 秩分离精确展开）**：
对 `1 ≤ x, y ≤ J0`，指示函数 `1_{x < y}` 精确展开为变量分离的单位模特征乘积之和。 -/
theorem lt_indicator_fourier_separation {J0 x y : ℕ} (hJ0 : 1 ≤ J0)
    (hx1 : 1 ≤ x) (hx2 : x ≤ J0) (hy1 : 1 ≤ y) (hy2 : y ≤ J0) :
    (if x < y then (1 : ℂ) else 0) =
      ∑ j : ZMod (2 * J0 + 1),
        fourierCoeff J0 j *
          cyclicChar (2 * J0 + 1) (j * (y : ZMod (2 * J0 + 1))) *
          cyclicChar (2 * J0 + 1) (-(j * (x : ZMod (2 * J0 + 1)))) := by
  have : NeZero (2 * J0 + 1) := ⟨by omega⟩
  have hiff := cyclic_order_zmod_iff hJ0 hx1 hx2 hy1 hy2
  have h1 : (if x < y then (1 : ℂ) else 0) =
      (if ((y : ZMod (2 * J0 + 1)) - (x : ZMod (2 * J0 + 1))).val ∈ Finset.Icc 1 J0
        then (1 : ℂ) else 0) := by
    simp [hiff]
  rw [h1, indicator_cyclic_fourier_expansion]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← cyclicChar_add]
  congr 2
  ring

/-- 离散几何和（指标 `1 ≤ t ≤ J0`）的精确闭合公式。 -/
theorem geom_sum_Icc_eq (J0 : ℕ) {z : ℂ} (hz : z ≠ 1) :
    ∑ t ∈ Finset.Icc 1 J0, z ^ t = z * (1 - z ^ J0) / (1 - z) := by
  have hne : 1 - z ≠ 0 := sub_ne_zero.mpr hz.symm
  rw [eq_div_iff hne]
  have hrew : ∑ t ∈ Finset.Icc 1 J0, z ^ t = z * ∑ k ∈ Finset.range J0, z ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun t _ => t - 1) ?_ ?_ ?_ ?_
    · intro t ht
      have h := Finset.mem_Icc.mp ht
      exact Finset.mem_range.mpr (by omega)
    · intro t₁ ht₁ t₂ ht₂ h
      have h1 := Finset.mem_Icc.mp ht₁
      have h2 := Finset.mem_Icc.mp ht₂
      omega
    · intro k hk
      have hkl := Finset.mem_range.mp hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht
      have h1 := (Finset.mem_Icc.mp ht).1
      cases t with
      | zero => omega
      | succ k => simp [pow_succ']
  rw [hrew]
  have hgs : (∑ k ∈ Finset.range J0, z ^ k) * (1 - z) = 1 - z ^ J0 := by
    have h := geom_sum_mul z J0
    linear_combination -h
  calc
    z * (∑ k ∈ Finset.range J0, z ^ k) * (1 - z)
        = z * ((∑ k ∈ Finset.range J0, z ^ k) * (1 - z)) := by ring
    _ = z * (1 - z ^ J0) := by rw [hgs]

/-- 单位圆上任意 `z ≠ 1`（`‖z‖ = 1`）的离散几何和精确模长界：`‖∑_{t=1}^{J0} z^t‖ ≤ 2 / ‖1 - z‖`。 -/
theorem geom_sum_Icc_norm_le (J0 : ℕ) {z : ℂ} (hnorm : ‖z‖ = 1) (hz : z ≠ 1) :
    ‖∑ t ∈ Finset.Icc 1 J0, z ^ t‖ ≤ 2 / ‖1 - z‖ := by
  rw [geom_sum_Icc_eq J0 hz, norm_div, norm_mul, hnorm, one_mul]
  have hnum : ‖(1 : ℂ) - z ^ J0‖ ≤ 2 := by
    calc
      ‖(1 : ℂ) - z ^ J0‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ J0‖ := norm_sub_le _ _
      _ = 1 + ‖z‖ ^ J0 := by rw [norm_one, norm_pow]
      _ = 2 := by rw [hnorm, one_pow]; norm_num
  exact div_le_div_of_nonneg_right hnum (norm_nonneg _)

/-- **定理 2e（单位根离散几何和模长界）**：
对 `M ≥ 1` 与非零频率 `j : ZMod M`（`j ≠ 0`），
1. `‖∑_{t=1}^{J0} (ζ_M)^{j.val * t}‖ ≤ 2 / ‖1 - (ζ_M)^{j.val}‖`；
2. `‖∑_{t=1}^{J0} (ζ_M)^{j.val * t}‖ ≤ 1 / |sin (π * j.val / M)|`。 -/
theorem geom_sum_zeta_norm_le {M : ℕ} [NeZero M] (J0 : ℕ) {j : ZMod M} (hj : j ≠ 0) :
    ‖∑ t ∈ Finset.Icc 1 J0, (zeta M) ^ (j.val * t)‖ ≤ 2 / ‖1 - (zeta M) ^ j.val‖ := by
  have hrew : ∀ t : ℕ, (zeta M) ^ (j.val * t) = ((zeta M) ^ j.val) ^ t := fun t => pow_mul _ _ _
  simp_rw [hrew]
  have hchar : (zeta M) ^ j.val = cyclicChar M j := by
    rw [← cyclicChar_natCast, ZMod.natCast_zmod_val]
  have hnorm : ‖(zeta M) ^ j.val‖ = 1 := by rw [hchar, norm_cyclicChar]
  have hne : (zeta M) ^ j.val ≠ 1 := by rw [hchar]; exact cyclicChar_ne_one hj
  exact geom_sum_Icc_norm_le J0 hnorm hne

theorem geom_sum_zeta_norm_le_inv_sin {M : ℕ} [NeZero M] (J0 : ℕ) {j : ZMod M} (hj : j ≠ 0) :
    ‖∑ t ∈ Finset.Icc 1 J0, (zeta M) ^ (j.val * t)‖ ≤
      1 / |Real.sin (Real.pi * (j.val : ℝ) / (M : ℝ))| := by
  have h1 := geom_sum_zeta_norm_le J0 hj
  have hchar : (zeta M) ^ j.val = cyclicChar M j := by
    rw [← cyclicChar_natCast, ZMod.natCast_zmod_val]
  rw [hchar, norm_one_sub_cyclicChar] at h1
  have h2 : (2 : ℝ) / (2 * |Real.sin (Real.pi * (j.val : ℝ) / (M : ℝ))|) =
      1 / |Real.sin (Real.pi * (j.val : ℝ) / (M : ℝ))| := by
    field_simp
  linarith

/-- 离散 Jordan 不等式（无需微积分，纯三角和差化积与离散凹性）：
对任意正整数 `M` 与 `0 ≤ k` 满足 `2 * k ≤ M`，有 `2 * k / M ≤ sin (π * k / M)`。 -/
private lemma two_mul_div_le_sin_pi_mul_div {M k : ℕ} (hM : 0 < M) (h2k : 2 * k ≤ M) :
    2 * (k : ℝ) / (M : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  set θ : ℝ := Real.pi / (2 * (M : ℝ))
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by linarith)
  let a : ℕ → ℝ := fun i => Real.sin ((i : ℝ) * θ)
  let d : ℕ → ℝ := fun i => a (i + 1) - a i
  have hd_eq : ∀ i : ℕ, d i = 2 * Real.cos (((i : ℝ) + 1 / 2) * θ) * Real.sin (θ / 2) := by
    intro i
    change Real.sin (((i + 1 : ℕ) : ℝ) * θ) - Real.sin ((i : ℝ) * θ) = _
    have h1 : ((i + 1 : ℕ) : ℝ) * θ = ((i : ℝ) + 1 / 2) * θ + θ / 2 := by
      push_cast; ring
    have h2 : (i : ℝ) * θ = ((i : ℝ) + 1 / 2) * θ - θ / 2 := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have hsin_half_nn : 0 ≤ Real.sin (θ / 2) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have : θ / 2 = Real.pi / (4 * (M : ℝ)) := by simp only [θ]; ring
    rw [this, div_le_iff₀ (by linarith : (0 : ℝ) < 4 * (M : ℝ))]
    nlinarith [Real.pi_pos]
  have hd_anti : ∀ i j : ℕ, i ≤ j → j < M → d j ≤ d i := by
    intro i j hij hjM
    rw [hd_eq i, hd_eq j]
    apply mul_le_mul_of_nonneg_right _ hsin_half_nn
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · positivity
    · have hj_le : (j : ℝ) + 1 / 2 ≤ (M : ℝ) := by
        have : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hjM
        linarith
      calc
        ((j : ℝ) + 1 / 2) * θ ≤ (M : ℝ) * (Real.pi / (2 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_right hj_le (le_of_lt hθ_pos)
        _ = Real.pi / 2 := by field_simp [ne_of_gt hM_pos]
        _ ≤ Real.pi := by linarith [Real.pi_pos]
    · have hij_r : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      nlinarith
  -- 离散平均单调性：对 n = 2*k ≤ M，M * ∑_{i < n} d i ≥ n * ∑_{i < M} d i
  set n : ℕ := 2 * k
  have hsum_tail : ∑ i ∈ Finset.range M, d i =
      ∑ i ∈ Finset.range n, d i + ∑ j ∈ Finset.Ico n M, d j := by
    have hdisj : Disjoint (Finset.range n) (Finset.Ico n M) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := Finset.mem_range.mp hx1
      have h2 := (Finset.mem_Ico.mp hx2).1
      omega
    have hunion : Finset.range M = Finset.range n ∪ Finset.Ico n M := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hdiff_nn : 0 ≤ ((M - n : ℕ) : ℝ) * ∑ i ∈ Finset.range n, d i -
      (n : ℝ) * ∑ j ∈ Finset.Ico n M, d j := by
    have hcard_ico : (Finset.Ico n M).card = M - n := Nat.card_Ico n M
    have h1 : ((M - n : ℕ) : ℝ) * ∑ i ∈ Finset.range n, d i =
        ∑ i ∈ Finset.range n, ∑ _j ∈ Finset.Ico n M, d i := by
      simp [Finset.sum_const, hcard_ico, nsmul_eq_mul, Finset.mul_sum]
    have h2 : (n : ℝ) * ∑ j ∈ Finset.Ico n M, d j =
        ∑ _i ∈ Finset.range n, ∑ j ∈ Finset.Ico n M, d j := by
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun i hi => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun j hj => ?_
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hj_ge : n ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_lt : j < M := (Finset.mem_Ico.mp hj).2
    linarith [hd_anti i j (by omega) hj_lt]
  have htele_n : ∑ i ∈ Finset.range n, d i = Real.sin (Real.pi * (k : ℝ) / (M : ℝ)) := by
    have ht := Finset.sum_range_sub a n
    have h0 : a 0 = 0 := by simp [a]
    have hn_eq : a n = Real.sin (Real.pi * (k : ℝ) / (M : ℝ)) := by
      simp only [a, n, θ]
      congr 1
      push_cast
      field_simp [ne_of_gt hM_pos]
    simpa [d, h0, hn_eq] using ht
  have htele_M : ∑ i ∈ Finset.range M, d i = 1 := by
    have ht := Finset.sum_range_sub a M
    have h0 : a 0 = 0 := by simp [a]
    have hM_eq : a M = 1 := by
      simp only [a, θ]
      have harg : (M : ℝ) * (Real.pi / (2 * (M : ℝ))) = Real.pi / 2 := by
        field_simp [ne_of_gt hM_pos]
      rw [harg, Real.sin_pi_div_two]
    simpa [d, h0, hM_eq] using ht
  have hM_sub : ((M - n : ℕ) : ℝ) = (M : ℝ) - (n : ℝ) := Nat.cast_sub h2k
  rw [div_le_iff₀ hM_pos]
  have hmain : (n : ℝ) * ∑ i ∈ Finset.range M, d i ≤ (M : ℝ) * ∑ i ∈ Finset.range n, d i := by
    rw [hsum_tail]
    rw [hM_sub] at hdiff_nn
    linarith
  rw [htele_M, htele_n, mul_one] at hmain
  have hn_cast : (n : ℝ) = 2 * (k : ℝ) := by simp [n]
  linarith

/-- **定理 2f（`CP20-Q4 §6` 傅里叶系数显式衰减界）**：
对非零频率 `j ≠ 0`（在 `ZMod (2 * J0 + 1)` 中），
`‖fourierCoeff J0 j‖ ≤ 1 / (2 * min j.val (2 * J0 + 1 - j.val))`。 -/
theorem norm_fourierCoeff_le_inv_min {J0 : ℕ} {j : ZMod (2 * J0 + 1)} (hj : j ≠ 0) :
    ‖fourierCoeff J0 j‖ ≤ 1 / (2 * ((min j.val (2 * J0 + 1 - j.val) : ℕ) : ℝ)) := by
  let M : ℕ := 2 * J0 + 1
  have : NeZero M := ⟨by omega⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hneg_ne : -j ≠ 0 := neg_ne_zero.mpr hj
  have hsum_eq : ∑ t ∈ Finset.Icc 1 J0, cyclicChar M (-(j * (t : ZMod M))) =
      ∑ t ∈ Finset.Icc 1 J0, (cyclicChar M (-j)) ^ t := by
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 : -(j * (t : ZMod M)) = t • (-j) := by
      rw [nsmul_eq_mul]; ring
    rw [h1, cyclicChar_nsmul]
  have hfc_norm : ‖fourierCoeff J0 j‖ ≤
      (M : ℝ)⁻¹ * (1 / |Real.sin (Real.pi * ((-j).val : ℝ) / (M : ℝ))|) := by
    unfold fourierCoeff
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hgeom := geom_sum_Icc_norm_le J0 (norm_cyclicChar M (-j)) (cyclicChar_ne_one hneg_ne)
    change (((M : ℝ))⁻¹ * ‖∑ t ∈ Finset.Icc 1 J0, cyclicChar M (-(j * (t : ZMod M)))‖) ≤ _
    rw [hsum_eq]
    rw [norm_one_sub_cyclicChar] at hgeom
    have h2 : (2 : ℝ) / (2 * |Real.sin (Real.pi * ((-j).val : ℝ) / (M : ℝ))|) =
        1 / |Real.sin (Real.pi * ((-j).val : ℝ) / (M : ℝ))| := by
      field_simp
    rw [h2] at hgeom
    exact mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr (le_of_lt hM_pos))
  -- 利用 sin(π(M - a)/M) = sin(πa/M) 化为 min(j.val, M - j.val)
  have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hj ((ZMod.val_eq_zero j).mp h0))
  have hj_lt : j.val < M := ZMod.val_lt j
  have hneg_val : (-j).val = M - j.val := by
    rw [ZMod.neg_val, ite_eq_right hj]
  set k : ℕ := min j.val (M - j.val)
  have hk_pos : 0 < k := lt_min hj_pos (by omega)
  have hk_le : 2 * k ≤ M := by omega
  have hsin_eq : |Real.sin (Real.pi * ((-j).val : ℝ) / (M : ℝ))| =
      Real.sin (Real.pi * (k : ℝ) / (M : ℝ)) := by
    have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hθ_pos : 0 < Real.pi * (k : ℝ) / (M : ℝ) :=
      div_pos (mul_pos Real.pi_pos hk_pos_r) hM_pos
    have hθ_lt : Real.pi * (k : ℝ) / (M : ℝ) < Real.pi := by
      rw [div_lt_iff₀ hM_pos]
      have : (k : ℝ) < (M : ℝ) := Nat.cast_lt.mpr (by omega)
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (Real.pi * (k : ℝ) / (M : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    by_cases hle : j.val ≤ M - j.val
    · have hk_eq : k = j.val := min_eq_left hle
      have harg : Real.pi * ((-j).val : ℝ) / (M : ℝ) =
          Real.pi - Real.pi * (k : ℝ) / (M : ℝ) := by
        rw [hneg_val, hk_eq, Nat.cast_sub (le_of_lt hj_lt)]
        field_simp [ne_of_gt hM_pos]
      rw [harg, Real.sin_pi_sub, abs_of_pos hsin_pos]
    · have hk_eq : k = M - j.val := min_eq_right (le_of_not_ge hle)
      rw [hneg_val, ← hk_eq, abs_of_pos hsin_pos]
  -- 离散 Jordan 不等式：2 * k / M ≤ sin(π * k / M)
  have hjordan : 2 * (k : ℝ) / (M : ℝ) ≤ Real.sin (Real.pi * (k : ℝ) / (M : ℝ)) :=
    two_mul_div_le_sin_pi_mul_div (NeZero.pos M) hk_le
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by
    have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    linarith
  have hdiv_pos : 0 < 2 * (k : ℝ) / (M : ℝ) := div_pos h2k_pos hM_pos
  have hinv_le : 1 / Real.sin (Real.pi * (k : ℝ) / (M : ℝ)) ≤ (M : ℝ) / (2 * (k : ℝ)) := by
    calc
      1 / Real.sin (Real.pi * (k : ℝ) / (M : ℝ))
          ≤ 1 / (2 * (k : ℝ) / (M : ℝ)) := one_div_le_one_div_of_le hdiv_pos hjordan
      _ = (M : ℝ) / (2 * (k : ℝ)) := one_div_div _ _
  change ‖fourierCoeff J0 j‖ ≤ 1 / (2 * (k : ℝ))
  calc
    ‖fourierCoeff J0 j‖
        ≤ (M : ℝ)⁻¹ * (1 / Real.sin (Real.pi * (k : ℝ) / (M : ℝ))) := by
          rwa [hsin_eq] at hfc_norm
    _ ≤ (M : ℝ)⁻¹ * ((M : ℝ) / (2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_le (inv_nonneg.mpr (le_of_lt hM_pos))
    _ = 1 / (2 * (k : ℝ)) := by
          field_simp [ne_of_gt hM_pos]

/-- 零频傅里叶系数的精确值与 `≤ 1 / 2` 上界。 -/
lemma norm_fourierCoeff_zero_le (J0 : ℕ) :
    ‖fourierCoeff J0 0‖ ≤ 1 / 2 := by
  have : NeZero (2 * J0 + 1) := ⟨by omega⟩
  unfold fourierCoeff
  simp only [zero_mul, neg_zero, cyclicChar_zero, Finset.sum_const, Nat.card_Icc,
    Nat.add_sub_cancel, nsmul_eq_mul, mul_one, norm_mul, norm_inv, Complex.norm_natCast]
  have hpos : (0 : ℝ) < ((2 * J0 + 1 : ℕ) : ℝ) := by positivity
  rw [inv_mul_eq_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  push_cast
  linarith

/-- **定理 2g（傅里叶系数 `L¹` 范数对数型上界，`CP20-Q4 §6`）**：
`∑_{j ∈ ZMod (2 * J0 + 1)} ‖fourierCoeff J0 j‖ ≤ 1 / 2 + ∑_{k=1}^{J0} 1 / k`。 -/
theorem sum_norm_fourierCoeff_le (J0 : ℕ) :
    ∑ j : ZMod (2 * J0 + 1), ‖fourierCoeff J0 j‖ ≤
      1 / 2 + ∑ k ∈ Finset.Icc 1 J0, (1 : ℝ) / (k : ℝ) := by
  let M : ℕ := 2 * J0 + 1
  have : NeZero M := ⟨by omega⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod M))]
  have h0 := norm_fourierCoeff_zero_le J0
  -- 将非零频率按 k ∈ [1, J0] 成对分组：k 与 M - k
  have hnonzero : ∑ j ∈ Finset.univ.erase (0 : ZMod M), ‖fourierCoeff J0 j‖ ≤
      ∑ k ∈ Finset.Icc 1 J0, (1 : ℝ) / (k : ℝ) := by
    have hsplit : ∑ j ∈ Finset.univ.erase (0 : ZMod M), ‖fourierCoeff J0 j‖ =
        ∑ k ∈ Finset.Icc 1 J0,
          (‖fourierCoeff J0 (k : ZMod M)‖ + ‖fourierCoeff J0 ((M - k : ℕ) : ZMod M)‖) := by
      -- 将非零元素分为前一半 [1, J0] 与后一半 [J0+1, 2*J0]
      let S₁ : Finset (ZMod M) := (Finset.Icc 1 J0).image (fun k : ℕ => (k : ZMod M))
      let S₂ : Finset (ZMod M) := (Finset.Icc 1 J0).image (fun k : ℕ => ((M - k : ℕ) : ZMod M))
      have hinj₁ : Set.InjOn (fun k : ℕ => (k : ZMod M)) (Finset.Icc 1 J0 : Set ℕ) := by
        intro a ha b hb hab
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        have hv := congrArg ZMod.val hab
        rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        exact hv
      have hinj₂ : Set.InjOn (fun k : ℕ => ((M - k : ℕ) : ZMod M)) (Finset.Icc 1 J0 : Set ℕ) := by
        intro a ha b hb hab
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        have hv := congrArg ZMod.val hab
        rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        omega
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz₁
        obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hz₂
        have ha' := Finset.mem_Icc.mp ha
        have hb' := Finset.mem_Icc.mp hb
        have hv := congrArg ZMod.val hab
        rw [ZMod.val_natCast, ZMod.val_natCast,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
        omega
      have hunion : Finset.univ.erase (0 : ZMod M) = S₁ ∪ S₂ := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          S₁, S₂, Finset.mem_image, Finset.mem_Icc]
        constructor
        · intro hz
          have hpos : 0 < z.val := Nat.pos_of_ne_zero (fun h0 => hz ((ZMod.val_eq_zero z).mp h0))
          have hlt : z.val < M := ZMod.val_lt z
          by_cases hle : z.val ≤ J0
          · left
            exact ⟨z.val, ⟨by omega, hle⟩, ZMod.natCast_zmod_val z⟩
          · right
            refine ⟨M - z.val, ⟨by omega, by omega⟩, ?_⟩
            have hsub : M - (M - z.val) = z.val := by omega
            rw [hsub, ZMod.natCast_zmod_val]
        · rintro (⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩)
          · intro h0
            have hv := congrArg ZMod.val h0
            rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
            omega
          · intro h0
            have hv := congrArg ZMod.val h0
            rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
            omega
      rw [hunion, Finset.sum_union hdisj,
          Finset.sum_image (fun a ha b hb h => hinj₁ ha hb h),
          Finset.sum_image (fun a ha b hb h => hinj₂ ha hb h),
          ← Finset.sum_add_distrib]
    rw [hsplit]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_Icc.mp hk
    have hk_ne : (k : ZMod M) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    have hmk_ne : ((M - k : ℕ) : ZMod M) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
      omega
    have h1 := norm_fourierCoeff_le_inv_min hk_ne
    have h2 := norm_fourierCoeff_le_inv_min hmk_ne
    have hv1 : (k : ZMod M).val = k := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hv2 : ((M - k : ℕ) : ZMod M).val = M - k := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hv1] at h1
    rw [hv2] at h2
    have hmin1 : min k (2 * J0 + 1 - k) = k := min_eq_left (by omega)
    have hmin2 : min (M - k) (2 * J0 + 1 - (M - k)) = k := by
      have : 2 * J0 + 1 - (M - k) = k := by omega
      rw [this]
      exact min_eq_right (by omega)
    rw [hmin1] at h1
    rw [hmin2] at h2
    have hsum : (1 : ℝ) / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) := by ring
    linarith
  linarith

end CyclicOrderSeparation

/-! ### 3. 对角线相同有理分数 `h / A = h' / A'` 精确计数上界（`CP20-Q4 §6`, 式 (17)） -/

section DiagonalFractionCount

variable {K : Type*} [Field K] [Fintype K]

/-- 有限域 `K` 上次数为 `n` 的首一多项式构成的有限集。 -/
def monicsFinset (K : Type*) [Field K] [Fintype K] (n : ℕ) : Finset K[X] :=
  Finset.univ.image
    (fun v : Fin n → K => (((Polynomial.monicEquivDegreeLT n).trans
      (Polynomial.degreeLTEquiv K n).toEquiv).symm v).val)

lemma mem_monicsFinset {n : ℕ} {p : K[X]} :
    p ∈ monicsFinset K n ↔ p.Monic ∧ p.natDegree = n := by
  unfold monicsFinset
  rw [Finset.mem_image]
  set e := ((Polynomial.monicEquivDegreeLT (R := K) n).trans
    (Polynomial.degreeLTEquiv K n).toEquiv).symm
  constructor
  · rintro ⟨v, _, rfl⟩
    exact (e v).property
  · intro hp
    exact ⟨e.symm ⟨p, hp⟩, Finset.mem_univ _, by simp⟩

lemma card_monicsFinset (K : Type*) [Field K] [Fintype K] (n : ℕ) :
    (monicsFinset K n).card = Fintype.card K ^ n := by
  unfold monicsFinset
  set e := ((Polynomial.monicEquivDegreeLT (R := K) n).trans
    (Polynomial.degreeLTEquiv K n).toEquiv).symm
  have hinj : Function.Injective (fun v : Fin n → K => (e v).val) :=
    fun _ _ h => e.injective (Subtype.ext h)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- 有限域 `K` 上次数严格小于 `k` 的全部多项式（含零多项式）构成的有限集。 -/
def polysDegLT (K : Type*) [Field K] [Fintype K] (k : ℕ) : Finset K[X] :=
  Finset.univ.image (fun v : Fin k → K => ((Polynomial.degreeLTEquiv K k).symm v).val)

lemma mem_polysDegLT {k : ℕ} {p : K[X]} :
    p ∈ polysDegLT K k ↔ p ∈ Polynomial.degreeLT K k := by
  unfold polysDegLT
  rw [Finset.mem_image]
  constructor
  · rintro ⟨v, _, rfl⟩
    exact ((Polynomial.degreeLTEquiv K k).symm v).property
  · intro hp
    exact ⟨(Polynomial.degreeLTEquiv K k) ⟨p, hp⟩, Finset.mem_univ _, by simp⟩

lemma card_polysDegLT (K : Type*) [Field K] [Fintype K] (k : ℕ) :
    (polysDegLT K k).card = Fintype.card K ^ k := by
  unfold polysDegLT
  have hinj : Function.Injective (fun v : Fin k → K => ((Polynomial.degreeLTEquiv K k).symm v).val) :=
    fun _ _ h => (Polynomial.degreeLTEquiv K k).symm.injective (Subtype.ext h)
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- 有限域 `K` 上非零且 `natDegree < k` 的多项式构成的有限集。 -/
def nonzeroDegLT (K : Type*) [Field K] [Fintype K] (k : ℕ) : Finset K[X] :=
  (polysDegLT K k).erase 0

lemma mem_nonzeroDegLT {k : ℕ} {p : K[X]} :
    p ∈ nonzeroDegLT K k ↔ p ≠ 0 ∧ p.natDegree < k := by
  unfold nonzeroDegLT
  rw [Finset.mem_erase, mem_polysDegLT, Polynomial.mem_degreeLT]
  constructor
  · rintro ⟨hp0, hdeg⟩
    rw [Polynomial.degree_eq_natDegree hp0] at hdeg
    exact ⟨hp0, WithBot.coe_lt_coe.mp hdeg⟩
  · rintro ⟨hp0, hdeg⟩
    refine ⟨hp0, ?_⟩
    rw [Polynomial.degree_eq_natDegree hp0]
    exact WithBot.coe_lt_coe.mpr hdeg

lemma card_nonzeroDegLT (K : Type*) [Field K] [Fintype K] (k : ℕ) :
    (nonzeroDegLT K k).card = Fintype.card K ^ k - 1 := by
  unfold nonzeroDegLT
  have h0 : (0 : K[X]) ∈ polysDegLT K k := by
    rw [mem_polysDegLT]
    exact Submodule.zero_mem _
  rw [Finset.card_erase_of_mem h0, card_polysDegLT]

/-- 对角线相同有理分数四元组集合：
`(A, h, A', h')` 满足 `A, A'` 首一且次数为 `r`，`h, h'` 非零且次数 `< d`，且 `h * A' = h' * A`。 -/
def diagQuads (K : Type*) [Field K] [Fintype K] (d r : ℕ) :
    Finset (K[X] × K[X] × K[X] × K[X]) :=
  (monicsFinset K r ×ˢ nonzeroDegLT K d ×ˢ monicsFinset K r ×ˢ nonzeroDegLT K d).filter
    (fun q => q.2.1 * q.2.2.1 = q.2.2.2 * q.1)

lemma mem_diagQuads {d r : ℕ} {A h A' h' : K[X]} :
    (A, h, A', h') ∈ diagQuads K d r ↔
      (A.Monic ∧ A.natDegree = r) ∧
      (h ≠ 0 ∧ h.natDegree < d) ∧
      (A'.Monic ∧ A'.natDegree = r) ∧
      (h' ≠ 0 ∧ h'.natDegree < d) ∧
      h * A' = h' * A := by
  unfold diagQuads
  simp only [Finset.mem_filter, Finset.mem_product, mem_monicsFinset, mem_nonzeroDegLT]
  tauto

omit [Fintype K] in
/-- 辅助：`K[X]` 中任意非零多项式的首一正规化是首一的，且与之相伴。 -/
private lemma monic_normalize_of_ne_zero {p : K[X]} (hp : p ≠ 0) :
    (normalize p).Monic := by
  exact Polynomial.monic_normalize hp

omit [Fintype K] in
/-- **核心结构分解引理**：
对任意对角线四元组 `(A, h, A', h')`（满足 `h * A' = h' * A`），取首一最大公因子
`G = normalize (EuclideanDomain.gcd h A)`，令 `j = G.natDegree`，则 `j < d`，且存在唯一
`(A₀, h₀, G')` 满足：
- `A₀` 首一、`deg A₀ = r - j`；
- `h₀ ≠ 0`、`deg h₀ < d - j`、`IsCoprime h₀ A₀`；
- `G'` 首一、`deg G' = j`；
- `A = G * A₀`、`h = G * h₀`、`A' = G' * A₀`、`h' = G' * h₀`。 -/
theorem diagQuad_gcd_decomp {d r : ℕ} {A h A' h' : K[X]}
    (hA : A.Monic) (hAdeg : A.natDegree = r)
    (hh0 : h ≠ 0) (hhdeg : h.natDegree < d)
    (hA' : A'.Monic) (hA'deg : A'.natDegree = r)
    (hfrac : h * A' = h' * A) :
    let G := normalize (EuclideanDomain.gcd h A)
    let j := G.natDegree
    G.Monic ∧ j < d ∧ j ≤ r ∧
      ∃ A₀ h₀ G' : K[X],
        A₀.Monic ∧ A₀.natDegree = r - j ∧
        h₀ ≠ 0 ∧ h₀.natDegree < d - j ∧
        IsCoprime h₀ A₀ ∧
        G'.Monic ∧ G'.natDegree = j ∧
        A = G * A₀ ∧ h = G * h₀ ∧ A' = G' * A₀ ∧ h' = G' * h₀ := by
  set g := EuclideanDomain.gcd h A
  set G := normalize g
  set j := G.natDegree
  have hg_ne : g ≠ 0 := by
    intro h0
    have hdvd : g ∣ A := EuclideanDomain.gcd_dvd_right h A
    rw [h0, zero_dvd_iff] at hdvd
    exact hA.ne_zero hdvd
  have hG_monic : G.Monic := monic_normalize_of_ne_zero hg_ne
  have hG_ne : G ≠ 0 := hG_monic.ne_zero
  have hG_dvd_h : G ∣ h := (normalize_dvd_iff).mpr (EuclideanDomain.gcd_dvd_left h A)
  have hG_dvd_A : G ∣ A := (normalize_dvd_iff).mpr (EuclideanDomain.gcd_dvd_right h A)
  obtain ⟨h₀, hh_eq⟩ := hG_dvd_h
  obtain ⟨A₀, hA_eq⟩ := hG_dvd_A
  have hh₀_ne : h₀ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hh_eq
    exact hh0 hh_eq
  have hA₀_monic : A₀.Monic := by
    have hmul : (G * A₀).Monic := hA_eq ▸ hA
    exact hG_monic.of_mul_monic_left hmul
  have hA₀_ne : A₀ ≠ 0 := hA₀_monic.ne_zero
  have hj_lt_d : j < d := by
    have hdeg_h : h.natDegree = j + h₀.natDegree := by
      rw [hh_eq, Polynomial.natDegree_mul hG_ne hh₀_ne]
    omega
  have hdeg_A : r = j + A₀.natDegree := by
    rw [← hAdeg, hA_eq, hG_monic.natDegree_mul hA₀_monic]
  have hj_le_r : j ≤ r := by omega
  have hA₀_deg : A₀.natDegree = r - j := by omega
  have hh₀_deg : h₀.natDegree < d - j := by
    have hdeg_h : h.natDegree = j + h₀.natDegree := by
      rw [hh_eq, Polynomial.natDegree_mul hG_ne hh₀_ne]
    omega
  -- 利用 Bézout 等式证明 IsCoprime h₀ A₀
  have hcop : IsCoprime h₀ A₀ := by
    have hbez : g = h * EuclideanDomain.gcdA h A + A * EuclideanDomain.gcdB h A :=
      EuclideanDomain.gcd_eq_gcd_ab h A
    obtain ⟨u, hu⟩ : Associated g G := associated_normalize g
    -- u : K[X]ˣ, g * u = G
    refine ⟨EuclideanDomain.gcdA h A * (u : K[X]),
            EuclideanDomain.gcdB h A * (u : K[X]), ?_⟩
    apply mul_left_cancel₀ hG_ne
    calc
      G * (EuclideanDomain.gcdA h A * (u : K[X]) * h₀ +
           EuclideanDomain.gcdB h A * (u : K[X]) * A₀)
          = ((G * h₀) * EuclideanDomain.gcdA h A + (G * A₀) * EuclideanDomain.gcdB h A) * (u : K[X]) := by
              ring
      _ = (h * EuclideanDomain.gcdA h A + A * EuclideanDomain.gcdB h A) * (u : K[X]) := by
              rw [← hh_eq, ← hA_eq]
      _ = g * (u : K[X]) := by rw [← hbez]
      _ = G := hu
      _ = G * 1 := (mul_one G).symm
  -- 由 h * A' = h' * A 消去 G 得 h₀ * A' = h' * A₀
  have hred : h₀ * A' = h' * A₀ := by
    apply mul_left_cancel₀ hG_ne
    calc
      G * (h₀ * A') = (G * h₀) * A' := by ring
      _ = h * A' := by rw [← hh_eq]
      _ = h' * A := hfrac
      _ = h' * (G * A₀) := by rw [hA_eq]
      _ = G * (h' * A₀) := by ring
  -- 由 IsCoprime h₀ A₀ 及 A₀ ∣ h₀ * A'，得 A₀ ∣ A'
  have hA₀_dvd_A' : A₀ ∣ A' := by
    have hdvd_mul : A₀ ∣ h₀ * A' := ⟨h', by rw [hred, mul_comm]⟩
    exact hcop.symm.dvd_of_dvd_mul_left hdvd_mul
  obtain ⟨G', hA'_eq_mul⟩ := hA₀_dvd_A'
  have hA'_eq : A' = G' * A₀ := by rw [hA'_eq_mul, mul_comm]
  have hG'_monic : G'.Monic := by
    have hmul : (G' * A₀).Monic := hA'_eq ▸ hA'
    exact hA₀_monic.of_mul_monic_right hmul
  have hG'_deg : G'.natDegree = j := by
    have hdeg_A' : r = G'.natDegree + A₀.natDegree := by
      rw [← hA'deg, hA'_eq, hG'_monic.natDegree_mul hA₀_monic]
    omega
  have hh'_eq : h' = G' * h₀ := by
    apply mul_right_cancel₀ hA₀_ne
    calc
      h' * A₀ = h₀ * A' := hred.symm
      _ = h₀ * (G' * A₀) := by rw [hA'_eq]
      _ = (G' * h₀) * A₀ := by ring
  exact ⟨hG_monic, hj_lt_d, hj_le_r,
    ⟨A₀, h₀, G', hA₀_monic, hA₀_deg, hh₀_ne, hh₀_deg, hcop,
     hG'_monic, hG'_deg, hA_eq, hh_eq, hA'_eq, hh'_eq⟩⟩

/-- 固定公因子次数 `j < d` 的对角线纤维计数上界：
每个 `j` 纤维的大小 `≤ q ^ j * q ^ (r - j) * (q ^ (d - j) - 1) * q ^ j ≤ q ^ (r + d)`。 -/
theorem card_diagQuads_fiber_le (K : Type*) [Field K] [Fintype K]
    {d r j : ℕ} (hj : j < d) (hdr : d ≤ r) :
    ((diagQuads K d r).filter
      (fun q => (normalize (EuclideanDomain.gcd q.2.1 q.1)).natDegree = j)).card ≤
        Fintype.card K ^ (r + d) := by
  let dom := monicsFinset K j ×ˢ monicsFinset K (r - j) ×ˢ
    nonzeroDegLT K (d - j) ×ˢ monicsFinset K j
  let φ : K[X] × K[X] × K[X] × K[X] → K[X] × K[X] × K[X] × K[X] :=
    fun t => (t.1 * t.2.1, t.1 * t.2.2.1, t.2.2.2 * t.2.1, t.2.2.2 * t.2.2.1)
  have hsub : (diagQuads K d r).filter
      (fun q => (normalize (EuclideanDomain.gcd q.2.1 q.1)).natDegree = j) ⊆
      dom.image φ := by
    rintro ⟨A, h, A', h'⟩ hmem
    obtain ⟨hq, hdeg_eq⟩ := Finset.mem_filter.mp hmem
    obtain ⟨⟨hA, hAdeg⟩, ⟨hh0, hhdeg⟩, ⟨hA', hA'deg⟩, ⟨_, _⟩, hfrac⟩ := mem_diagQuads.mp hq
    have hdec := diagQuad_gcd_decomp hA hAdeg hh0 hhdeg hA' hA'deg hfrac
    rcases hdec with ⟨hG_monic, _, _, A₀, h₀, G', hA₀_m, hA₀_d, hh₀_ne, hh₀_d, _,
      hG'_m, hG'_d, hA_eq, hh_eq, hA'_eq, hh'_eq⟩
    rw [Finset.mem_image]
    refine ⟨(normalize (EuclideanDomain.gcd h A), A₀, h₀, G'), ?_, ?_⟩
    · simp only [dom, Finset.mem_product, mem_monicsFinset, mem_nonzeroDegLT]
      refine ⟨⟨hG_monic, hdeg_eq⟩, ⟨hA₀_m, ?_⟩, ⟨hh₀_ne, ?_⟩, ⟨hG'_m, ?_⟩⟩
      · rwa [hdeg_eq] at hA₀_d
      · rwa [hdeg_eq] at hh₀_d
      · rwa [hdeg_eq] at hG'_d
    · simp only [φ, ← hA_eq, ← hh_eq, ← hA'_eq, ← hh'_eq]
  calc
    ((diagQuads K d r).filter
        (fun q => (normalize (EuclideanDomain.gcd q.2.1 q.1)).natDegree = j)).card
        ≤ (dom.image φ).card := Finset.card_le_card hsub
    _ ≤ dom.card := Finset.card_image_le
    _ = Fintype.card K ^ j * (Fintype.card K ^ (r - j) *
          ((Fintype.card K ^ (d - j) - 1) * Fintype.card K ^ j)) := by
          simp only [dom, Finset.card_product, card_monicsFinset, card_nonzeroDegLT]
    _ ≤ Fintype.card K ^ j * (Fintype.card K ^ (r - j) *
          (Fintype.card K ^ (d - j) * Fintype.card K ^ j)) := by
          gcongr
          exact Nat.sub_le _ _
    _ = Fintype.card K ^ (r + d) := by
          rw [← pow_add, ← pow_add, ← pow_add]
          congr 1
          omega

/-- **定理 3（`CP20-Q4.tex` 式 (17) 对角线有理分数精确计数上界）**：
在有限域 `K`（`q = Fintype.card K`）上，对任意 `1 ≤ d ≤ r`，满足
`A, A'` 首一且次数为 `r`、`h, h'` 非零且次数 `< d` 且 `h * A' = h' * A`（即 `h / A = h' / A'`）
的四元组 `(A, h, A', h')` 总数至多为 `d * q ^ (r + d)`。 -/
theorem diagonal_fraction_count_eq17 (K : Type*) [Field K] [Fintype K]
    {d r : ℕ} (_hd : 1 ≤ d) (hdr : d ≤ r) :
    (diagQuads K d r).card ≤ d * Fintype.card K ^ (r + d) := by
  let f : K[X] × K[X] × K[X] × K[X] → ℕ :=
    fun q => (normalize (EuclideanDomain.gcd q.2.1 q.1)).natDegree
  have hmaps : ∀ q ∈ diagQuads K d r, f q ∈ Finset.range d := by
    rintro ⟨A, h, A', h'⟩ hq
    obtain ⟨⟨hA, hAdeg⟩, ⟨hh0, hhdeg⟩, ⟨hA', hA'deg⟩, ⟨_, _⟩, hfrac⟩ := mem_diagQuads.mp hq
    have hdec := diagQuad_gcd_decomp hA hAdeg hh0 hhdeg hA' hA'deg hfrac
    exact Finset.mem_range.mpr hdec.2.1
  have hpart : (diagQuads K d r).card =
      ∑ j ∈ Finset.range d, ((diagQuads K d r).filter (fun q => f q = j)).card := by
    have h := Finset.card_eq_sum_card_fiberwise hmaps
    simpa only [Finset.card_eq_sum_ones] using h
  rw [hpart]
  calc
    ∑ j ∈ Finset.range d, ((diagQuads K d r).filter (fun q => f q = j)).card
        ≤ ∑ _j ∈ Finset.range d, Fintype.card K ^ (r + d) := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact card_diagQuads_fiber_le K (Finset.mem_range.mp hj) hdr
    _ = d * Fintype.card K ^ (r + d) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

end DiagonalFractionCount

end BHQ4

#print axioms BHQ4.unique_crossing_prefix
#print axioms BHQ4.unique_crossing_prefix_window
#print axioms BHQ4.crossingPrefixEquiv
#print axioms BHQ4.crossingPrefixEquivSubset
#print axioms BHQ4.cyclic_order_iff
#print axioms BHQ4.cyclic_order_zmod_iff
#print axioms BHQ4.indicator_cyclic_fourier_expansion
#print axioms BHQ4.lt_indicator_fourier_separation
#print axioms BHQ4.geom_sum_zeta_norm_le
#print axioms BHQ4.geom_sum_zeta_norm_le_inv_sin
#print axioms BHQ4.norm_fourierCoeff_le_inv_min
#print axioms BHQ4.sum_norm_fourierCoeff_le
#print axioms BHQ4.diagonal_fraction_count_eq17
