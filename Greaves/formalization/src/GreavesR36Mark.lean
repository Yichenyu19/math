import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Two exact local steps in the R36 one-mark argument

The occurrence type carries labels: equal sizes still correspond to distinct
occurrences. These lemmas do not formalize passage to the limiting kernel.
-/

open scoped BigOperators

namespace GreavesR36Mark

/-- Selecting exactly one deleted labelled atom costs no more than selecting
at least one. The formula is proved algebraically for any finite packet. -/
theorem single_mark_le_loss {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) (hl : ∀ i ∈ s, 0 ≤ w i)
    (hu : ∀ i ∈ s, w i ≤ 1) :
    (∑ i ∈ s, (1-w i) * ∏ j ∈ s.erase i, w j) ≤ 1 - ∏ i ∈ s, w i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hl' (i : ι) (hi : i ∈ s) := hl i (Finset.mem_insert_of_mem hi)
    have hu' (i : ι) (hi : i ∈ s) := hu i (Finset.mem_insert_of_mem hi)
    have hb : (∏ i ∈ s, w i) ≤ 1 := Finset.prod_le_one₀ hl' hu'
    have hla := hl a (Finset.mem_insert_self _ _)
    have hua := hu a (Finset.mem_insert_self _ _)
    have heq : ∑ i ∈ s, (1-w i) * ∏ j ∈ (insert a s).erase i, w j =
        w a * ∑ i ∈ s, (1-w i) * ∏ j ∈ s.erase i, w j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hai : a ≠ i := fun h => ha (h ▸ hi)
      have hae : a ∉ s.erase i := fun h => ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hai, Finset.prod_insert hae]
      ring
    rw [Finset.sum_insert ha, Finset.erase_insert ha, heq, Finset.prod_insert ha]
    have hscaled := mul_le_mul_of_nonneg_left (ih hl' hu') hla
    have hremaining := mul_nonneg (sub_nonneg.mpr hua) (sub_nonneg.mpr hb)
    linarith only [hscaled, hremaining]

/-- Specialize to the microscopic deletion weight in R36 marked.tex. -/
theorem microscopic_mark_le_loss {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : ι → ℝ) {a : ℝ} (ha : 0 ≤ a) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, Real.exp (-a*x i) * ∏ j ∈ s.erase i, (1-Real.exp (-a*x j))) ≤
      1 - ∏ i ∈ s, (1-Real.exp (-a*x i)) := by
  let w : ι → ℝ := fun i => 1-Real.exp (-a*x i)
  have hl : ∀ i ∈ s, 0 ≤ w i := by
    intro i hi
    apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg ha (hx i hi)])
  have hu : ∀ i ∈ s, w i ≤ 1 := by intro i _; exact sub_le_self _ (Real.exp_nonneg _)
  simpa only [w, sub_sub_cancel] using single_mark_le_loss s w hl hu

/-- The limiting inequality of R36 marked.tex is false even with the
elementary lower bound log(1+ε) ≥ 1−1/(1+ε); no numerical approximation
of a logarithm is used. -/
theorem contradict_marked_density :
    ¬ (∀ ε : ℝ, 0 < ε → ε < 1/2 →
      Real.log (1+ε) + ε*(1/2-ε)^2/324 ≤ ε) := by
  intro h
  let ε : ℝ := 1/10000
  have he : 0 < 1+ε := by dsimp [ε]; norm_num
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr he)
  rw [Real.log_inv] at hl
  have h' := h ε (by dsimp [ε]; norm_num) (by dsimp [ε]; norm_num)
  have hnum : ε < 1 - (1+ε)⁻¹ + ε*(1/2-ε)^2/324 := by
    dsimp [ε]
    norm_num
  linarith only [hnum, hl, h']

#print axioms single_mark_le_loss
#print axioms microscopic_mark_le_loss
#print axioms contradict_marked_density

end GreavesR36Mark

