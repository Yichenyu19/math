import GreavesBonferroni
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Joining the truncated bands, pointwise and at the exact reciprocal
mean, with positive relative errors. -/
noncomputable section
namespace GreavesBracket
open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {ι : Type*} [DecidableEq ι]

def correction (S : Finset ι) (u g : ι → ℝ) : ℝ :=
  ∑ i ∈ S, g i * ∏ j ∈ S.erase i, u j

theorem correction_insert (S : Finset ι) (u g : ι → ℝ) {a : ι} (ha : a ∉ S) :
    correction (insert a S) u g =
      g a*(∏ j ∈ S,u j) + u a*correction S u g := by
  unfold correction
  rw [sum_insert ha,erase_insert ha,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hia : i ≠ a := fun h => ha (h ▸ hi)
  rw [erase_insert_of_ne hia.symm,prod_insert (fun h => ha (mem_of_mem_erase h))]
  ring

theorem production_bounds (S : Finset ι) (q u g : ι → ℝ)
    (hq : ∀ i ∈ S, 0 ≤ q i) (hu : ∀ i ∈ S, q i ≤ u i)
    (hg : ∀ i ∈ S, u i-q i ≤ g i) :
    (∏ j ∈ S,u j)-correction S u g ≤ (∏ j ∈ S,q j) ∧
      (∏ j ∈ S,q j) ≤ ∏ j ∈ S,u j := by
  refine ⟨?_,Finset.prod_le_prod₀ hq hu⟩
  induction S using Finset.induction_on with
  | empty => simp [correction]
  | @insert a S ha ih =>
    rw [prod_insert ha,prod_insert ha,correction_insert _ _ _ ha]
    have hS : ∀ i ∈ S, 0 ≤ q i := fun i hi => hq i (mem_insert_of_mem hi)
    have hU : ∀ i ∈ S, q i ≤ u i := fun i hi => hu i (mem_insert_of_mem hi)
    have hG : ∀ i ∈ S, u i-q i ≤ g i := fun i hi => hg i (mem_insert_of_mem hi)
    have hqa := hq a (mem_insert_self ..)
    have hua := hu a (mem_insert_self ..)
    have hga := hg a (mem_insert_self ..)
    have hnon : 0 ≤ u a := hqa.trans hua
    have hP : 0 ≤ ∏ j ∈ S,u j := prod_nonneg (fun j hj => (hS j hj).trans (hU j hj))
    have hI := mul_le_mul_of_nonneg_left (ih hS hU hG) hnon
    have hJ := mul_le_mul_of_nonneg_right hga hP
    have hK := mul_le_mul_of_nonpos_left (Finset.prod_le_prod₀ hS hU) (sub_nonpos.mpr hua)
    nlinarith only [hI,hJ,hK]

/-- Relative mean bound using only summed individual relative gaps.
The lower polynomial does not need to be nonnegative. -/
theorem relative_bracket (S : Finset ι) (q u g : ι → ℝ) (σ : ℝ)
    (hq : ∀ i ∈ S, 0 < q i) (hu : ∀ i ∈ S, q i ≤ u i)
    (hg : ∀ i ∈ S, u i-q i ≤ g i)
    (hσ : (∑ i ∈ S, g i/q i) ≤ σ) :
    let Q := ∏ i ∈ S,q i
    let U := ∏ i ∈ S,u i
    (U-Q ≤ σ*Real.exp σ*Q) ∧
      (Q-(U-correction S u g) ≤ σ*Real.exp σ*Q) := by
  dsimp only
  let Q := ∏ i ∈ S,q i
  let U := ∏ i ∈ S,u i
  have hq0 := fun i hi => (hq i hi).le
  have hbr := production_bounds S q u g hq0 hu hg
  have hg0 (i : ι) (hi : i ∈ S) : 0 ≤ g i := (sub_nonneg.mpr (hu i hi)).trans (hg i hi)
  have hU0 (i : ι) (hi : i ∈ S) : 0 < u i := (hq i hi).trans_le (hu i hi)
  have hQ : 0 ≤ Q := prod_nonneg hq0
  have hU : 0 ≤ U := prod_nonneg fun i hi => (hU0 i hi).le
  have hσ0 : 0 ≤ σ := (sum_nonneg (fun i hi => div_nonneg (hg0 i hi) (hq i hi).le)).trans hσ
  have he : U ≤ Real.exp σ * Q := calc
    _ ≤ ∏ i ∈ S, Real.exp (g i/q i) * q i := by
      apply prod_le_prod₀ (fun i hi => (hU0 i hi).le)
      intro i hi
      have hf := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (g i / q i)) (hq0 i hi)
      have heq : (g i/q i+1)*q i = q i+g i := by rw [add_mul,div_mul_cancel₀ _ (hq i hi).ne',one_mul,add_comm]
      rw [heq] at hf
      linarith only [hg i hi,hf]
    _ = Real.exp (∑ i ∈ S, g i/q i) * Q := by
      rw [Finset.prod_mul_distrib,Real.exp_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hσ) hQ
  have hCorr : correction S u g ≤ σ*U := calc
    _ ≤ ∑ i ∈ S, (g i/q i)*U := by
      apply sum_le_sum
      intro i hi
      have hrec : (∏ j ∈ S.erase i, u j)*u i = U := prod_erase_mul _ _ hi
      rw [← hrec]
      have hp : 0 ≤ ∏ j ∈ S.erase i, u j :=
        prod_nonneg (fun j hj => (hU0 j (mem_of_mem_erase hj)).le)
      have hterm := mul_le_mul_of_nonneg_left (hu i hi) (div_nonneg (hg0 i hi) (hq0 i hi))
      have h0 : g i/q i*q i = g i := div_mul_cancel₀ _ (hq i hi).ne'
      rw [h0] at hterm
      calc
        _ ≤ ((g i/q i)*u i)*(∏ j ∈ S.erase i, u j) :=
          mul_le_mul_of_nonneg_right hterm hp
        _ = _ := by ring
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hσ hU
  have hex : Real.exp σ-1 ≤ σ*Real.exp σ := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-σ)) (Real.exp_nonneg σ)
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    nlinarith only [h]
  refine ⟨?_,?_⟩
  · calc
      U-Q ≤ (Real.exp σ-1)*Q := by nlinarith only [he]
      _ ≤ _ := mul_le_mul_of_nonneg_right hex hQ
  · have hb := mul_le_mul_of_nonneg_left he hσ0
    change Q - (U - correction S u g) ≤ _
    have hQU : Q ≤ U := hbr.2
    nlinarith only [hb,hQU,hCorr]

/-- Pointwise and reciprocal-weighted brackets are the same combinations
of the same finite band polynomials, evaluated at different event weights. -/
theorem bracket_with_band_truncations {J : Type*} [DecidableEq J]
    (Is : Finset J) (A : J → Finset ι) (k : J → ℕ) (w : ι → ℝ)
    (hw : ∀ i ∈ Is, ∀ p ∈ A i, 0 ≤ w p ∧ w p ≤ 1) :
    let u i := upper (A i) w (k i)
    let g i := elem (A i) w (2*k i+2)
    let q i := avoidance (A i) w
    (∏ i ∈ Is,u i)-correction Is u g ≤ (∏ i ∈ Is,q i) ∧
      (∏ i ∈ Is,q i) ≤ ∏ i ∈ Is,u i := by
  apply production_bounds
  · exact fun i hi => prod_nonneg (fun p hp => sub_nonneg.mpr (hw i hi p hp).2)
  · exact fun i hi => (upper_lower_avoidance (A i) w (k i) (hw i hi)).2.1
  · intro i hi
    obtain ⟨h₁,_,h₃⟩ := upper_lower_avoidance (A i) w (k i) (hw i hi)
    rw [← h₃]
    linarith

end GreavesBracket
#print axioms GreavesBracket.production_bounds
#print axioms GreavesBracket.relative_bracket
#print axioms GreavesBracket.bracket_with_band_truncations
