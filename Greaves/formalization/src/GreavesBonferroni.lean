import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Validated finite Bonferroni polynomials for arbitrary per-event
probabilities, including 0/1 tests as a special case. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace GreavesBracket
open Finset
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

def elem (s : Finset ι) (w : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ A ∈ s.powersetCard k, ∏ p ∈ A, w p

@[simp] theorem elem_zero (s : Finset ι) (w : ι → ℝ) : elem s w 0 = 1 := by
  simp [elem]

@[simp] theorem elem_empty_succ (w : ι → ℝ) (k : ℕ) :
    elem ∅ w (k+1) = 0 := by
  rw [elem,powersetCard_eq_empty.mpr (by simp),sum_empty]

theorem elem_nonneg (s : Finset ι) (w : ι → ℝ) (k : ℕ)
    (h : ∀ p ∈ s, 0 ≤ w p) : 0 ≤ elem s w k := by
  apply sum_nonneg
  intro A hA
  exact prod_nonneg (fun p hp => h p ((mem_powersetCard.mp hA).1 hp))

theorem elem_insert_succ (s : Finset ι) (w : ι → ℝ) (k : ℕ) {a : ι} (ha : a ∉ s) :
    elem (insert a s) w (k+1) = elem s w (k+1) + w a * elem s w k := by
  have hfree (k : ℕ) (A : Finset ι) (hA : A ∈ s.powersetCard k) : a ∉ A :=
    fun h => ha ((mem_powersetCard.mp hA).1 h)
  have hdis : Disjoint (s.powersetCard (k+1)) ((s.powersetCard k).image (insert a)) := by
    refine disjoint_left.mpr ?_
    intro A hA hI
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hI
    exact hfree _ _ hA (mem_insert_self ..)
  have hinj : Set.InjOn (insert a : Finset ι → Finset ι) ↑(s.powersetCard k) := by
    intro A hA B hB he
    have h := congrArg (fun C : Finset ι => C.erase a) he
    simpa [erase_insert (hfree _ _ hA),erase_insert (hfree _ _ hB)] using h
  unfold elem
  rw [powersetCard_succ_insert ha,sum_union hdis,sum_image hinj,mul_sum]
  congr 1
  apply sum_congr rfl
  intro A hA
  rw [prod_insert (hfree _ _ hA)]

def trunc (s : Finset ι) (w : ι → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range k, (-1 : ℝ)^j * elem s w j

@[simp] theorem trunc_zero (s : Finset ι) (w : ι → ℝ) : trunc s w 0 = 0 := by
  simp [trunc]

@[simp] theorem trunc_one (s : Finset ι) (w : ι → ℝ) : trunc s w 1 = 1 := by
  simp [trunc]

theorem trunc_succ (s : Finset ι) (w : ι → ℝ) (k : ℕ) :
    trunc s w (k+1) = trunc s w k + (-1 : ℝ)^k * elem s w k := by
  simp [trunc,sum_range_succ]

@[simp] theorem trunc_empty_succ (w : ι → ℝ) (k : ℕ) :
    trunc ∅ w (k+1) = 1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [trunc_succ _ _ (k+1),ih,elem_empty_succ,mul_zero,add_zero]

theorem trunc_insert (s : Finset ι) (w : ι → ℝ) (k : ℕ) {a : ι} (ha : a ∉ s) :
    trunc (insert a s) w (k+1) = trunc s w (k+1) - w a * trunc s w k := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [trunc_succ _ _ (k+1),ih,elem_insert_succ _ _ _ ha]
    rw [pow_succ (-1 : ℝ) k]
    linear_combination (w a)*(trunc_succ s w k)

def avoidance (s : Finset ι) (w : ι → ℝ) : ℝ := ∏ a ∈ s, (1-w a)

theorem sign_sq (k : ℕ) : (-1 : ℝ)^k * (-1 : ℝ)^k = 1 := by
  rw [← mul_pow]
  norm_num

theorem trunc_signed_error_nonneg (s : Finset ι) (w : ι → ℝ) (k : ℕ)
    (hw : ∀ a ∈ s, 0 ≤ w a ∧ w a ≤ 1) :
    0 ≤ (-1 : ℝ)^k * (trunc s w (k+1) - avoidance s w) := by
  induction s using Finset.induction_on with
  | empty => simp [avoidance]
  | @insert a s ha ih =>
    have hwa := hw a (mem_insert_self ..)
    have hws : ∀ b ∈ s, 0 ≤ w b ∧ w b ≤ 1 := fun b hb => hw b (mem_insert_of_mem hb)
    have H : (-1 : ℝ)^k * (trunc (insert a s) w (k+1) - avoidance (insert a s) w) =
        (1-w a)*((-1 : ℝ)^k*(trunc s w (k+1)-avoidance s w)) + w a*elem s w k := by
      rw [trunc_insert _ _ _ ha,avoidance,prod_insert ha, ← avoidance]
      have hz := sign_sq k
      linear_combination (w a*elem s w k)*hz + (w a*(-1 : ℝ)^k)*(trunc_succ s w k)
    rw [H]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hwa.2) (ih hws))
      (mul_nonneg hwa.1 (elem_nonneg s w k (fun b hb => (hws b hb).1)))

def upper (s : Finset ι) (w : ι → ℝ) (k : ℕ) : ℝ :=
  trunc s w (2*k+3)

def lower (s : Finset ι) (w : ι → ℝ) (k : ℕ) : ℝ :=
  trunc s w (2*k+2)

theorem upper_lower_avoidance (s : Finset ι) (w : ι → ℝ) (k : ℕ)
    (hw : ∀ a ∈ s, 0 ≤ w a ∧ w a ≤ 1) :
    lower s w k ≤ avoidance s w ∧ avoidance s w ≤ upper s w k ∧
      upper s w k - lower s w k = elem s w (2*k+2) := by
  have he : (-1 : ℝ) ^ (2*k+2) = 1 := by
    rw [show 2*k+2 = 2*(k+1) by omega,pow_mul]
    norm_num
  have ho : (-1 : ℝ) ^ (2*k+1) = -1 := by
    rw [pow_succ,pow_mul]
    norm_num
  have h1 := trunc_signed_error_nonneg s w (2*k+2) hw
  have h2 := trunc_signed_error_nonneg s w (2*k+1) hw
  rw [he,one_mul] at h1
  rw [ho,neg_one_mul] at h2
  refine ⟨by simpa [lower] using (neg_nonneg.mp h2),by simpa [upper] using (sub_nonneg.mp h1),?_⟩
  unfold upper lower
  rw [show 2*k+3 = (2*k+2)+1 by omega,trunc_succ,he,one_mul]
  ring

/-- First two monomials in the binomial expansion, with no sign loss. -/
theorem binomial_first_two (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    x^(n+1) + ((n : ℝ)+1)*x^n*y ≤ (x+y)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := mul_le_mul_of_nonneg_right ih (add_nonneg hx hy)
    rw [← pow_succ] at hm
    have hpos : 0 ≤ ((n : ℝ)+1)*x^n*y^2 := by positivity
    simp only [Nat.cast_succ]
    simp only [pow_succ x (n+1),pow_succ x n] at hm ⊢
    nlinarith only [hm,hpos]

theorem elem_factorial_bound (s : Finset ι) (w : ι → ℝ) (n : ℕ)
    (hw : ∀ a ∈ s, 0 ≤ w a) :
    (n.factorial : ℝ)*elem s w n ≤ (∑ a ∈ s, w a)^n := by
  induction s using Finset.induction_on generalizing n with
  | empty =>
    cases n with
    | zero => simp
    | succ n => simp
  | @insert a s ha ih =>
    cases n with
    | zero => simp
    | succ n =>
      have hws : ∀ b ∈ s, 0 ≤ w b := fun b hb => hw b (mem_insert_of_mem hb)
      have hwa := hw a (mem_insert_self ..)
      have h1 := ih (n+1) hws
      have h2 := mul_le_mul_of_nonneg_left (ih n hws) (show 0 ≤ ((n : ℝ)+1)*w a by positivity)
      have h3 := binomial_first_two (∑ b ∈ s, w b) (w a) (sum_nonneg hws) hwa n
      rw [elem_insert_succ _ _ _ ha,sum_insert ha,add_comm (w a)]
      have hf : ((n+1).factorial : ℝ) = ((n : ℝ)+1)*(n.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        rfl
      rw [hf] at h1 ⊢
      nlinarith only [h1,h2,h3]

end GreavesBracket
#print axioms GreavesBracket.upper_lower_avoidance
#print axioms GreavesBracket.elem_factorial_bound
