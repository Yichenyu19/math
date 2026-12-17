import GreavesPowerStateSupport

/-! Exact algebra of mixing the squarefull state with a
conditionally squarefree packet. The small-prime change from
1/(p+1) is cancelled by the true p²-hit contribution. -/

open Finset
open scoped BigOperators

namespace GreavesPowerState

noncomputable def conditionalTheta (D p : ℕ) : ℝ :=
  if p ≤ Nat.sqrt D then 1/((p:ℝ)+1) else 1/(p:ℝ)

theorem theta_times_missing_square_factor (D : ℕ) (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime) :
    (∏ p ∈ R, conditionalTheta D p) *
      (∏ p ∈ R.filter (fun p => p ≤ Nat.sqrt D), (1+1/(p:ℝ))) =
      ∏ p ∈ R, 1/(p:ℝ) := by
  rw [Finset.prod_filter,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (hR p hp).pos
  unfold conditionalTheta
  split_ifs
  · field_simp
  · ring

section finite
variable {A : Type*}

theorem expand_conditional_square_hits (S : Finset A) (w : A → ℝ) (good : A → Prop)
    (hit : A → ℕ → Prop) [DecidablePred good] [∀ a p, Decidable (hit a p)]
    (R₀ : Finset ℕ) :
    (∑ a ∈ S, if good a then w a * ∏ p ∈ R₀, (1 + if hit a p then (p:ℝ) else 0) else 0) =
      ∑ T ∈ R₀.powerset, (∏ p ∈ T, (p:ℝ)) *
        ∑ a ∈ S, if good a ∧ ∀ p ∈ T, hit a p then w a else 0 := by
  classical
  have hP (a : A) (T : Finset ℕ) :
      (∏ p ∈ T, if hit a p then (p:ℝ) else 0) =
        if ∀ p ∈ T, hit a p then ∏ p ∈ T, (p:ℝ) else 0 := by
    by_cases hh : ∀ p ∈ T, hit a p
    · rw [if_pos hh]
      exact Finset.prod_congr rfl fun p hp => if_pos (hh p hp)
    · rw [if_neg hh]
      push Not at hh
      obtain ⟨p,hp,hh⟩ := hh
      exact Finset.prod_eq_zero hp (if_neg hh)
  simp_rw [Finset.prod_one_add,hP]
  have hS (a : A) :
      (if good a then w a * ∑ T ∈ R₀.powerset, (if ∀ p ∈ T, hit a p then ∏ p ∈ T, (p:ℝ) else 0) else 0) =
        ∑ T ∈ R₀.powerset, (∏ p ∈ T, (p:ℝ)) * (if good a ∧ ∀ p ∈ T, hit a p then w a else 0) := by
    by_cases ha : good a
    · simp only [if_pos ha,true_and,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      by_cases ht : ∀ p ∈ T, hit a p
      · rw [if_pos ht,if_pos ⟨ha,ht⟩]
        ring
      · rw [if_neg ht,if_neg (show ¬(good a ∧ ∀ p ∈ T, hit a p) from fun h => ht h.2),mul_zero,mul_zero]
    · simp [ha]
  simp_rw [hS]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

/-- The finite moment input uses exactly the squarefull tests indexed
by subsets of the small part of the squarefree factor. -/
theorem mixed_squarefull_squarefree_moment (D s : ℕ) (hS : s ≠ 0)
    (S : Finset A) (w : A → ℝ) (good : A → Prop)
    (hit : A → ℕ → Prop) [DecidablePred good] [∀ a p, Decidable (hit a p)]
    (R : Finset ℕ) (hR : ∀ p ∈ R, p.Prime)
    (mom : ∀ T ⊆ R.filter (fun p => p ≤ Nat.sqrt D),
      (∑ a ∈ S, if good a ∧ ∀ p ∈ T, hit a p then w a else 0) =
        1/((s:ℝ)*∏ p ∈ T, (p:ℝ)^2)) :
    (∏ p ∈ R, conditionalTheta D p) *
      (∑ a ∈ S, if good a then w a * ∏ p ∈ R.filter (fun p => p ≤ Nat.sqrt D),
        (1 + if hit a p then (p:ℝ) else 0) else 0) =
      1/((s:ℝ)*∏ p ∈ R, (p:ℝ)) := by
  classical
  let R₀ := R.filter (fun p => p ≤ Nat.sqrt D)
  have hsub : R₀ ⊆ R := Finset.filter_subset _ _
  rw [expand_conditional_square_hits]
  have hterm (T : Finset ℕ) (hT : T ∈ R₀.powerset) :
      (∏ p ∈ T, (p:ℝ)) * (∑ a ∈ S, if good a ∧ ∀ p ∈ T, hit a p then w a else 0) =
      (1/(s:ℝ)) * ∏ p ∈ T, (1/(p:ℝ)) := by
    rw [mom T (Finset.mem_powerset.mp hT)]
    simp only [pow_two,Finset.prod_mul_distrib,one_div,Finset.prod_inv_distrib]
    have hP : (∏ p ∈ T, (p:ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp => by
        exact_mod_cast (hR p (hsub ((Finset.mem_powerset.mp hT) hp))).ne_zero
    have hS' : (s:ℝ) ≠ 0 := by exact_mod_cast hS
    field_simp [hP,hS']
  rw [Finset.sum_congr rfl hterm,← Finset.mul_sum,← Finset.prod_one_add]
  rw [← mul_left_comm (1/(s:ℝ)),theta_times_missing_square_factor D R hR]
  simp only [one_div,Finset.prod_inv_distrib,mul_inv_rev,mul_comm]

end finite

#print axioms theta_times_missing_square_factor
#print axioms expand_conditional_square_hits
#print axioms mixed_squarefull_squarefree_moment
end GreavesPowerState
