import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! Quantitative negligible repeated-coordinate terms when at least
one colliding coordinate is a free background atom. -/

open Set Finset Filter Real
open scoped BigOperators Topology

namespace GreavesMertens

/-- At fixed old coordinates a forbidden new coordinate can lie in
the image of at most |I| old positions. This counts the old tuple's
variation weight, not a presumed bounded kernel density. -/
theorem unmarked_collision_mass_le {A P I : Type*} [DecidableEq P]
    (S : Finset A) (Q : Finset P) (J : Finset I) (old : A → ℝ) (w : P → ℝ) (x : A → I → P)
    {ε : ℝ} (hε : 0 ≤ ε) (h₀ : ∀ a ∈ S, 0 ≤ old a) (hw : ∀ p ∈ Q, w p ≤ ε) :
    (∑ a ∈ S, old a * ∑ p ∈ (Q ∩ J.image (x a)), w p) ≤
      ((J.card : ℝ)*ε) * ∑ a ∈ S, old a := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a ha
  rw [mul_comm ((J.card : ℝ)*ε)]
  apply mul_le_mul_of_nonneg_left _ (h₀ a ha)
  let B := (Q ∩ J.image (x a))
  have hsub : B ⊆ J.image (x a) := Finset.inter_subset_right
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  calc
    _ ≤ ∑ p ∈ B, ε := Finset.sum_le_sum fun p hp => hw p (Finset.mem_inter.mp hp).1
    _ = (B.card : ℝ)*ε := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (show (B.card:ℝ) ≤ (J.card:ℝ) by exact_mod_cast hcard) hε

/-- If absent atom weights vanish uniformly and the retained tuple's
total variation stays bounded, all such coincidences vanish. -/
theorem unmarked_collision_mass_tendsto_zero {A P I ι : Type*} [DecidableEq P] {F : Filter ι}
    (S : ι → Finset A) (Q : ι → Finset P) (J : Finset I)
    (old : ι → A → ℝ) (w : ι → P → ℝ) (x : ι → A → I → P) (ε : ι → ℝ)
    {C : ℝ} (_hC : 0 ≤ C) (hε : Tendsto ε F (𝓝 0))
    (hvalid : ∀ᶠ j in F, 0 ≤ ε j ∧ (∀ a ∈ S j, 0 ≤ old j a) ∧
      (∀ p ∈ Q j, 0 ≤ w j p ∧ w j p ≤ ε j) ∧ (∑ a ∈ S j, old j a) ≤ C) :
    Tendsto (fun j => ∑ a ∈ S j, old j a *
      ∑ p ∈ (Q j ∩ J.image (x j a)), w j p) F (𝓝 0) := by
  classical
  have hbound : Tendsto (fun j => ((J.card : ℝ)*ε j)*C) F (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (hε.const_mul (J.card:ℝ)).mul_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
  · filter_upwards [hvalid] with j hj
    exact Finset.sum_nonneg fun a ha => mul_nonneg (hj.2.1 a ha)
      (Finset.sum_nonneg fun p hp => (hj.2.2.1 p (Finset.mem_inter.mp hp).1).1)
  · filter_upwards [hvalid] with j hj
    exact (unmarked_collision_mass_le (S j) (Q j) J (old j) (w j) (x j) hj.1 hj.2.1
      (fun p hp => (hj.2.2.1 p hp).2)).trans
      (mul_le_mul_of_nonneg_left hj.2.2.2 (mul_nonneg (Nat.cast_nonneg _) hj.1))

#print axioms unmarked_collision_mass_le
#print axioms unmarked_collision_mass_tendsto_zero
end GreavesMertens
