import GreavesClassSelection

/-! The interval partition supplies the common sum of the class scales.
No hypothesis about the proportion of retained rows is made. -/
noncomputable section
namespace GreavesFinite
open Finset
open scoped BigOperators

theorem r05Classes_nodup (beta U : ℕ) (t : Bool) :
    (r05Classes beta U t).Nodup := by
  cases t
  · simp [r05Classes]
  · exact List.filter_sublist.nodup List.nodup_range

theorem actualClassM_one_le (beta tau U X Y : ℕ) (t : Bool) :
    ∑ u ∈ (r05Classes beta U t).toFinset, actualClassM beta tau U X Y t u 1 ≤ X := by
  have hp := (r05_original_interval_perm beta tau U X Y).length_eq
  simp only [intervalCombined,List.length_append,List.length_flatMap,List.map_cons,
    List.map_nil,List.length_map,List.sum_cons,List.sum_nil,add_zero,translatedInterval_length] at hp
  rw [List.sum_toFinset _ (r05Classes_nodup beta U t)]
  unfold actualClassM
  simp only [interval_divisorCount_one]
  cases t <;> omega

theorem actual_classScale_sum_bound (beta tau U X Y : ℕ) (t : Bool) (V C ε : ℝ)
    (hV : 0 ≤ V) (hHalf : C*ε ≤ 1/2)
    (hOne : ∀ u ∈ r05Classes beta U t, |(actualClassM beta tau U X Y t u 1 : ℝ) -
        classScale X u V| ≤ C*ε*classScale X u V) :
    ∑ u ∈ (r05Classes beta U t).toFinset, classScale X u V ≤ 2*(X : ℝ) := by
  have hsum : ∑ u ∈ (r05Classes beta U t).toFinset, (actualClassM beta tau U X Y t u 1 : ℝ) ≤
      (X : ℝ) := by exact_mod_cast actualClassM_one_le beta tau U X Y t
  calc
    _ ≤ ∑ u ∈ (r05Classes beta U t).toFinset, 2*(actualClassM beta tau U X Y t u 1 : ℝ) := by
      apply sum_le_sum
      intro u hu
      have hT : 0 ≤ classScale X u V := by unfold classScale; positivity
      have hh := (abs_le.mp (hOne u (List.mem_toFinset.mp hu))).1
      have hHalf' := mul_le_mul_of_nonneg_right hHalf hT
      linarith
    _ = 2 * (∑ u ∈ (r05Classes beta U t).toFinset, (actualClassM beta tau U X Y t u 1 : ℝ)) := by
      rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by norm_num)

end GreavesFinite
#print axioms GreavesFinite.actualClassM_one_le
#print axioms GreavesFinite.actual_classScale_sum_bound
