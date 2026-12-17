import GreavesGuardMobius
import GreavesSquarefullTail
import GreavesPowerStateCutoff

/-! Integer Möbius inversion on the downset h(t) ≤ D².  One deleted state
contributes exactly one unit to each of its preserved divisibility moments,
irrespective of its size. -/
noncomputable section
open Finset
open scoped BigOperators ArithmeticFunction.Moebius
namespace GreavesPowerState

def collapsedColumn (D b t : ℕ) : ℝ :=
  ∑ a ∈ b.divisors.filter (fun a => h a ≤ D^2), if t ∣ a then (μ (a/t):ℝ) else 0

theorem collapsedColumn_abs_le (D b t : ℕ) :
    |collapsedColumn D b t| ≤ (b.divisors.card:ℝ) := by
  unfold collapsedColumn
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (1:ℝ) ?_).trans ?_
  · intro i hi
    split_ifs
    · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := i / t)
    · simp
  · rw [nsmul_eq_mul,mul_one]
    exact_mod_cast Finset.card_filter_le _ _

theorem collapsedColumn_zero {D b t : ℕ} (ht : D^2 < h t) :
    collapsedColumn D b t = 0 := by
  apply Finset.sum_eq_zero
  intro a ha
  obtain ⟨ha,hcap⟩ := mem_filter.mp ha
  have ha0 := ne_zero_of_dvd_ne_zero (Nat.mem_divisors.mp ha).2 (Nat.mem_divisors.mp ha).1
  apply ite_eq_right
  intro hta
  have ht0 : t ≠ 0 := ne_zero_of_dvd_ne_zero ha0 hta
  have := Nat.le_of_dvd (h_pos ha0) ((h_dvd_h_iff ht0 ha0).mpr hta)
  omega

theorem collapsedColumn_moment {D b u q : ℕ} (hq : q ≠ 0) (hb : b ∣ q) (hu : h u ≤ D^2) :
    (∑ t ∈ q.divisors.filter (fun t => u ∣ t), collapsedColumn D b t) =
      if u ∣ b then 1 else 0 := by
  unfold collapsedColumn
  rw [Finset.sum_comm]
  have hb0 := ne_zero_of_dvd_ne_zero hq hb
  have inner (a : ℕ) (ha : a ∈ b.divisors.filter (fun a => h a ≤ D^2)) :
      (∑ t ∈ q.divisors.filter (fun t => u ∣ t), if t ∣ a then (μ (a/t):ℝ) else 0) =
        if a = u then (1:ℝ) else 0 := by
    have hac := (mem_filter.mp ha).1
    have haq := dvd_trans (Nat.mem_divisors.mp hac).1 hb
    have ha0 := ne_zero_of_dvd_ne_zero (Nat.mem_divisors.mp hac).2 (Nat.mem_divisors.mp hac).1
    have hsub : a.divisors ⊆ q.divisors := by
      intro t ht
      exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp ht).1 haq,hq⟩
    rw [Finset.sum_filter]
    have hsubsum :
        (∑ t ∈ a.divisors, if u ∣ t then if t ∣ a then (μ (a/t):ℝ) else 0 else 0) =
        ∑ t ∈ q.divisors, if u ∣ t then if t ∣ a then (μ (a/t):ℝ) else 0 else 0 := by
      apply Finset.sum_subset hsub
      intro t ht hnot
      have hd : ¬t ∣ a := fun h => hnot (Nat.mem_divisors.mpr ⟨h,ha0⟩)
      simp [hd]
    rw [← hsubsum]
    have simpinner :
        (∑ t ∈ a.divisors, if u ∣ t then if t ∣ a then (μ (a/t):ℝ) else 0 else 0) =
        ∑ t ∈ a.divisors, if u ∣ t then (μ (a/t):ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [ite_eq_left (Nat.mem_divisors.mp ht).1]
    rw [simpinner]
    exact_mod_cast GreavesGuard.mobius_divisor_indicator u a (Nat.pos_of_ne_zero ha0)
  rw [Finset.sum_congr rfl inner,Finset.sum_ite_eq']
  simp [Nat.mem_divisors,hb0,hu]

#print axioms collapsedColumn_abs_le
#print axioms collapsedColumn_zero
#print axioms collapsedColumn_moment
end GreavesPowerState
