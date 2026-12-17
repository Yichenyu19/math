import GreavesRealPowerset

open scoped BigOperators

namespace GreavesRealTail

variable {α : Type*} [DecidableEq α]

theorem filter_powerset_supersets (T A : Finset α) (hA : A ⊆ T) :
    T.powerset.filter (fun B => A ⊆ B) =
      ((T \ A).powerset.image fun J => A ∪ J) := by
  ext B
  constructor
  · intro hB
    rcases Finset.mem_filter.mp hB with ⟨hBT, hAB⟩
    exact Finset.mem_image.mpr ⟨B \ A, Finset.mem_powerset.mpr
      (fun q hq => Finset.mem_sdiff.mpr ⟨(Finset.mem_powerset.mp hBT) (Finset.mem_sdiff.mp hq).1, (Finset.mem_sdiff.mp hq).2⟩),
      Finset.union_sdiff_of_subset hAB⟩
  · intro hB
    rcases Finset.mem_image.mp hB with ⟨J,hJ,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset hA ((Finset.mem_powerset.mp hJ).trans Finset.sdiff_subset)),
      Finset.subset_union_left⟩

theorem sum_packet_triangle (T : Finset α) (g : Finset α → Finset α → ℝ) :
    (∑ B ∈ T.powerset, ∑ A ∈ B.powerset, g A B) =
      ∑ A ∈ T.powerset, ∑ J ∈ (T \ A).powerset, g A (A ∪ J) := by
  classical
  calc
    _ = ∑ B ∈ T.powerset, ∑ A ∈ T.powerset, if A ⊆ B then g A B else 0 := by
      apply Finset.sum_congr rfl
      intro B hB
      rw [← Finset.sum_filter]
      congr 1
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun hAB => ⟨hAB.trans (Finset.mem_powerset.mp hB), hAB⟩, And.right⟩
    _ = ∑ A ∈ T.powerset, ∑ B ∈ T.powerset, if A ⊆ B then g A B else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A hA
      rw [← Finset.sum_filter, filter_powerset_supersets T A (Finset.mem_powerset.mp hA)]
      apply Finset.sum_image
      intro J hJ K hK heq
      have hj := (Finset.subset_sdiff.mp (Finset.mem_powerset.mp hJ)).2.symm
      have hk := (Finset.subset_sdiff.mp (Finset.mem_powerset.mp hK)).2.symm
      have hap := congrArg (fun u : Finset α => u \ A) heq
      simpa only [Finset.union_sdiff_cancel_left hj, Finset.union_sdiff_cancel_left hk] using hap

def subPacketCoeff (F : Finset α → ℝ) (B : Finset α) : ℝ :=
  ∑ A ∈ B.powerset, (-1 : ℝ)^(B.card-A.card)*F A

def totalSize (x : α → ℝ) (B : Finset α) : ℝ := ∑ p ∈ B, x p

theorem sum_coeff_with_test (F : Finset α → ℝ) (x : α → ℝ)
    (ψ : ℝ → ℝ) (T : Finset α) :
    (∑ B ∈ T.powerset, ψ (totalSize x B) * subPacketCoeff F B) =
    ∑ A ∈ T.powerset, F A * finDiff x ψ (T \ A) (totalSize x A) := by
  classical
  calc
    _ = ∑ B ∈ T.powerset, ∑ A ∈ B.powerset,
      ψ (totalSize x B) * ((-1 : ℝ)^(B.card-A.card)*F A) := by
      simp only [subPacketCoeff, Finset.mul_sum]
    _ = ∑ A ∈ T.powerset, ∑ J ∈ (T \ A).powerset,
      ψ (totalSize x (A ∪ J)) * ((-1 : ℝ)^((A ∪ J).card-A.card)*F A) :=
      sum_packet_triangle _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro A hA
      simp only [finDiff, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J hJ
      have hj := (Finset.subset_sdiff.mp (Finset.mem_powerset.mp hJ)).2.symm
      have hc : (A ∪ J).card-A.card = J.card := by
        rw [Finset.card_union_of_disjoint hj]
        omega
      simp only [totalSize, Finset.sum_union hj, hc]
      ring

theorem alternating_powerset (S : Finset α) :
    (∑ Q ∈ S.powerset, (-1 : ℝ)^Q.card) = if S = ∅ then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.sum_powerset_insert hp, ← Finset.sum_add_distrib]
    rw [ite_eq_right (Finset.insert_nonempty p S).ne_empty]
    apply Finset.sum_eq_zero
    intro Q hQ
    have hpq : p ∉ Q := fun h => hp (Finset.mem_powerset.mp hQ h)
    rw [Finset.card_insert_of_notMem hpq, pow_succ]
    ring

theorem sum_coeff_mobius (F : Finset α → ℝ) (T : Finset α) :
    (∑ B ∈ T.powerset, subPacketCoeff F B) = F T := by
  classical
  have h := sum_coeff_with_test F (fun _ => (0:ℝ)) (fun _ => (1:ℝ)) T
  simp only [one_mul, finDiff, mul_one, alternating_powerset] at h
  rw [h]
  rw [Finset.sum_eq_single T]
  · simp
  · intro B hB hBT
    have hs : T \ B ≠ ∅ := fun he =>
      hBT (Finset.Subset.antisymm (Finset.mem_powerset.mp hB)
        (Finset.sdiff_eq_empty_iff_subset.mp he))
    rw [ite_eq_right hs, mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_powerset.mpr Finset.Subset.rfl)).elim

/-- Compact truncation and the alternating expansion for level ≤ 1. -/
theorem level_mobius_real_difference
    (F : Finset α → ℝ) (x : α → ℝ)
    (ψ : ℝ → ℝ) (T : Finset α)
    (hψ : ∀ x ≤ (1:ℝ), ψ x = 1)
    (hlevel : ∀ B ⊆ T, 1 < totalSize x B → subPacketCoeff F B = 0) :
    F T = ∑ A ∈ T.powerset, F A * finDiff x ψ (T \ A) (totalSize x A) := by
  rw [← sum_coeff_with_test]
  rw [← sum_coeff_mobius F T]
  apply Finset.sum_congr rfl
  intro B hB
  by_cases hs : totalSize x B ≤ 1
  · rw [hψ _ hs, one_mul]
  · rw [hlevel _ (Finset.mem_powerset.mp hB) (lt_of_not_ge hs), mul_zero]

#print axioms sum_packet_triangle
#print axioms sum_coeff_mobius
#print axioms level_mobius_real_difference

end GreavesRealTail
