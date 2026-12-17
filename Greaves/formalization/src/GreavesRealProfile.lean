import GreavesRealPowerset
open scoped BigOperators

namespace GreavesRealTail
variable {α : Type*} [DecidableEq α]

/-- Ordered cuts obtained from the estimates on the actual finite family. -/
theorem profile_of_sorted_filters
    (a b x : α → ℝ) (K₀ K₁ : ℝ)
    (ps : List α) (hnd : ps.Nodup)
    (horder : ps.Pairwise (fun p q => x p < x q)) (ha : ∀ p, 0 ≤ a p)
    (hpre : ∀ p ∈ ps.toFinset,
      (∑ q ∈ ps.toFinset.filter (fun q => x q ≤ x p), a q) ≤ K₀*x p)
    (hpost : ∀ p ∈ ps.toFinset,
      (∏ q ∈ ps.toFinset.filter (fun q => x p < x q), (1 + b q)) ≤ K₁/(x p)^2) :
    profile a b x K₀ K₁ 0 ps := by
  apply profile_of_cuts
  intro pre p post heq
  have hpair : (pre ++ p :: post).Pairwise (fun p q => x p < x q) := heq ▸ horder
  obtain ⟨_, hright, hcross⟩ := List.pairwise_append.mp hpair
  have hleft : ∀ q ∈ pre, x q < x p := fun q hq => hcross q hq p (by simp)
  have hright' := (List.pairwise_cons.mp hright).1
  have hnd' : (pre ++ p :: post).Nodup := heq ▸ hnd
  have hprep : pre.Nodup := (List.nodup_append.mp hnd').1
  have hpostp : post.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).2
  have hp : p ∈ ps.toFinset := by simp [heq]
  have hleftSet : pre.toFinset ⊆ ps.toFinset.filter (fun q => x q ≤ x p) := by
    intro q hq
    have hm := List.mem_toFinset.mp hq
    exact Finset.mem_filter.mpr ⟨by simp [heq, hm], (hleft q hm).le⟩
  have hrightSet : post.toFinset = ps.toFinset.filter (fun q => x p < x q) := by
    ext q
    constructor
    · intro hq
      have hm := List.mem_toFinset.mp hq
      exact Finset.mem_filter.mpr ⟨by simp [heq, hm], hright' q hm⟩
    · intro hq
      obtain ⟨hm, hx⟩ := Finset.mem_filter.mp hq
      have hm' := List.mem_toFinset.mp hm
      rw [heq, List.mem_append, List.mem_cons] at hm'
      rcases hm' with ha | rfl | hb
      · exact ((hleft q ha).asymm hx).elim
      · exact ((lt_irrefl _) hx).elim
      · exact List.mem_toFinset.mpr hb
  constructor
  · rw [← List.sum_toFinset a hprep]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hleftSet fun q _ _ => ha q).trans (hpre p hp)
  · rw [← List.prod_toFinset _ hpostp, hrightSet]
    exact hpost p hp

#print axioms profile_of_sorted_filters
end GreavesRealTail
