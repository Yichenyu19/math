import IndexedHistory

noncomputable section
open Set
open scoped ENNReal
namespace FX014.Indexed
open FX013 FX014.IndexedDelete

def neighbors (p : Sites) (N : ℕ) (h : ℝ) (i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun k => i < k ∧ (p k).1-(p i).1 < h

theorem edges_eq_pair_sum (p : Sites) (N : ℕ) (e j h : ℝ) (z : Phase) :
    ((edges (Finset.range N) (hitSet p N e j z) (fun i => (p i).1) h).card : ℝ≥0∞) =
      ∑ i ∈ Finset.range N, ∑ k ∈ neighbors p N h i,
        (pairEvent p e j i k).indicator (fun _ => (1 : ℝ≥0∞)) z := by
  classical
  rw [card_edges_eq_sum, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  rw [neighbors, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k hk
  let H := shortNext (hitSet p N e j z) (fun a => (p a).1) h (i,k)
  by_cases hc : i < k ∧ (p k).1-(p i).1 < h
  · rw [if_pos hc]
    have eqv := shortNext_iff p N e j h i k hc.1 (Finset.mem_range.mp hk) z
    by_cases hz : z ∈ pairEvent p e j i k
    · have hp : H := eqv.mpr ⟨hz,hc.2⟩
      change (if H then (1:ℝ≥0∞) else 0) = _
      rw [if_pos hp, Set.indicator_of_mem hz]
    · have hp : ¬ H := fun h => hz (eqv.mp h).1
      change (if H then (1:ℝ≥0∞) else 0) = _
      rw [if_neg hp, Set.indicator_of_notMem hz]
  · rw [if_neg hc]
    have hp : ¬ H := fun hh => hc ⟨hh.2.2.1, hh.2.2.2.1⟩
    change (if H then (1:ℝ≥0∞) else 0) = _
    rw [if_neg hp]

#print axioms edges_eq_pair_sum
end FX014.Indexed
