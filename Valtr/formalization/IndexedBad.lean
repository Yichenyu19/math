import IndexedCostIdentity
import Glue

noncomputable section
open Set MeasureTheory Finset
open scoped ENNReal
namespace FX014.Indexed
open FX013 FX013.Cross FX014.History

def shortCost (p : Sites) (N : ℕ) (e j h : ℝ) (z : Phase) : ℝ≥0∞ :=
  ((IndexedDelete.edges (range N) (hitSet p N e j z) (fun i => (p i).1) h).card : ℝ≥0∞)

theorem pairEvent_measurable (p : Sites) (e j : ℝ) (i k : ℕ) :
    MeasurableSet (pairEvent p e j i k) := by
  exact (run_mp ((word p 0 i).map (ev e j))).measurable (consecutive_meas _ _ _ _ _)

theorem shortCost_measurable (p : Sites) (N : ℕ) (e j h : ℝ) :
    Measurable (shortCost p N e j h) := by
  unfold shortCost
  simp_rw [edges_eq_pair_sum]
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun k _ =>
    measurable_const.indicator (pairEvent_measurable p e j i k)

theorem shortCost_integral (p : Sites) (N : ℕ) (e j h : ℝ)
    (he : 0 ≤ e) (heu : e ≤ 1/8) (hj : 0 ≤ j) (hh : 1 ≤ h)
    (hx : ∀ i<N, ∀ k<N, i<k → (p i).1<(p k).1)
    (sep : ∀ i<N, ∀ k<N, i≠k →
      1≤((p i).1-(p k).1)^2+((p i).2-(p k).2)^2) :
    (∫⁻ z, shortCost p N e j h z ∂phaseMeasure) ≤ ENNReal.ofReal (432*(N:ℝ)*e^2*h) := by
  classical
  let S := neighbors p N h
  have data {i k : ℕ} (hk : k ∈ S i) : k < N ∧ i < k ∧ (p k).1 - (p i).1 < h := by
    simpa [S, neighbors, and_assoc] using hk
  have tt {i k : ℕ} (hk : k ∈ S i) :
      travel (middle p i k) = (p k).1 - (p i).1 := middle_travel p i k (data hk).2.1
  have w := Glue.all_short_pair_integral (range N) S (fun i => (p i).2) (fun _ k => (p k).2)
    (fun i _ => (word p 0 i).map (ev e j)) (middle p) e j h he heu hj hh
    (by
      intro i hi k hk
      rw [tt hk]
      exact ⟨sub_pos.mpr (hx i (mem_range.mp hi) k (data hk).1 (data hk).2.1), (data hk).2.2⟩)
    (by
      intro i hi k hk
      rw [tt hk]
      exact sep k (data hk).1 i (mem_range.mp hi) (Nat.ne_of_gt (data hk).2.1))
    (by
      intro i hi k hk l hl hkl
      rw [tt hk, tt hl, sub_sub_sub_cancel_right]
      exact sep k (data hk).1 l (data hl).1 hkl)
  unfold shortCost
  simp_rw [edges_eq_pair_sum]
  simpa only [card_range] using w

#print axioms shortCost_measurable
#print axioms shortCost_integral
end FX014.Indexed
