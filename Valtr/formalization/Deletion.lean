import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/- Delete both endpoints of every short edge of a finite ordered hit list.
The indexing map need only be monotone on the occupied range; repeated
abscissas are allowed here. -/
noncomputable section
open Finset
namespace FX014.Delete

def bad (N : ℕ) (x : ℕ → ℝ) (h : ℝ) : Finset ℕ :=
  (range (N-1)).filter (fun i => x (i+1) - x i < h)

def removed (B : Finset ℕ) : Finset ℕ := B ∪ B.image Nat.succ
def kept (N : ℕ) (x : ℕ → ℝ) (h : ℝ) : Finset ℕ :=
  range N \ removed (bad N x h)

theorem card_removed (B : Finset ℕ) : (removed B).card ≤ 2 * B.card := by
  exact (card_union_le _ _).trans (by have H := card_image_le (s := B) (f := Nat.succ); omega)

theorem count (N : ℕ) (x : ℕ → ℝ) (h : ℝ) :
    N ≤ (kept N x h).card + 2 * (bad N x h).card := by
  let B := bad N x h
  have H := card_sdiff_add_card_inter (range N) (removed B)
  have H' : ((range N) ∩ removed B).card ≤ (removed B).card :=
    card_le_card inter_subset_right
  have H'' := card_removed B
  change N ≤ ((range N) \ removed B).card + 2 * B.card
  rw [card_range] at H
  omega

theorem separated (N : ℕ) (x : ℕ → ℝ) (h : ℝ)
    (hx : ∀ i k : ℕ, i ≤ k → k < N → x i ≤ x k)
    {i k : ℕ} (hi : i ∈ kept N x h) (hk : k ∈ kept N x h) (hik : i < k) :
    h ≤ x k - x i := by
  have him := mem_sdiff.mp hi
  have hkm := mem_sdiff.mp hk
  have hkn := mem_range.mp hkm.1
  have hle : i+1 ≤ k := by omega
  have hxx := hx (i+1) k hle hkn
  by_contra! hc
  have hb : i ∈ bad N x h := mem_filter.mpr ⟨mem_range.mpr (by omega), by linarith⟩
  exact him.2 (mem_union_left _ hb)

theorem no_incident_short (N : ℕ) (x : ℕ → ℝ) (h : ℝ)
    {i u : ℕ} (hi : i ∈ kept N x h) (hu : u ∈ bad N x h) :
    i ≠ u ∧ i ≠ u+1 := by
  have hn := (mem_sdiff.mp hi).2
  constructor
  · rintro rfl
    exact hn (mem_union_left _ hu)
  · rintro rfl
    exact hn (mem_union_right _ (mem_image.mpr ⟨u, hu, rfl⟩))

#print axioms count
#print axioms separated
#print axioms no_incident_short
end FX014.Delete
