import IndexedHistory
import Support

noncomputable section
open Set MeasureTheory FX013 FX013.Cross FX014.History
open scoped ENNReal
namespace FX014.Indexed

theorem mem_active_word_iff (p : Sites) (N : ℕ) (e j : ℝ) (z : Phase) :
    z ∈ active e j (word p 0 N) ↔ (hitSet p N e j z).Nonempty := by
  simpa only [state, word, incoming, List.map_nil, run, Nat.zero_add, Nat.zero_le,
    true_and, Finset.Nonempty, mem_hitSet] using active_word p e j 0 N z

theorem hitSet_eq_empty_of_notMem_active (p : Sites) (N : ℕ) (e j : ℝ)
    (z : Phase) (hz : z ∉ active e j (word p 0 N)) :
    hitSet p N e j z = ∅ := by
  exact Finset.not_nonempty_iff_eq_empty.mp (fun hn =>
    hz ((mem_active_word_iff p N e j z).mpr hn))

theorem siteCount_append (xs ys : List Action) :
    siteCount (xs ++ ys) = siteCount xs + siteCount ys := by
  induction xs with
  | nil => simp [siteCount]
  | cons a xs ih => cases a <;> simp [siteCount, ih]; omega

theorem siteCount_word (p : Sites) (l N : ℕ) : siteCount (word p l N) = N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [word, siteCount_append, ih]; rfl

theorem inside_append (D : ℝ) (xs ys : List Action) :
    Support.inside D (xs ++ ys) ↔ Support.inside D xs ∧ Support.inside D ys := by
  induction xs with
  | nil => simp [Support.inside]
  | cons a xs ih =>
    cases a <;> simp [Support.inside, ih, and_assoc]

theorem inside_word (p : Sites) (N : ℕ) (D : ℝ)
    (hx : ∀ i < N, (p i).1 ≤ (p (i+1)).1)
    (hy : ∀ i < N, (p i).2 ∈ Set.Icc 0 D) :
    Support.inside D (word p 0 N) := by
  induction N with
  | zero => trivial
  | succ N ih =>
    rw [word, inside_append, Nat.zero_add]
    exact ⟨ih (fun i hi => hx i (Nat.lt_succ_of_lt hi))
      (fun i hi => hy i (Nat.lt_succ_of_lt hi)),
      ⟨hy N (Nat.lt_succ_self N),
        sub_nonneg.mpr (hx N (Nat.lt_succ_self N)), trivial⟩⟩

theorem support_area (p : Sites) (N : ℕ) (D e j : ℝ) (he : 0 ≤ e) (hj : 0 ≤ j)
    (hx : ∀ i < N, (p i).1 ≤ (p (i+1)).1)
    (hy : ∀ i < N, (p i).2 ∈ Set.Icc 0 D)
    (htravel : (p N).1 - (p 0).1 ≤ D) :
    phaseMeasure (active e j (word p 0 N)) ≤ ENNReal.ofReal (2*D+2*e+2*(N:ℝ)*e*j) := by
  have hT : travel (word p 0 N) ≤ D := by simpa only [word_travel, Nat.zero_add] using htravel
  have bound := Support.support_area D e j hj (word p 0 N) (inside_word p N D hx hy) hT
  rw [siteCount_word] at bound
  have hD : 0 ≤ D := (Support.travel_nonneg (word p 0 N) D (inside_word p N D hx hy)).trans hT
  have hDe : 0 ≤ 2*D+2*e := by positivity
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*e), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← ENNReal.ofReal_add hDe (by positivity)]
    at bound
  convert bound using 2; ring

#print axioms mem_active_word_iff
#print axioms hitSet_eq_empty_of_notMem_active
#print axioms support_area
end FX014.Indexed
