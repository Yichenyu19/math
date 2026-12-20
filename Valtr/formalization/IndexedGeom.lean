import IndexedHistory
import Exposure
noncomputable section
open Set FX013 FX013.Cross FX014.Exposure FX014.History FX014.Indexed
namespace FX014.IndexedGeom

theorem forward_append (a b : List Action) (ha : forward a) (hb : forward b) :
    forward (a++b) := by
  induction a with
  | nil => exact hb
  | cons x xs ih =>
    cases x with
    | site _ => exact ih ha
    | flight _ => exact ⟨ha.1,ih ha.2⟩

theorem forward_word (p : Sites) (N l d : ℕ)
    (hx : ∀ a < N, (p a).1 ≤ (p (a+1)).1) (hl : l+d ≤ N) :
    forward (word p l d) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    rw [word]
    apply forward_append (word p l d) (edge p (l+d)) (ih (by omega))
    exact ⟨sub_nonneg.mpr (hx (l+d) (by omega)),trivial⟩

theorem physical_word (p : Sites) (N : ℕ) (e j : ℝ)
    (hx : ∀ a < N, (p a).1 ≤ (p (a+1)).1) (z : Phase)
    (i : ℕ) (hi : i ∈ hitSet p N e j z) (k : ℕ) (hk : k ∈ hitSet p N e j z)
    (hik : i<k) :
    ∃ xs : List Action, forward xs ∧ travel xs = (p k).1-(p i).1 ∧
       run (xs.map (ev e j)) ((state p e j i z).1,(state p e j i z).2+j) =
         ((state p e j k z).1,(state p e j k z).2) := by
  obtain ⟨hiN,hiR⟩ := (mem_hitSet ..).mp hi
  have hkN := ((mem_hitSet ..).mp hk).1
  refine ⟨middle p i k, ?_, middle_travel p i k hik, ?_⟩
  · refine ⟨sub_nonneg.mpr (hx i hiN),forward_word p N (i+1) (k-(i+1)) hx (by omega)⟩
  · have hball : (state p e j i z).1 ∈ Metric.ball (p i).2 e := hiR.1
    have hh := middle_exit p e j i k hik z
    simpa [incoming,kick,vert,Set.indicator_of_mem hball] using hh

theorem physical_error (p : Sites) (N : ℕ) (e j : ℝ) (z : Phase) (i : ℕ)
    (hi : i ∈ hitSet p N e j z) : |(p i).2-(state p e j i z).1| ≤ e := by
  have hb : (state p e j i z).1 ∈ Metric.ball (p i).2 e := ((mem_hitSet ..).mp hi).2.1
  simpa [Metric.mem_ball,Real.dist_eq,abs_sub_comm] using (le_of_lt (Metric.mem_ball.mp hb))

#print axioms physical_word
#print axioms physical_error
end FX014.IndexedGeom
