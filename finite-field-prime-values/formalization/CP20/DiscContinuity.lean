import CP20.PairedOrientation
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Local constancy on ordered, distinct points and the common test
-/
noncomputable section
open Filter Topology
namespace CP20.Disc
open CP20.Roots
variable {K α : Type} [NormedField K] [CharP K 2]
variable {l : List α} {z : α → K}

theorem row_continuous {x : α} (hx : ∀ y ∈ l, z x ≠ z y) :
    ContinuousAt (fun w : α → K => ((l.map w).map (entry (w x))).sum) z := by
  induction l with
  | nil => exact continuousAt_const
  | cons y l ih =>
    have h1 : ContinuousAt (fun w : α → K => w x) z := (continuous_apply x).continuousAt
    have h2 : ContinuousAt (fun w : α → K => w y) z := (continuous_apply y).continuousAt
    have h3 : ContinuousAt (fun w : α → K => entry (w x) (w y)) z :=
      h1.div (h1.add h2) (add_ne_zero_of_ne (hx y (by simp)))
    exact h3.add (ih fun v hv => hx v (List.mem_cons_of_mem _ hv))

theorem orient_continuous (hl : (l.map z).Nodup) :
    ContinuousAt (fun w : α → K => orient (l.map w)) z := by
  induction l with
  | nil => exact continuousAt_const
  | cons x l ih =>
    rw [List.map_cons,List.nodup_cons] at hl
    have hh : ∀ y ∈ l, z x ≠ z y :=
      fun y hy he => hl.1 (List.mem_map.mpr ⟨y,hy,he.symm⟩)
    exact (row_continuous hh).add (ih hl.2)

theorem locally_constant [IsUltrametricDist K] (hl : (l.map z).Nodup) :
    ∀ᶠ w : α → K in 𝓝 z, Preferred (l.map w) ↔ Preferred (l.map z) := by
  have hc := ((orient_continuous hl).const_add (orient (l.map z))).norm
  have ht : ‖orient (l.map z)+orient (l.map z)‖ < 1 := by
    rw [CharTwo.add_self_eq_zero,norm_zero]
    exact zero_lt_one
  apply (hc.tendsto.eventually_lt_const ht).mono
  intro w hw
  change ‖orient (l.map z)+orient (l.map w)‖ < 1 at hw
  have he := small_add_iff (z:=orient (l.map z)) hw
  rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add] at he
  exact he

theorem common_test (l : List K) (b : K) {u : K} (hu : u ≠ 0) :
    Preferred (l.map (fun z => (z-b)/u)) ↔
      ‖pairs (fun x y => (x-b)/(x+y)) l‖ < 1 := by
  have he : l.map (fun z => (z-b)/u) =
      (l.map (fun z => z-b)).map (fun z => u⁻¹*z) := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => (div_eq_inv_mul _ _)
  rw [Preferred,he,orientation_scale _ (inv_ne_zero hu),orient,pairs_map_values]
  have hh (x y : K) : entry (x-b) (y-b) = (x-b)/(x+y) := by
    rw [entry,CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_add_add_comm,
      CharTwo.add_self_eq_zero,add_zero]
  simp only [hh]

end CP20.Disc
