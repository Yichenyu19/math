import GreavesRealDifference
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Sort

/-! Relating the ordered byte-free kernel to the ordinary Finset powerset.
The list order counts the smallest three; the resulting finite difference
does not depend on the order. -/

open scoped BigOperators

namespace GreavesRealTail

variable {α : Type*} [DecidableEq α]

theorem sum_packets_powerset (ps : List α) (hnd : ps.Nodup) (G : Finset α → ℝ) :
    ((packets ps).map (fun P => G P.toFinset)).sum =
      ∑ P ∈ ps.toFinset.powerset, G P := by
  induction ps generalizing G with
  | nil => simp [packets]
  | cons p ps ih =>
    rcases List.nodup_cons.mp hnd with ⟨hp, hps⟩
    have hpt : p ∉ ps.toFinset := by simpa using hp
    simp only [packets, List.map_append, List.sum_append, List.map_map, List.toFinset_cons]
    rw [Finset.sum_powerset_insert hpt]
    rw [show ((fun P : List α => G P.toFinset) ∘ List.cons p) =
      (fun Q : List α => G (insert p Q.toFinset)) from by funext Q; simp]
    rw [ih hps G, ih hps (fun P => G (insert p P))]

theorem packets_sublist {P ps : List α} (hP : P ∈ packets ps) : List.Sublist P ps := by
  induction ps generalizing P with
  | nil =>
    simp [packets] at hP
    subst P
    exact List.Sublist.refl _
  | cons p ps ih =>
    rw [packets, List.mem_append, List.mem_map] at hP
    rcases hP with hP | ⟨Q,hQ,rfl⟩
    · exact (ih hP).cons p
    · exact (ih hQ).cons_cons p

def finDiff (x : α → ℝ) (f : ℝ → ℝ) (P : Finset α) (t : ℝ) : ℝ :=
  ∑ Q ∈ P.powerset, (-1 : ℝ)^Q.card * f (t + ∑ q ∈ Q, x q)

theorem finDiff_insert (x : α → ℝ) (f : ℝ → ℝ)
    (S : Finset α) (p : α) (hp : p ∉ S) (t : ℝ) :
    finDiff x f (insert p S) t = finDiff x (stepDiff (x p) f) S t := by
  simp only [finDiff]
  rw [Finset.sum_powerset_insert hp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro Q hQ
  have hpq : p ∉ Q := fun h => hp (Finset.mem_powerset.mp hQ h)
  have hh : t + (x p + ∑ q ∈ Q, x q) = t + (∑ q ∈ Q, x q) + x p := by ring
  rw [Finset.card_insert_of_notMem hpq, pow_succ, Finset.sum_insert hpq, hh]
  simp only [stepDiff]
  ring

theorem listDelta_eq_finDiff (x : α → ℝ) (f : ℝ → ℝ)
    (P : List α) (hP : P.Nodup) (t : ℝ) :
    listDelta x f P t = finDiff x f P.toFinset t := by
  induction P generalizing f with
  | nil => simp [listDelta, finDiff]
  | cons p ps ih =>
    rcases List.nodup_cons.mp hP with ⟨hp, hps⟩
    have hpt : p ∉ ps.toFinset := by simpa using hp
    rw [List.toFinset_cons, finDiff_insert x f ps.toFinset p hpt t]
    exact ih (stepDiff (x p) f) hps

theorem sum_diff_finset (η x : α → ℝ) (f : ℝ → ℝ)
    (ps : List α) (hnd : ps.Nodup) (t : ℝ) :
    ((packets ps).map (fun P => (P.map η).prod * |listDelta x f P t|)).sum =
      ∑ P ∈ ps.toFinset.powerset, (∏ p ∈ P, η p) * |finDiff x f P t| := by
  rw [← sum_packets_powerset ps hnd (fun P => (∏ p ∈ P, η p) * |finDiff x f P t|)]
  congr 1
  apply List.map_congr_left
  intro P hmem
  have hP : P.Nodup := hnd.sublist (packets_sublist hmem)
  rw [List.prod_toFinset η hP, listDelta_eq_finDiff x f P hP t]

theorem finset_difference_uniform_cost
    (η x : α → ℝ) (K₀ K₁ M₀ M₁ M₂ M₃ : ℝ)
    (hη : ∀ p, 0 ≤ η p) (hx : ∀ p, 0 < x p) (hK₁ : 0 ≤ K₁)
    (f f' f'' f''' : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t, HasDerivAt f'' (f''' t) t)
    (hm₀ : ∀ t, |f t| ≤ M₀) (hm₁ : ∀ t, |f' t| ≤ M₁)
    (hm₂ : ∀ t, |f'' t| ≤ M₂) (hm₃ : ∀ t, |f''' t| ≤ M₃)
    (ps : List α) (hnd : ps.Nodup) (t : ℝ)
    (hsum : (ps.map (fun p => η p*x p)).sum ≤ K₀)
    (hprofile : profile (fun p => η p*x p) (fun p => 2*η p) x K₀ K₁ 0 ps) :
    (∑ P ∈ ps.toFinset.powerset, (∏ p ∈ P, η p) * |finDiff x f P t|) ≤
      M₀ + M₁*K₀ + M₂*K₀^2/2 + M₃*K₀^3*K₁/2 := by
  rw [← sum_diff_finset η x f ps hnd t]
  exact difference_uniform_cost η x K₀ K₁ M₀ M₁ M₂ M₃ hη hx hK₁
    f f' f'' f''' hf hf' hf'' hm₀ hm₁ hm₂ hm₃ ps t hsum hprofile

#print axioms sum_packets_powerset
#print axioms listDelta_eq_finDiff
#print axioms finset_difference_uniform_cost

end GreavesRealTail
