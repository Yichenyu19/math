import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Orientation and its Artin–Schreier value
No lifting or discriminant comparison is required. For a list of distinct
roots, an exchange changes the orientation statistic by one; for a rotation
it changes by the length of the tail in characteristic two.
-/
noncomputable section
namespace CP20.Roots
variable {K : Type} [Field K]

/-- Sum over i<j, using the displayed ordering. -/
def pairs (f : K → K → K) : List K → K
  | [] => 0
  | x :: l => (l.map (f x)).sum + pairs f l

def crossTerms (f : K → K → K) (l k : List K) : K :=
  (l.map fun x => (k.map (f x)).sum).sum

theorem pairs_append (f : K → K → K) (l k : List K) :
    pairs f (l ++ k) = pairs f l + pairs f k + crossTerms f l k := by
  induction l with
  | nil => simp [pairs,crossTerms]
  | cons x l ih =>
    simp only [List.cons_append,pairs,List.map_append,List.sum_append,ih]
    simp only [crossTerms,List.map_cons,List.sum_cons]
    ring

theorem crossTerms_perm (f : K → K → K) {l l' k k' : List K}
    (hl : l.Perm l') (hk : k.Perm k') : crossTerms f l k = crossTerms f l' k' := by
  unfold crossTerms
  have he : (fun x => (k.map (f x)).sum) = (fun x => (k'.map (f x)).sum) :=
    funext fun x => (hk.map (f x)).sum_eq
  rw [he]
  exact (hl.map _).sum_eq

theorem pairs_congr {l : List K} {f g : K → K → K}
    (h : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → f x y = g x y)
    (hd : l.Nodup) : pairs f l = pairs g l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨hn,hl⟩ := List.nodup_cons.mp hd
    have hx : l.map (f x) = l.map (g x) := by
      apply List.map_congr_left
      intro y hy
      exact h x (by simp) y (by simp [hy]) (fun he => hn (he ▸ hy))
    rw [pairs,pairs,hx, ih (fun u hu v hv => h u (by simp [hu]) v (by simp [hv])) hl]

theorem pairs_add (l : List K) (f g : K → K → K) :
    pairs (fun x y => f x y + g x y) l = pairs f l + pairs g l := by
  induction l with
  | nil => simp [pairs]
  | cons x l ih =>
    simp only [pairs, ih, List.sum_map_add]
    ring

theorem pairs_scale (l : List K) (a : K) (f : K → K → K) :
    pairs (fun x y => a * f x y) l = a * pairs f l := by
  induction l with
  | nil => simp [pairs]
  | cons x l ih =>
    simp only [pairs, ih, List.sum_map_mul_left,mul_add]

theorem pairs_sum {ι : Type} (s : Finset ι) (l : List K) (f : ι → K → K → K) :
    pairs (fun x y => ∑ i ∈ s, f i x y) l = ∑ i ∈ s, pairs (f i) l := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    induction l with
    | nil => rfl
    | cons a l ih => simp [pairs,ih]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [pairs_add, ih]

theorem pairs_map_hom (l : List K) (σ : K →+* K) (f : K → K → K)
    (hf : ∀ x y, σ (f x y) = f (σ x) (σ y)) :
    σ (pairs f l) = pairs f (l.map σ) := by
  induction l with
  | nil => simp [pairs]
  | cons x l ih =>
    simp only [List.map_cons,pairs,map_add,ih,map_list_sum,List.map_map]
    simp [Function.comp_def,hf]

def entry (x y : K) := x / (x+y)
def orient (l : List K) := pairs entry l
def berlekamp (l : List K) := pairs (fun x y => x*y / (x+y)^2) l

theorem orient_map (l : List K) (σ : K →+* K) :
    σ (orient l) = orient (l.map σ) :=
  pairs_map_hom l σ _ (by intro x y; simp [entry])

section CharTwo
variable [CharP K 2]

theorem add_ne_zero_of_ne {x y : K} (h : x ≠ y) : x+y ≠ 0 := by
  rw [← CharTwo.sub_eq_add]
  exact sub_ne_zero.mpr h

theorem entry_swap {x y : K} (h : x ≠ y) : entry x y + entry y x = 1 := by
  rw [entry,entry,add_comm y x, ← add_div, div_self (add_ne_zero_of_ne h)]

theorem orient_rotation (x : K) (l : List K) (hx : x ∉ l) :
    orient (l ++ [x]) + orient (x :: l) = (l.length : K) := by
  have he : crossTerms entry l [x] + (l.map (entry x)).sum = (l.length : K) := by
    unfold crossTerms
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    rw [← List.sum_map_add]
    have hmap : (l.map fun y => entry y x + entry x y) = l.map (fun _ => (1 : K)) :=
      List.map_congr_left fun y hy => entry_swap (fun h => hx (h ▸ hy))
    rw [hmap]
    simp
  rw [orient,orient,pairs_append]
  simp only [pairs]
  simp only [List.map_nil, List.sum_nil, add_zero]
  rw [← he]
  generalize (l.map (entry x)).sum = a
  generalize crossTerms entry l [x] = b
  generalize pairs entry l = c
  rw [add_comm a c, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]

theorem pairs_sq (l : List K) (f : K → K → K) :
    (pairs f l)^2 = pairs (fun x y => (f x y)^2) l := by
  induction l with
  | nil => simp [pairs]
  | cons x l ih =>
    have h : ((l.map (f x)).sum)^2 = (l.map fun y => (f x y)^2).sum := by
      clear ih
      induction l with
      | nil => simp
      | cons y ys ih' => simp only [List.map_cons,List.sum_cons,CharTwo.add_sq,ih']
    rw [pairs, CharTwo.add_sq,h,ih,pairs]

theorem orient_as (l : List K) (hd : l.Nodup) :
    (orient l)^2 + orient l = berlekamp l := by
  unfold orient berlekamp
  rw [pairs_sq, ← pairs_add]
  refine pairs_congr ?_ hd
  intro x _ y _ hne
  have h := add_ne_zero_of_ne hne
  unfold entry
  field_simp
  simp [← add_assoc, CharTwo.add_self_eq_zero]

end CharTwo
end CP20.Roots
