import CP20.UnorderedDisc

/-!
# The two estimates of the characteristic-two disc orientation lemma

No lifting to characteristic zero. In particular this part does not
invoke Weierstrass preparation or any formal discriminant calculation.
-/
noncomputable section
open scoped Classical
open Finset IsUltrametricDist
namespace CP20.Disc
open CP20.Roots
variable {K : Type} [NormedField K] [CharP K 2]

def theta (l : List K) := pairs (fun x y => 1 / (x+y)) l
def Preferred (l : List K) : Prop := ‖orient l‖ < 1

omit [CharP K 2] in
theorem pairs_map_values (l : List K) (σ : K → K) (f : K → K → K) :
    pairs f (l.map σ) = pairs (fun x y => f (σ x) (σ y)) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons,pairs,pairs,List.map_map,ih]
    rfl

theorem orientation_translate (l : List K) (b : K) :
    orient (l.map (fun z => z+b)) = orient l + b*theta l := by
  unfold orient theta
  rw [pairs_map_values,← pairs_scale,← pairs_add]
  have h (x y : K) : entry (x+b) (y+b) = entry x y + b * (1/(x+y)) := by
    rw [entry,entry,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,add_div,
      ← mul_div_assoc,mul_one]
  simp only [h]

omit [CharP K 2] in
theorem orientation_scale (l : List K) {u : K} (hu : u ≠ 0) :
    orient (l.map (fun z => u*z)) = orient l := by
  unfold orient
  rw [pairs_map_values]
  have h (x y : K) : entry (u*x) (u*y) = entry x y := by
    rw [entry,entry,← mul_add,mul_div_mul_left _ _ hu]
  simp only [h]

theorem front_exchange {x y : K} (hxy : x ≠ y) (l : List K) :
    orient (y::x::l) = orient (x::y::l)+1 := by
  have he : entry y x = entry x y + 1 := by
    conv_rhs => rw [← entry_swap hxy,← add_assoc,CharTwo.add_self_eq_zero,zero_add]
  simp only [orient,pairs,List.map_cons,List.sum_cons,he]
  ring

variable [IsUltrametricDist K] {S : Finset K} {a : ℕ → K} {c : K} {d : ℕ} {η : ℝ}

theorem disc_estimate (h : RootsData S a c d η)
    {l : List K} (hl : l.Nodup) (he : l.toFinset = S) :
    ‖(orient l)^2 + orient l‖ ≤ η ∧ ‖theta l‖ ≤ η := by
  rw [orient_as _ hl]
  constructor
  · have hk : kernel 1 = (fun x y : K => x*y/(x+y)^2) := by
      funext x y
      rw [kernel,pow_one]
    simpa only [hk,berlekamp] using kernel_bound h (by decide : 1 ≤ 1) hl he
  have hk : kernel 0 = (fun x y : K => 1/(x+y)) := by
    funext x y
    rw [kernel,pow_zero,zero_add,pow_one]
  simpa only [hk,theta] using kernel_bound h (by decide : 0 ≤ 1) hl he

theorem preferred_shift {l : List K} (h : ‖theta l‖ < 1)
    {b : K} (hb : ‖b‖ ≤ 1) : Preferred (l.map (fun z => z+b)) ↔ Preferred l := by
  have ht : ‖b*theta l‖ < 1 := by
    rw [norm_mul]
    exact ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (one_mul _)).trans_lt h
  rw [Preferred,orientation_translate,Preferred]
  constructor
  · intro h'
    have hh := norm_add_le_max (orient l+b*theta l) (b*theta l)
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero] at hh
    exact hh.trans_lt (max_lt h' ht)
  intro h'
  exact (norm_add_le_max _ _).trans_lt (max_lt h' ht)

theorem preferred_split {z : K} (h : ‖z^2+z‖ < 1) :
    ‖z+1‖ < 1 ↔ ¬ ‖z‖ < 1 := by
  rw [show z^2+z = z*(z+1) by ring,norm_mul] at h
  constructor
  · intro h' hh
    have he := (norm_add_le_max z (z+1)).trans_lt (max_lt hh h')
    rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add,norm_one] at he
    exact lt_irrefl _ he
  intro hh
  by_contra h'
  exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp hh) (not_lt.mp h'))

theorem preferred_exchange (h : RootsData S a c d η)
    {x y : K} {l : List K} (hl : (x::y::l).Nodup) (he : (x::y::l).toFinset = S) :
    Preferred (y::x::l) ↔ ¬Preferred (x::y::l) := by
  have hxy : x ≠ y := fun he => (List.nodup_cons.mp hl).1 (by simp [he])
  rw [Preferred,front_exchange hxy]
  exact preferred_split ((disc_estimate h hl he).1.trans_lt h.small)

end CP20.Disc
