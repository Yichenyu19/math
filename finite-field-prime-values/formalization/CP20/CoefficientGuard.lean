import CP20.WildFactors

/-!
# A parity-sensitive error calculus stable under finite products

Below degree m the odd errors gain η, and below degree 2m the even
errors do. An odd times odd term has the right quadratic size.
-/
noncomputable section
open IsUltrametricDist PowerSeries Filter Topology Finset
namespace CP20.Tate
variable {K ι : Type} [NormedField K] {a b c d : K} {m i j : ℕ} {u v t : ℝ}

structure Atom (u v : ℝ) (m n : ℕ) (a b : K) : Prop where
  bound : ‖a‖ ≤ 1
  other : ‖b‖ ≤ 1
  vacant : ¬2 ∣ n → b = 0
  all : ‖a-b‖ ≤ u
  low : n < m → ‖a-b‖ ≤ u*v
  even : 2 ∣ n → ‖a-b‖ ≤ u^2
  improved : 2 ∣ n → n < 2*m → ‖a-b‖ ≤ u^2*v

def Guard (u v : ℝ) (m : ℕ) (A B : PowerSeries K) :=
  ∀ i, Atom u v m i (coeff i A) (coeff i B)

theorem Atom.diagonal (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : ‖a‖ ≤ 1)
    (hn : ¬2 ∣ i → a = 0) : Atom u v m i a a := by
  refine ⟨ha,ha,hn,?_,?_,?_,?_⟩ <;> simp [hu,mul_nonneg hu hv,mul_nonneg (sq_nonneg u) hv]

theorem Atom.odd_main (h : Atom u v m i a b) (hi : ¬2 ∣ i) : ‖a‖ ≤ u := by
  simpa only [h.vacant hi,sub_zero] using h.all

theorem Atom.odd_low (h : Atom u v m i a b) (hi : ¬2 ∣ i) (hl : i < m) : ‖a‖ ≤ u*v := by
  simpa only [h.vacant hi,sub_zero] using h.low hl

variable [IsUltrametricDist K]

theorem add_diff (h : ‖a-b‖ ≤ t) (g : ‖c-d‖ ≤ t) :
    ‖a+c-(b+d)‖ ≤ t := by
  rw [show a+c-(b+d)=a-b+(c-d) by ring]
  exact (norm_add_le_max _ _).trans (max_le h g)

theorem mul_diff (h : ‖a-b‖ ≤ t) (g : ‖c-d‖ ≤ t)
    (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) : ‖a*c-b*d‖ ≤ t := by
  rw [show a*c-b*d=a*(c-d)+(a-b)*d by ring]
  refine (norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans g
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hd).trans h

theorem Atom.add (h : Atom u v m i a b) (g : Atom u v m i c d) :
    Atom u v m i (a+c) (b+d) where
  bound := (norm_add_le_max _ _).trans (max_le h.bound g.bound)
  other := (norm_add_le_max _ _).trans (max_le h.other g.other)
  vacant := fun hn => by rw [h.vacant hn,g.vacant hn,zero_add]
  all := add_diff h.all g.all
  low := fun ht => add_diff (h.low ht) (g.low ht)
  even := fun he => add_diff (h.even he) (g.even he)
  improved := fun he ht => add_diff (h.improved he ht) (g.improved he ht)

theorem Atom.mul (h : Atom u v m i a b) (g : Atom u v m j c d) :
    Atom u v m (i+j) (a*c) (b*d) where
  bound := by rw [norm_mul];exact (mul_le_of_le_one_right (norm_nonneg _) g.bound).trans h.bound
  other := by rw [norm_mul];exact (mul_le_of_le_one_right (norm_nonneg _) g.other).trans h.other
  vacant := by
    intro hn
    by_cases hi : 2 ∣ i
    · rw [g.vacant (by omega),mul_zero]
    rw [h.vacant hi,zero_mul]
  all := mul_diff h.all g.all h.bound g.other
  low := fun ht => mul_diff (h.low (by omega)) (g.low (by omega)) h.bound g.other
  even := by
    intro he
    by_cases hi : 2 ∣ i
    · exact mul_diff (h.even hi) (g.even (by omega)) h.bound g.other
    rw [h.vacant hi,zero_mul,sub_zero,norm_mul,sq]
    exact mul_le_mul (h.odd_main hi) (g.odd_main (by omega)) (norm_nonneg _)
      ((norm_nonneg _).trans (h.odd_main hi))
  improved := by
    intro he ht
    by_cases hi : 2 ∣ i
    · exact mul_diff (h.improved hi (by omega)) (g.improved (by omega) (by omega)) h.bound g.other
    have hj : ¬2 ∣ j := by omega
    have hu := (norm_nonneg _).trans (h.odd_main hi)
    rw [h.vacant hi,zero_mul,sub_zero,norm_mul,sq,mul_assoc]
    by_cases h1 : j < m
    · exact mul_le_mul (h.odd_main hi) (g.odd_low hj h1) (norm_nonneg _) hu
    rw [mul_comm ‖a‖]
    exact mul_le_mul (g.odd_main hj) (h.odd_low hi (by omega)) (norm_nonneg _) hu

theorem atom_sum {f g : ι → K} {S : Finset ι} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : ∀ j ∈ S, Atom u v m i (f j) (g j)) :
    Atom u v m i (∑ j ∈ S, f j) (∑ j ∈ S, g j) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty];exact Atom.diagonal hu hv (by simp) (fun _ => rfl)
  | @insert j S hj ih =>
    rw [sum_insert hj,sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun k hk => h k (mem_insert_of_mem hk))

theorem Guard.mul {A B C D : PowerSeries K} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : Guard u v m A B) (g : Guard u v m C D) :
    Guard u v m (A*C) (B*D) := by
  intro n
  rw [coeff_mul,coeff_mul]
  refine atom_sum hu hv ?_
  intro p hp
  have he := Finset.mem_antidiagonal.mp hp
  exact he ▸ (h p.1).mul (g p.2)

end CP20.Tate
