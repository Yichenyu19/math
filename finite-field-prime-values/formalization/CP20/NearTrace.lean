import CP20.PolynomialResponse

/-!
# Ultrametric error calculus for evaluations and finite sums
-/
noncomputable section
open PowerSeries IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] {A B D : PowerSeries K} {P Q : K[X]}
variable {b c : ℝ} {x y z x' y' : K}

def Near (b : ℝ) (x y : K) := ‖x-y‖ ≤ b

theorem Near.refl (hb : 0 ≤ b) (x : K) : Near b x x := by
  rwa [Near,sub_self,norm_zero]

theorem Near.symm (h : Near b x y) : Near b y x := by rwa [Near,norm_sub_rev]

theorem Near.mul_right (h : Near b x y) (hz : ‖z‖ ≤ c) : Near (b*c) (x*z) (y*z) := by
  rw [Near,← sub_mul,norm_mul]
  exact mul_le_mul h hz (norm_nonneg _) ((norm_nonneg _).trans h)

theorem Near.mul_left (h : Near b x y) (hz : ‖z‖ ≤ c) : Near (c*b) (z*x) (z*y) := by
  rw [mul_comm c,mul_comm z,mul_comm z]
  exact h.mul_right hz

theorem Near.unit_left (h : Near b x y) (hz : ‖z‖ ≤ 1) : Near b (z*x) (z*y) := by
  simpa only [one_mul] using h.mul_left hz

theorem Near.unit_right (h : Near b x y) (hz : ‖z‖ ≤ 1) : Near b (x*z) (y*z) := by
  simpa only [mul_one] using h.mul_right hz

theorem Near.square [CharP K 2] (h : Near b x y) : Near (b^2) (x^2) (y^2) := by
  rw [Near,CharTwo.sub_eq_add,← CharTwo.add_sq,← CharTwo.sub_eq_add,norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

theorem Cap.flip (h : Cap (A-B) b) : Cap (B-A) b := by
  simpa only [neg_sub] using h.neg

variable [IsUltrametricDist K]

theorem Near.trans (h : Near b x y) (h' : Near b y z) : Near b x z := by
  rw [Near,← sub_add_sub_cancel x y z]
  exact (norm_add_le_max _ _).trans (max_le h h')

theorem Near.add (h : Near b x y) (h' : Near b x' y') : Near b (x+x') (y+y') := by
  rw [Near,add_sub_add_comm]
  exact (norm_add_le_max _ _).trans (max_le h h')

theorem Near.sub (h : Near b x y) (h' : Near b x' y') : Near b (x-x') (y-y') := by
  rw [Near,sub_sub_sub_comm]
  exact (minus_bound _ _).trans (max_le h h')

theorem Near.prod (h : Near b x y) (h' : Near b x' y') (hy : ‖y‖ ≤ 1) (hx' : ‖x'‖ ≤ 1) :
    Near b (x*x') (y*y') :=
  (h.unit_right hx').trans (h'.unit_left hy)

theorem Near.sum {ι : Type} {f g : ι → K} {l : List ι} (hb : 0 ≤ b)
    (h : ∀ i ∈ l, Near b (f i) (g i)) : Near b (l.map f).sum (l.map g).sum := by
  induction l with
  | nil => exact Near.refl hb 0
  | cons x l ih =>
    simp only [List.forall_mem_cons] at h
    exact h.1.add (ih h.2)

theorem Cap.chain (h : Cap (A-B) b) (h' : Cap (B-D) b) : Cap (A-D) b := by
  simpa only [sub_add_sub_cancel,max_self] using h.add h'

variable [CompleteSpace K]

theorem value_poly (P : K[X]) (hx : ‖x‖ ≤ 1) : value (P:PowerSeries K) x = P.eval x := by
  have hh := (fades_poly (1:K[X])).poly_mul hx P
  rw [Polynomial.coe_one,mul_one,← map_one (C : K →+* PowerSeries K),value_C,mul_one] at hh
  exact hh

theorem Cap.poly_bound (h : Cap (P:PowerSeries K) b) (hx : ‖x‖ ≤ 1) :
    ‖P.eval x‖ ≤ b := by
  rw [← value_poly P hx]
  exact (fades_poly P).value_bound h hx

theorem Cap.poly_near (h : Cap ((P:PowerSeries K)-(Q:PowerSeries K)) b) (hx : ‖x‖ ≤ 1) :
    Near b (P.eval x) (Q.eval x) := by
  rw [Near,← Polynomial.eval_sub]
  rw [← Polynomial.coe_sub] at h
  exact h.poly_bound hx

theorem Fades.near (ha : Fades A) (hb : Fades B) (h : Cap (A-B) b) (hx : ‖x‖ ≤ 1) :
    Near b (value A x) (value B x) := by
  rw [Near,← ha.sub_value hb hx]
  exact (ha.sub hb).value_bound h hx

end CP20.Tate
