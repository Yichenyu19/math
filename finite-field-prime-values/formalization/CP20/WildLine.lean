import CP20.JumpWitness
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# A genuine polynomial family of wild traces on a one-parameter line
-/
noncomputable section
open Finset PowerSeries
open scoped Polynomial
namespace CP20.Wild
variable {K ι : Type} [Field K] {a : K} {m i j r n : ℕ}
variable {H : Finset ι} {y c : ι → K} {F : K[X]} {A : PowerSeries K}

theorem Allowed.scale (hf : Allowed F a m) (x : K) : Allowed (F.scaleRoots x) a m where
  degree := (F.natDegree_scaleRoots x).trans hf.degree
  lead := (F.leadingCoeff_scaleRoots x).trans hf.lead
  gap := by
    intro i hi hi'
    rw [Polynomial.coeff_scaleRoots,hf.gap _ hi hi',zero_mul]

theorem rev_scale (hf : F.natDegree = m) (x : K) :
    rev m (F.scaleRoots x) = PowerSeries.rescale x (rev m F) := by
  ext n
  rw [coeff_rescale]
  by_cases hn : n ≤ m
  · rw [rev_coeff _ hn,rev_coeff _ hn,Polynomial.coeff_scaleRoots,hf,Nat.sub_sub_self hn,
      mul_comm]
  have ht (G : K[X]) (hg : G.natDegree = m) : coeff n (rev m G) = 0 := by
    rw [rev,Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt
      (Polynomial.natDegree_reflect_le.trans_lt (max_lt (by omega) (by omega)))
  rw [ht _ hf,ht _ ((F.natDegree_scaleRoots x).trans hf),mul_zero]

def traceLine (A : PowerSeries K) (m j : ℕ) (y c : ι → K) (H : Finset ι) (r : ℕ) : K[X] :=
  ∑ i ∈ range r, Polynomial.C (M y c H i * Tcoeff A m j i) * Polynomial.X^(weight m j i)

theorem line_eval (ha : constantCoeff A ≠ 0) (x : K) (m j r : ℕ) :
    (traceLine A m j y c H r).eval x =
      ∑ i ∈ range r, M y c H i * Tcoeff (rescale x A) m j i := by
  rw [traceLine,Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,weight_T x ha]
  ring

theorem line_odd (he : 2 ∣ m) (hp : 0 < m) (hj : 0 < j) (hn : 2 ∣ n) :
    (traceLine A m j y c H r).coeff n = 0 := by
  rw [traceLine,Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero ?_
  intro i _
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : 2*m*i ≤ 2^j+(m-1)
  · rw [ite_eq_right (show n ≠ weight m j i from fun h' => weight_odd he hp hj h (h' ▸ hn))]
  rw [Tcoeff_eq,ite_eq_right h,mul_zero,ite_self]

theorem line_detect (hi : First y c H i) (hp : 0 < m) (he : 2 ∣ m) (hr : i < r)
    (ht : Tcoeff A m (jump m i) i ≠ 0) :
    (traceLine A m (jump m i) y c H r).coeff (weight m (jump m i) i) ≠ 0 := by
  rw [traceLine,Polynomial.finsetSum_coeff,Finset.sum_eq_single_of_mem i (mem_range.mpr hr)]
  · rw [Polynomial.coeff_C_mul_X_pow,ite_eq_left rfl]
    exact mul_ne_zero hi.ne ht
  intro k _ hk
  rw [Polynomial.coeff_C_mul_X_pow]
  rcases lt_or_gt_of_ne hk with h|h
  · rw [hi.lower _ h,zero_mul,ite_self]
  apply ite_eq_right
  have h1 := weight_jump hp hi.pos
  have h2 := Nat.mul_lt_mul_of_pos_left h (by omega : 0 < 2*m)
  have h3 := weight_odd he hp (jump_pos hp hi.pos) h1
  unfold weight at *
  omega

end CP20.Wild
