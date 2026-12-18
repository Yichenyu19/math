import CP20.MomentForce

/-!
# A simultaneous expansion of the orientation defect and its translation coefficient

For s=0 the kernel is 1/(x+y), for s=1 it is xy/(x+y)². Multiplication
by the divided difference of X^(4k) cancels both denominators.
-/
noncomputable section
open scoped Classical
open Finset
namespace CP20.Disc
open CP20.Roots
variable {K : Type} [NormedField K] [CharP K 2]

def kernel (s : ℕ) (x y : K) := (x*y)^s / (x+y)^(s+1)

def column (s k : ℕ) (x y : K) :=
  ∑ i ∈ range k, (x^(4*i+s)*y^(4*(k-1-i)+2) + x^(4*(k-1-i)+2)*y^(4*i+s))

theorem column_factor {s : ℕ} (hs : s ≤ 1) (k : ℕ) (x y : K) :
    column s k x y = (x*y)^s * (x+y)^(2-s) *
      ∑ i ∈ range k, (x^4)^i * (y^4)^(k-1-i) := by
  rw [column,Finset.sum_add_distrib]
  have he : ∑ i ∈ range k, x^(4*(k-1-i)+2)*y^(4*i+s) =
      ∑ i ∈ range k, x^(4*i+2)*y^(4*(k-1-i)+s) := by
    rw [← Finset.sum_range_reflect (fun i => x^(4*i+2)*y^(4*(k-1-i)+s)) k]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [mem_range] at hi
    rw [show k-1-(k-1-i) = i by omega]
  rw [he,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp only [pow_add,pow_mul]
  interval_cases s
  · rw [show 2-0=2 by rfl,CharTwo.add_sq]
    ring
  · rw [show 2-1=1 by rfl]
    ring

theorem quotient_factor (k : ℕ) {x y : K} (hxy : x ≠ y) :
    quotientTerm x y k = (x+y)^3 * ∑ i ∈ range k, (x^4)^i * (y^4)^(k-1-i) := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
  rw [quotientTerm,geom_sum₂_mul,pow_mul,pow_mul,← geom_sum₂_mul]
  have h : (x+y)^3*(x-y) = x^4-y^4 := by
    rw [CharTwo.sub_eq_add,← pow_succ,show 3+1 = 2*2 by decide,pow_mul,CharTwo.add_sq,
      CharTwo.add_sq,← pow_mul,← pow_mul,CharTwo.sub_eq_add]
  rw [mul_comm ((x+y)^3),mul_assoc,h]

theorem column_eq {s : ℕ} (hs : s ≤ 1) (k : ℕ) {x y : K} (hxy : x ≠ y) :
    column s k x y = kernel s x y * quotientTerm x y k := by
  rw [column_factor hs,quotient_factor k hxy,kernel,← mul_assoc]
  have he : (x+y)^3 = (x+y)^(s+1)*(x+y)^(2-s) := by rw [← pow_add];congr 1;omega
  rw [he,← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ (add_ne_zero_of_ne hxy))]

theorem column_trace {l : List K} (hl : l.Nodup) (s k : ℕ) :
    pairs (column s k) l =
      (∑ i ∈ range k, moment l.toFinset (4*i+s)*moment l.toFinset (4*(k-1-i)+2)) +
        (k:K)*moment l.toFinset (4*k-2+s) := by
  have hp (i : ℕ) : ps l i = moment l.toFinset i :=
    (List.sum_toFinset _ hl).symm
  unfold column
  rw [pairs_sum]
  simp_rw [pairs_cross_ps,hp]
  rw [Finset.sum_add_distrib]
  refine congrArg (_ + ·) ?_
  calc
    _ = ∑ _ ∈ range k, moment l.toFinset (4*k-2+s) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [mem_range] at hi
      congr 1
      omega
    _ = _ := by rw [Finset.sum_const,card_range,nsmul_eq_mul]

end CP20.Disc
