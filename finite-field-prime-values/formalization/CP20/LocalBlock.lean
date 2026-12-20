import CP20.BoxOrder

/-!
# Recover the local equation with the original coefficients in powers of T
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {m n : ℕ} {u g Δ w : K}

def vecValue (v : Fin n → integers K) (t : K) : K :=
  ∑ j, (v j:K)*t^j.val

def localBlock (a : Fin n → integers K) (x : BoxIndex m n → integers K) (t X : K) : K :=
  vecValue a t * X^m +
    ∑ k : Fin (m-8+1), vecValue (fun j => x (k,j)) t * X^k.val

variable [CompleteSpace K]

theorem top_unit {a : Fin n → integers K} {r : K} (ha : ‖vecValue a r‖ = 1) :
    ‖coeff 0 (atPosition r a)‖ = 1 := by
  have h := atPosition_eval (t:=0) (by simp) r a
  rw [zero_add] at h
  have hz (A : PowerSeries K) : value A 0 = coeff 0 A := by
    rw [value,tsum_eq_single 0,pow_zero,mul_one]
    intro i hi;rw [zero_pow hi,mul_zero]
  rw [← hz,h];exact ha

theorem block_eq (a : Fin n → integers K) (x : BoxIndex m n → integers K) (r X : K)
    (hm : 0 < m) {e : K} (he : ‖e‖ ≤ 1) :
    (∑ k ∈ range (m+1), value (coefficientBox (atPosition r a) r x k) e * X^k) =
      localBlock a x (e+r) X := by
  rw [sum_range_succ,add_comm,localBlock,box_leading,atPosition_eval he]
  congr 1
  let f := fun k => value (coefficientBox (atPosition r a) r x k) e * X^k
  have h : ∑ k ∈ range (m-8+1), f k = ∑ k ∈ range m, f k := by
    apply sum_subset (range_mono (by omega))
    intro k hk hk'
    rw [mem_range] at hk hk'
    simp only [f,coefficientBox,ite_eq_right hk.ne,dite_eq_right hk',value,map_zero,
      zero_mul,tsum_zero]
  rw [← h,← Fin.sum_univ_eq_sum_range f]
  refine sum_congr rfl ?_
  intro k _
  have hkm : k.val ≠ m := by have := k.isLt;omega
  simp only [f,coefficientBox,ite_eq_right hkm,dite_eq_left k.isLt,atPosition_eval he,vecValue]

variable [CharP K 2]

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem merged_block_coordinate (hg : g ≠ 0) (hw : g^2 = w) (u u' z : K) :
    (z^2)^2+((u'-u)/g)^2*z^2 = (((u+g*z)-u)*((u+g*z)-u')/w)^2 := by
  have hw' : w ≠ 0 := hw ▸ pow_ne_zero _ hg
  rw [pair_coordinate hg hw', show w^2 = g^4 by rw [← hw,← pow_mul],
    div_self (pow_ne_zero _ hg),one_mul,add_sub_cancel_left,
    show u+g*z-u' = g*z+(u'-u) by rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add];ac_rfl]

end CP20.Tate
