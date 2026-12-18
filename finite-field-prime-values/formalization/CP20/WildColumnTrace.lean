import CP20.WildColumns

/-!
# Tracing each wild column, including the central term
-/
noncomputable section
open Finset PowerSeries
namespace CP20.Tate
open CP20.Roots
variable {K : Type} [NormedField K] {s k : ℕ}

theorem paired_range (k : ℕ) (f : ℕ → K) :
    (∑ i ∈ range k, f i) =
      (∑ i ∈ range (k/2), (f i + f (k-1-i))) + if 2 ∣ k then 0 else f (k/2) := by
  have hh : (∑ i ∈ range (k/2), f (k-k/2+i)) = ∑ i ∈ range (k/2), f (k-1-i) := by
    rw [← sum_range_reflect (fun i => f (k-k/2+i)) (k/2)]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [mem_range] at hi
    congr 1
    omega
  rw [Finset.sum_add_distrib]
  have he := sum_range_add f (k-k/2) (k/2)
  rw [show k-k/2+k/2=k by omega,hh] at he
  rw [he]
  split
  next h => rw [show k-k/2=k/2 by omega,add_zero]
  next h => rw [show k-k/2=k/2+1 by omega,sum_range_succ,add_right_comm]

theorem pairs_zero (l : List K) : pairs (fun _ _ => (0:K)) l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [pairs,ih]

variable [CharP K 2]

theorem index_pair (hs : s ≤ 1) {i : ℕ} (hi : i < k) :
    index s i + index s (k-1-i) = 2*pivot s k := by
  unfold index pivot
  interval_cases s <;> omega

theorem paired_column (hs : s ≤ 1) (k : ℕ) (x y : K) :
    wildColumn s k x y =
      (∑ i ∈ range (k/2),
        (x^(index s i)*y^(index s (k-1-i)) + x^(index s (k-1-i))*y^(index s i))) +
        (if 2 ∣ k then 0 else x^(pivot s k)*y^(pivot s k)) := by
  rw [expanded_column hs,paired_range]
  congr 1
  · refine Finset.sum_congr rfl ?_
    intro i hi
    rw [mem_range] at hi
    rw [show k-1-(k-1-i)=i by omega]
  split
  · rfl
  have h0 : index s (k/2) = pivot s k := by
    unfold index pivot
    interval_cases s <;> omega
  rw [show k-1-k/2=k/2 by omega,h0]

theorem wild_trace (hs : s ≤ 1) (l : List K) (k : ℕ) :
    pairs (wildColumn s k) l =
      (∑ i ∈ range (k/2), ps l (index s i)*ps l (index s (k-1-i))) +
        ((k/2:ℕ):K)*(ps l (pivot s k))^2 +
        (if 2 ∣ k then 0 else doublePower l (pivot s k)) := by
  conv_lhs => arg 1;ext x y; rw [paired_column hs]
  rw [pairs_add,pairs_sum]
  congr 1
  · simp_rw [pairs_cross_ps]
    rw [Finset.sum_add_distrib]
    congr 1
    calc
      _ = ∑ _ ∈ range (k/2), (ps l (pivot s k))^2 := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        rw [mem_range] at hi
        rw [index_pair hs (by omega : i < k),ps_twice]
      _ = _ := by rw [Finset.sum_const,card_range,nsmul_eq_mul]
  by_cases h : 2 ∣ k
  · simp only [ite_eq_left h,pairs_zero]
  simp only [ite_eq_right h,doublePower]

end CP20.Tate
