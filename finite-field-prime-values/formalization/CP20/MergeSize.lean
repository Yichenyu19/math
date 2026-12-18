import CP20.MergeCluster

/-!
# Integral bounds at the level and on its tangent direction
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NormedField K] [IsUltrametricDist K]
variable {Y : ι → PowerSeries K} {H : Finset ι}

theorem bounded_moments (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1) :
    ‖D (J Y 1) H‖ ≤ 1 ∧ ∀ j, ‖V (J Y j) (J Y 1) H‖ ≤ 1 := by
  constructor
  · apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro i hi
    rw [J,norm_inv,hc i hi,inv_one]
  intro j
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i hi
  rw [J,J,norm_div,norm_pow,hc i hi,one_pow,div_one]
  exact hy i hi j

variable [CompleteSpace K] [IsAlgClosed K] [CharP K 2] {F L : K[X]} {m : ℕ}

theorem bounded_traces (h : PeakLevel F m) (he : 2 ∣ m) (hd : L.natDegree ≤ m)
    (hL : Cap (L:PowerSeries K) 1) :
    ‖S (rev m F) m‖ ≤ 1 ∧ ‖dotP F L‖ ≤ 1 ∧ ‖dotS F L‖ ≤ 1 := by
  have hb (y : K) (hy : ‖y‖ ≤ 1) : ‖dotP F L + y*dotS F L‖ ≤ 1 := by
    rw [← h.direction he hy (hd.trans (Nat.le_succ _))]
    exact (h.fiber hy).shape.response_bound (fades_poly _) hL
  have h0 := hb 0 (by simp)
  have h1 := hb 1 norm_one.le
  simp only [zero_mul,add_zero] at h0
  simp only [one_mul] at h1
  refine ⟨?_,h0,?_⟩
  · have hz : ‖(0:K)‖ ≤ 1 := by simp
    rw [← (h.traces he hz).2]
    exact (h.fiber hz).shape.trace_bound 0
  rw [← add_sub_cancel_left (dotP F L) (dotS F L)]
  exact (minus_bound _ _).trans (max_le h1 h0)

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K 2] in
theorem unit_product {x z : K} (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1) : ‖x*z‖ ≤ 1 := by
  rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hz

theorem merge_rest (h : PeakLevel F m) (he : 2 ∣ m) (hd : L.natDegree ≤ m)
    (hL : Cap (L:PowerSeries K) 1) {d v w : K} (hu : ‖d‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖d^2*dotP F L + v*dotS F L + w*S (rev m F) m‖ ≤ 1 := by
  obtain ⟨hs,hp,hs'⟩ := bounded_traces h he hd hL
  exact (norm_add_le_max _ _).trans (max_le
    ((norm_add_le_max _ _).trans (max_le (unit_product (disc_square hu) hp)
      (unit_product hv hs'))) (unit_product hw hs))

end CP20.Tate
