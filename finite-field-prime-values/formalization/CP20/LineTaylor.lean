import CP20.DiscLine

/-!
# Taylor remainders and the genuine first derivative on a test line
-/
noncomputable section
open PowerSeries Finset Filter Topology
namespace CP20.Tate
variable {K : Type} [NormedField K] [IsUltrametricDist K] {A : PowerSeries K}
variable {f : K → K} {x : K} {k : ℕ} {b : ℝ}

theorem LineSeries.tail (h : LineSeries A f) (hx : ‖x‖ ≤ 1)
    (hc : ∀ n, k ≤ n → ‖coeff n A‖ ≤ b) :
    ‖f x - ∑ i ∈ range k, coeff i A*x^i‖ ≤ b*‖x‖^k := by
  have hb : 0 ≤ b := (norm_nonneg (coeff k A)).trans (hc k le_rfl)
  have hs : HasSum (fun i => coeff (i+k) A * x^(i+k))
      (f x - ∑ i ∈ range k, coeff i A*x^i) :=
    (hasSum_nat_add_iff' (f:=fun i => coeff i A * x^i) k).mpr (h.sums x hx)
  have hg (i : ℕ) : ‖coeff (i+k) A * x^(i+k)‖ ≤ b*‖x‖^k := by
    rw [norm_mul,norm_pow]
    have hp : ‖x‖^(i+k) ≤ ‖x‖^k := pow_le_pow_of_le_one (norm_nonneg x) hx (Nat.le_add_left k i)
    exact mul_le_mul (hc _ (Nat.le_add_left k i)) hp (pow_nonneg (norm_nonneg x) _) hb
  exact Disc.norm_hasSum hs (mul_nonneg hb (pow_nonneg (norm_nonneg x) k)) hg

omit [IsUltrametricDist K] in
theorem LineSeries.zero (h : LineSeries A f) : coeff 0 A = f 0 := by
  have hh := h.sums 0 (by simp)
  have hz : HasSum (fun i => coeff i A*(0:K)^i) (coeff 0 A*(0:K)^0) := by
    apply hasSum_single
    intro i hi
    rw [zero_pow hi,mul_zero]
  simpa only [pow_zero,mul_one] using hz.unique hh

theorem LineSeries.second (h : LineSeries A f) (hx : ‖x‖ ≤ 1)
    (hc : ∀ n, 2 ≤ n → ‖coeff n A‖ ≤ b) :
    ‖f x - f 0 - x*coeff 1 A‖ ≤ b*‖x‖^2 := by
  have hh := h.tail hx hc
  rw [show 2 = 1+1 from rfl,sum_range_succ,sum_range_one,pow_zero,mul_one,h.zero,pow_one,
    mul_comm _ x,← sub_sub] at hh
  exact hh

theorem LineSeries.first (h : LineSeries A f) (hx : ‖x‖ ≤ 1)
    (hc : ∀ n, 1 ≤ n → ‖coeff n A‖ ≤ b) : ‖f x - f 0‖ ≤ b*‖x‖ := by
  have hh := h.tail hx hc
  rwa [sum_range_one,pow_zero,mul_one,h.zero,pow_one] at hh

end CP20.Tate

namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {A : PowerSeries K} {f : K → K}

theorem LineSeries.directional (h : LineSeries A f) : HasDerivAt f (coeff 1 A) (0:K) := by
  rw [hasDerivAt_iff_tendsto,Metric.tendsto_nhds]
  intro ε hε
  rw [Metric.eventually_nhds_iff]
  refine ⟨min 1 ε,lt_min zero_lt_one hε,?_⟩
  intro t ht
  rw [dist_zero_right,lt_min_iff] at ht
  simp only [sub_zero,smul_eq_mul,Real.dist_eq]
  rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _))]
  by_cases hz : t = 0
  · rw [hz,norm_zero,inv_zero,zero_mul];exact hε
  apply lt_of_le_of_lt _ ht.2
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hz),← sq]
  simpa only [one_mul] using h.second ht.1.le (fun n _ => h.integral n)

end CP20.Tate
