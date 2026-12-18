import CP20.MergeResponse
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The two polynomial trace derivatives in the merged formula
-/
noncomputable section
open Polynomial Filter
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2] {F D : K[X]} {m : ℕ} {y t : K}

omit [IsAlgClosed K] [CharP K 2] [CompleteSpace K] in
theorem PeakLevel.small_move (h : PeakLevel F m) (hd : D.natDegree ≤ m)
    (hD : Cap (D:PowerSeries K) 1) (ht : ‖t‖ < 1) : PeakLevel (F+C t*D) m := by
  have hx := h.shape.perturbed ((fades_poly D).scale t) ((Cap.C t).mul_unit hD) ht
  have hc : ‖(F+C t*D).coeff m‖ = 1 := by
    rw [← coeff_coe,coe_add,coe_mul,coe_C];exact hx.top
  refine ⟨h.positive,le_antisymm ?_ (le_natDegree_of_ne_zero
    (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero))),?_,hc⟩
  · exact (natDegree_add_le _ _).trans (max_le h.degree.le ((natDegree_C_mul_le _ _).trans hd))
  rw [coe_add,coe_mul,coe_C];exact hx.bounded

theorem PeakLevel.hasDeriv_trace (h : PeakLevel F m) (he : 2 ∣ m) (hy : ‖y‖ ≤ 1)
    (hd : D.natDegree ≤ m) (hD : Cap (D:PowerSeries K) 1) :
    HasDerivAt (fun t => P (rev m (F+C t*D)) m + y*S (rev m (F+C t*D)) m)
      (dotP F D + y*dotS F D) 0 := by
  have hh := (h.fiber hy).shape.directional h.positive he (fades_poly D)
  rw [h.direction he hy (hd.trans (Nat.le_succ _))] at hh
  apply hh.congr_of_eventuallyEq
  rw [EventuallyEq,Metric.eventually_nhds_iff]
  refine ⟨1,zero_lt_one,?_⟩
  intro t ht
  rw [dist_zero_right] at ht
  have hs := (h.small_move hd hD ht).traces he hy
  rw [← hs.1,coe_sub,coe_add,coe_mul,coe_C,coe_sub,add_sub_right_comm]

theorem PeakLevel.hasDeriv_P_S (h : PeakLevel F m) (he : 2 ∣ m)
    (hd : D.natDegree ≤ m) (hD : Cap (D:PowerSeries K) 1) :
    HasDerivAt (fun t => P (rev m (F+C t*D)) m) (dotP F D) 0 ∧
    HasDerivAt (fun t => S (rev m (F+C t*D)) m) (dotS F D) 0 := by
  have hp := h.hasDeriv_trace he (show ‖(0:K)‖ ≤ 1 by simp) hd hD
  simp only [zero_mul,add_zero] at hp
  have hs := (h.hasDeriv_trace he (show ‖(1:K)‖ ≤ 1 by simp) hd hD).sub hp
  simp only [one_mul,Pi.sub_def,add_sub_cancel_left] at hs
  exact ⟨hp,hs⟩

end CP20.Tate
