import CP20.MergeResponse

/-!
# The two leading terms in the merged-cluster Artin–Schreier statistic
-/
noncomputable section
open Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] {F D M : K[X]} {m : ℕ} {δ y u : K}

def mergeBase (F : K[X]) (δ y u : K) := C u * F.comp (twoCentre δ) - C (u*y)
def mergeCorrection (F D M : K[X]) (δ y u q b : K) :=
  correctionPoly (C u*F.comp (twoCentre δ)) (C u*(C q*X*D.comp (twoCentre δ))) M
    (u*y) (-(u*(q*b)))

theorem merge_roots (hu : u ≠ 0) (F : K[X]) (δ y : K) :
    (mergeBase F δ y u).roots = ((F-C y).comp (twoCentre δ)).roots := by
  rw [mergeBase,map_mul,← mul_sub,roots_C_mul _ hu,sub_comp,C_comp]

variable [CharP K 2]

theorem merge_derivative (F : K[X]) (δ y u z : K) :
    (derivative (mergeBase F δ y u)).eval z =
      u*(δ^2*(derivative F).eval ((twoCentre δ).eval z)) := by
  rw [mergeBase,derivative_sub,derivative_C,sub_zero,derivative_C_mul,
    derivative_comp,centre_derivative,eval_mul,eval_C,eval_mul,eval_C,eval_comp]

omit [CharP K 2] in
theorem merge_correction_eval (q b : K) (M : K[X]) {z : K}
    (hz : z ∈ (mergeBase F δ y u).roots) :
    (mergeCorrection F D M δ y u q b).eval z =
      z*(u*q*(D.eval ((twoCentre δ).eval z)-b)) := by
  have h : (mergeBase F δ y u).eval z = 0 := isRoot_of_mem_roots hz
  rw [mergeBase] at h
  rw [mergeCorrection,correctionPoly,eval_add,eval_mul,h,mul_zero,add_zero]
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_comp]
  ring

variable [IsAlgClosed K] [IsUltrametricDist K] [CompleteSpace K]

theorem merge_P (h : PeakLevel (mergeBase F δ y u) (2*m)) (hu : u ≠ 0)
    (hf : F.natDegree = m) (hm : 0 < m) (he : 2 ∣ m) :
    discP (mergeBase F δ y u:PowerSeries K) (2*m) = δ^6 * u^2 * (S (rev m F) m)^2 := by
  rw [h.disc_trace,merge_roots hu]
  simp only [merge_derivative]
  rw [centre_trace δ (F-C y) (fun r => (u*(δ^2*(derivative F).eval r))^2)]
  simp only [mul_pow,Multiset.sum_map_mul_left,trace_base_square,slope_trace hf hm he]
  ring

theorem merge_response (h : PeakLevel (mergeBase F δ y u) (2*m)) (hu : u ≠ 0)
    (hf : F.natDegree = m) (hm : 0 < m) (he : 2 ∣ m) (hd : D.natDegree ≤ m+1)
    (q b : K) (M : K[X]) :
    discResponse (mergeBase F δ y u:PowerSeries K)
      (mergeCorrection F D M δ y u q b:PowerSeries K) (2*m) =
      q*δ^4*u^2*(dotP F D + y*dotS F D - b*S (rev m F) m) := by
  rw [h.disc_response]
  let f := fun r => (u*q*(D.eval r-b))*(u*(δ^2*(derivative F).eval r))
  have h1 : (mergeBase F δ y u).roots.map (fun z =>
      (mergeCorrection F D M δ y u q b).eval z * (derivative (mergeBase F δ y u)).eval z) =
      (mergeBase F δ y u).roots.map (fun z => z*f ((twoCentre δ).eval z)) := by
    refine Multiset.map_congr rfl ?_
    intro z hz
    rw [merge_correction_eval q b M hz,merge_derivative,mul_assoc]
  rw [h1,merge_roots hu,centre_trace]
  have h2 : f = fun r => (q*u^2*δ^2)*(D.eval r*(derivative F).eval r -
      b*(derivative F).eval r) := by
    funext r;unfold f;ring
  rw [h2,Multiset.sum_map_mul_left,Multiset.sum_map_sub,Multiset.sum_map_mul_left,
    ← affine_direction hf hm he hd y,← slope_trace hf hm he y]
  unfold directionAt slopeTrace
  ring

end CP20.Tate
