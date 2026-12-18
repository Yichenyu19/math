import CP20.PaperMergedPair

/-!
# A single separated cluster: trace and first variation of the leading level
-/
noncomputable section
open Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] {F L M : K[X]} {m : ℕ} {y u : K}

def singleBase (F : K[X]) (y u : K) := C u * F - C (u*y)

def singleCorrection (F L M : K[X]) (y u q b : K) :=
  correctionPoly (C u*F) (C u*(C q*X*L)) M (u*y) (-(u*(q*b)))

theorem single_roots (hu : u ≠ 0) (F : K[X]) (y : K) :
    (singleBase F y u).roots = (F-C y).roots := by
  rw [singleBase,map_mul,← mul_sub,roots_C_mul _ hu]

theorem single_derivative (F : K[X]) (y u z : K) :
    (derivative (singleBase F y u)).eval z = u*(derivative F).eval z := by
  rw [singleBase,derivative_sub,derivative_C,sub_zero,derivative_C_mul,eval_mul,eval_C]

theorem single_correction_eval (q b : K) (M : K[X]) {z : K}
    (hz : z ∈ (singleBase F y u).roots) :
    (singleCorrection F L M y u q b).eval z = z*(u*q*(L.eval z-b)) := by
  have h : (singleBase F y u).eval z = 0 := isRoot_of_mem_roots hz
  rw [singleBase] at h
  rw [singleCorrection,correctionPoly,eval_add,eval_mul,h,mul_zero,add_zero]
  simp only [eval_add,eval_mul,eval_C,eval_X]
  ring

variable [IsAlgClosed K] [CharP K 2]

theorem level_Tzero (hf : F.natDegree = m) (hm : 0 < m) (he : 2 ∣ m) (y : K) :
    ((F-C y).roots.map (fun z => z*(derivative F).eval z)).sum = Tzero (rev m F) m := by
  rw [← Multiset.coe_toList (F-C y).roots,Multiset.map_coe,Multiset.sum_coe]
  exact Tzero_trace (Multiset.coe_toList _) hf hm he

variable [IsUltrametricDist K] [CompleteSpace K]

theorem single_P (h : PeakLevel (singleBase F y u) m) (hu : u ≠ 0)
    (hf : PeakLevel F m) (hy : ‖y‖ ≤ 1) (he : 2 ∣ m) :
    discP (singleBase F y u:PowerSeries K) m =
      u^2*(P (rev m F) m + y*S (rev m F) m) := by
  rw [h.disc_trace,single_roots hu,← (hf.traces he hy).1,(hf.fiber hy).disc_trace]
  simp only [single_derivative,mul_pow,derivative_sub,derivative_C,sub_zero]
  simp only [← Multiset.sum_map_mul_left]
  apply congrArg Multiset.sum
  exact Multiset.map_congr rfl (fun z _ => by ring)

theorem single_response (h : PeakLevel (singleBase F y u) m) (hu : u ≠ 0)
    (hf : F.natDegree = m) (hm : 0 < m) (he : 2 ∣ m) (hd : L.natDegree ≤ m)
    (q b : K) (M : K[X]) :
    discResponse (singleBase F y u:PowerSeries K)
      (singleCorrection F L M y u q b:PowerSeries K) m =
      q*u^2*(dotP F (X*L) + y*dotS F (X*L) - b*Tzero (rev m F) m) := by
  have hL : (X*L).natDegree ≤ m+1 := by
    exact natDegree_mul_le.trans (by rw [natDegree_X];omega)
  rw [h.disc_response]
  let f := fun z => q*u^2*((X*L).eval z*(derivative F).eval z - b*(z*(derivative F).eval z))
  have h1 : (singleBase F y u).roots.map (fun z =>
      (singleCorrection F L M y u q b).eval z * (derivative (singleBase F y u)).eval z) =
      (singleBase F y u).roots.map f := by
    refine Multiset.map_congr rfl ?_
    intro z hz
    rw [single_correction_eval q b M hz,single_derivative]
    unfold f;rw [eval_mul,eval_X];ring
  rw [h1,single_roots hu]
  unfold f
  rw [Multiset.sum_map_mul_left,Multiset.sum_map_sub,Multiset.sum_map_mul_left,
    level_Tzero hf hm he,← affine_direction hf hm he hL y]
  rfl

end CP20.Tate
