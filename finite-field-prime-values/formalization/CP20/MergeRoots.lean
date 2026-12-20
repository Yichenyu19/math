import CP20.PaperPairTube

/-!
# Multiset trace through the quadratic map, including its inseparable limit
-/
noncomputable section
open Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] [IsAlgClosed K]
variable {F B : K[X]}

theorem roots_fibres (hB : 0 < B.natDegree) (F : K[X]) :
    (F.comp B).roots = F.roots.bind (fun r => (B-C r).roots) := by
  by_cases hf : F = 0
  · simp [hf]
  have he : ((F.roots.map (fun r => X-C r)).prod).comp B =
      (F.roots.map (fun r => B-C r)).prod := by
    change compRingHom B _ = _
    rw [map_multiset_prod,Multiset.map_map]
    have he' : compRingHom B ∘ (fun r => X-C r) = fun r => B-C r := by
      funext x
      change (X-C x).comp B = _
      rw [sub_comp,X_comp,C_comp]
    rw [he']
  have h0 : 0 ∉ F.roots.map (fun r => B-C r) := by
    intro hz
    obtain ⟨r,_,hr⟩ := Multiset.mem_map.mp hz
    rw [sub_eq_zero.mp hr,natDegree_C] at hB;omega
  conv_lhs => rw [(IsAlgClosed.splits F).eq_prod_roots,mul_comp,C_comp,he]
  rw [roots_C_mul _ (leadingCoeff_ne_zero.mpr hf),roots_multiset_prod _ h0,Multiset.bind_map]

theorem trace_fibres (hB : 0 < B.natDegree) (F : K[X]) (f : K → K → K) :
    ((F.comp B).roots.map (fun z => f (B.eval z) z)).sum =
      (F.roots.map (fun r => ((B-C r).roots.map (f r)).sum)).sum := by
  rw [roots_fibres hB,Multiset.map_bind,Multiset.sum_bind]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl ?_
  intro r _
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl ?_
  intro z hz
  have h : (B-C r).eval z = 0 := isRoot_of_mem_roots hz
  rw [eval_sub,eval_C,sub_eq_zero] at h
  rw [h]

variable [CharP K 2]

theorem centre_sum (δ r : K) : (twoCentre δ-C r).roots.sum = δ^2 := by
  have hd : (twoCentre δ-C r).natDegree = 2 :=
    natDegree_sub_C.trans (centre_degree _)
  have hm : (twoCentre δ-C r).Monic := by
    rw [Monic,leadingCoeff,hd,coeff_sub,coeff_C,ite_eq_right (by decide),sub_zero,
      ← centre_degree δ,(centre_monic δ).coeff_natDegree]
  rw [← CharTwo.neg_eq (twoCentre δ-C r).roots.sum,
    ← (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic hm,
    nextCoeff_of_natDegree_pos (by omega),hd,show 2-1 = 1 by rfl,coeff_sub,coeff_C,
    ite_eq_right (by decide),sub_zero,twoCentre,coeff_add,coeff_X_pow,ite_eq_right (by decide),
    zero_add,coeff_C_mul_X,ite_eq_left rfl]

theorem centre_trace (δ : K) (F : K[X]) (f : K → K) :
    ((F.comp (twoCentre δ)).roots.map (fun z => z*f ((twoCentre δ).eval z))).sum =
      δ^2*(F.roots.map f).sum := by
  rw [trace_fibres (show 0 < (twoCentre δ).natDegree by rw [centre_degree];decide)
    F (fun r z => z*f r),← Multiset.sum_map_mul_left]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl ?_
  intro r _
  rw [Multiset.sum_map_mul_right,Multiset.map_id',centre_sum]

omit [IsAlgClosed K] in
theorem centre_derivative (δ : K) : derivative (twoCentre δ) = C (δ^2) := by
  rw [twoCentre,derivative_add,derivative_X_pow,derivative_C_mul,derivative_X,
    mul_one,CharP.cast_eq_zero K 2,map_zero,zero_mul,zero_add]

end CP20.Tate
