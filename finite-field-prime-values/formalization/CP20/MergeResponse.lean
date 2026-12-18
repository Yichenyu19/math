import CP20.MergeRoots

/-!
# Root-sum expressions for the intercept and slope of the first variation
-/
noncomputable section
open Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] {F D : K[X]} {m : ℕ} {y : K}

def slopeTrace (F : K[X]) (y : K) :=
  ((F-C y).roots.map (fun r => (derivative F).eval r)).sum

def directionAt (F D : K[X]) (y : K) :=
  ((F-C y).roots.map (fun r => D.eval r*(derivative F).eval r)).sum

def dotP (F D : K[X]) := directionAt F D 0
def dotS (F D : K[X]) := directionAt F D 1 - directionAt F D 0

variable [IsAlgClosed K] [CharP K 2]

theorem slope_trace (hf : F.natDegree = m) (hm : 0 < m) (he : 2 ∣ m) (y : K) :
    slopeTrace F y = S (rev m F) m := by
  have h := S_trace (Multiset.coe_toList (F-C y).roots) hf hm he
  rw [slopeTrace,← Multiset.coe_toList (F-C y).roots,Multiset.map_coe,Multiset.sum_coe]
  exact h

theorem affine_direction (hf : F.natDegree = m) (hm : 0 < m) (he : 2 ∣ m)
    (hd : D.natDegree ≤ m+1) (y : K) :
    directionAt F D y = dotP F D + y*dotS F D := by
  obtain ⟨a,c,h⟩ := affine_response hf he hm hd
  have heq (z : K) : directionAt F D z = a+z*c := by
    rw [directionAt,← Multiset.coe_toList (F-C z).roots,Multiset.map_coe,Multiset.sum_coe,
      ← h _ _ (Multiset.coe_toList _)]
    simp only [evalSum,eval_mul]
  rw [dotP,dotS,heq,heq,heq]
  ring

omit [IsAlgClosed K] in
theorem trace_base_square (F : K[X]) (y : K) :
    ((F-C y).roots.map (fun r => ((derivative F).eval r)^2)).sum =
    (slopeTrace F y)^2 := by
  rw [slopeTrace,← frobenius_def,map_multiset_sum,Multiset.map_map]
  rfl

variable [IsUltrametricDist K] [CompleteSpace K]

omit [CharP K 2] in
theorem PeakLevel.disc_trace (h : PeakLevel F m) :
    discP (F:PowerSeries K) m = (F.roots.map (fun x => x*((derivative F).eval x)^2)).sum := by
  obtain ⟨p⟩ := h.shape.factor
  rw [discP,traceList,← h.actual,Multiset.map_coe,Multiset.sum_coe]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  rw [derivTraceTerm,PowerSeries.derivative_coe,value_poly _ (p.root_unit hx),pow_one]

omit [CharP K 2] in
theorem PeakLevel.disc_response (h : PeakLevel F m) (G : K[X]) :
    discResponse (F:PowerSeries K) (G:PowerSeries K) m =
      (F.roots.map (fun x => G.eval x*(derivative F).eval x)).sum := by
  obtain ⟨p⟩ := h.shape.factor
  rw [discResponse,variationList,← h.actual,Multiset.map_coe,Multiset.sum_coe]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  rw [PowerSeries.derivative_coe,value_poly _ (p.root_unit hx),value_poly _ (p.root_unit hx)]

theorem PeakLevel.direction (h : PeakLevel F m) (he : 2 ∣ m) (hy : ‖y‖ ≤ 1)
    (hd : D.natDegree ≤ m+1) :
    discResponse ((F-C y:K[X]):PowerSeries K) (D:PowerSeries K) m =
      dotP F D + y*dotS F D := by
  rw [(h.fiber hy).disc_response,derivative_sub,derivative_C,sub_zero,
    ← affine_direction h.degree h.positive he hd y]
  rfl

end CP20.Tate
