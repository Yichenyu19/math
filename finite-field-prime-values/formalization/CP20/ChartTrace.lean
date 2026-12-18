import CP20.QuantitativeJet

/-!
# The infinite trace series in the separated formula
-/
noncomputable section
open Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NontriviallyNormedField K] {F : K[X]} {τ y : K} {m : ℕ}

def chartTrace (F : K[X]) (y τ : K) :=
  ((F-C y).roots.map (fun z => E τ z * (derivative F).eval z)).sum

def Tjump (F : K[X]) (y : K) (j : ℕ) :=
  ((F-C y).roots.map (fun z => z^(2^j)*(derivative F).eval z)).sum

variable [IsUltrametricDist K] [CompleteSpace K]

theorem chart_sum (ht : ‖τ‖ < 1) (l : Multiset K) (h : ∀ z ∈ l, ‖z‖ ≤ 1) (f : K → K) :
    HasSum (fun j => τ^(expQ j)*(l.map (fun z => z^(2^j)*f z)).sum)
      (l.map (fun z => E τ z * f z)).sum := by
  induction l using Multiset.induction_on with
  | empty => simp
  | @cons z l ih =>
    have hh : ‖τ^2*z‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (h _ (by simp))).trans_lt (contraction_square ht)
    simp only [Multiset.map_cons,Multiset.sum_cons,mul_add]
    simpa only [eTerm,mul_assoc] using
      ((E_sum hh).mul_right (f z)).add (ih (fun w hw => h w (by simp [hw])))

variable [IsAlgClosed K]

theorem PeakLevel.unit_roots (h : PeakLevel F m) (z : K) (hz : z ∈ F.roots) :
    ‖z‖ ≤ 1 := by
  obtain ⟨p⟩ := h.shape.factor
  rw [← h.actual,Multiset.mem_coe] at hz
  exact p.root_unit hz

theorem chart_hasSum (h : PeakLevel F m) (hy : ‖y‖ ≤ 1) (ht : ‖τ‖ < 1) :
    HasSum (fun j => τ^(expQ j)*Tjump F y j) (chartTrace F y τ) :=
  chart_sum ht _ (h.fiber hy).unit_roots _

theorem PeakLevel.response_series (h : PeakLevel F m) (G : PowerSeries K) :
    discResponse (F:PowerSeries K) G m =
      (F.roots.map (fun x => value G x*(derivative F).eval x)).sum := by
  obtain ⟨p⟩ := h.shape.factor
  rw [discResponse,variationList,← h.actual,Multiset.map_coe,Multiset.sum_coe]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  rw [PowerSeries.derivative_coe,value_poly _ (p.root_unit hx)]

theorem PeakLevel.response_add (h : PeakLevel F m) {G H : PowerSeries K}
    (hg : Fades G) (hh : Fades H) :
    discResponse (F:PowerSeries K) (G+H) m =
      discResponse (F:PowerSeries K) G m + discResponse (F:PowerSeries K) H m := by
  rw [h.response_series,h.response_series,h.response_series,← Multiset.sum_map_add]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl ?_
  intro x hx
  rw [hg.add_value hh (h.unit_roots x hx),add_mul]

theorem single_chart_response {u : K} (h : PeakLevel (singleBase F y u) m) (hu : u ≠ 0)
    (ht : ‖τ‖ < 1) :
    discResponse (singleBase F y u:PowerSeries K) (chartE τ) m = u*chartTrace F y τ := by
  rw [h.response_series,chartTrace,← single_roots hu,← Multiset.sum_map_mul_left]
  apply congrArg Multiset.sum
  refine Multiset.map_congr rfl ?_
  intro x hx
  rw [chartE_value ht (h.unit_roots _ hx),single_derivative]
  ring

end CP20.Tate
