import CP20.SecondTraceStable
import CP20.WildTraces

/-!
# Comparing the actual disc roots with the polynomial fibre F(X)=y
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] {F : K[X]} {y : K} {d : ℕ}

structure PeakLevel (F : K[X]) (d : ℕ) : Prop where
  positive : 0 < d
  degree : F.natDegree = d
  cap : Cap (F:PowerSeries K) 1
  top : ‖F.coeff d‖ = 1

theorem PeakLevel.shape (h : PeakLevel F d) : Shape (F:PowerSeries K) d 0 where
  bounded := h.cap
  top := by rw [Polynomial.coeff_coe,h.top]
  high := by
    intro i hi
    rw [Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt hi),
      norm_zero]
  vanish := fades_poly _
  small := zero_lt_one
  nonneg := le_rfl

variable [IsUltrametricDist K]

theorem PeakLevel.fiber (h : PeakLevel F d) (hy : ‖y‖ ≤ 1) :
    PeakLevel (F-Polynomial.C y) d where
  positive := h.positive
  degree := Polynomial.natDegree_sub_C.trans h.degree
  cap := by
    rw [Polynomial.coe_sub,Polynomial.coe_C]
    exact (h.cap.sub ((Cap.C _).mono hy)).mono (max_self _).le
  top := by rw [Polynomial.coeff_sub,Polynomial.coeff_C,ite_eq_right h.positive.ne',sub_zero,h.top]

theorem PeakLevel.actual (h : PeakLevel F d) :
    (↑(discRoots (F:PowerSeries K) d) : Multiset K) = F.roots := by
  have hc : ‖F.leadingCoeff‖ = 1 := by rw [Polynomial.leadingCoeff,h.degree,h.top]
  have hn := norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)
  let P := F * Polynomial.C F.leadingCoeff⁻¹
  have hm : P.Monic := Polynomial.monic_mul_C_of_leadingCoeff_mul_eq_one (mul_inv_cancel₀ hn)
  have hd : P.natDegree = d := (Polynomial.natDegree_mul_C (inv_ne_zero hn)).trans h.degree
  have hw : Distinguished (P:PowerSeries K) d := by
    refine ⟨?_,?_,?_⟩
    · rw [show P = _ from rfl,Polynomial.coe_mul,Polynomial.coe_C]
      exact h.cap.mul_unit ((Cap.C _).mono (by rw [norm_inv,hc,inv_one]))
    · rw [Polynomial.coeff_coe,← hd,hm.coeff_natDegree]
    intro n h'
    rw [Polynomial.coeff_coe,Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt h')]
  have he : (F : PowerSeries K) = (P:PowerSeries K)*C F.leadingCoeff := by
    rw [show P = _ from rfl,Polynomial.coe_mul,Polynomial.coe_C,mul_assoc,← map_mul,
      inv_mul_cancel₀ hn,map_one,mul_one]
  have hf : Fades (C F.leadingCoeff) := by rw [← Polynomial.coe_C];exact fades_poly _
  have hs := h.shape
  rw [he] at hs
  let p : Factor (F:PowerSeries K) d 0 := ⟨P,_,he,hm,hd,prepare_from_factor hs hw hf⟩
  rw [p.disc_roots]
  change P.roots = F.roots
  unfold P
  rw [mul_comm,Polynomial.roots_C_mul _ (inv_ne_zero hn)]

variable [CompleteSpace K] [IsAlgClosed K] [CharP K 2]

theorem PeakLevel.traces (h : PeakLevel F d) (he : 2 ∣ d) (hy : ‖y‖ ≤ 1) :
    discP ((F-Polynomial.C y:K[X]):PowerSeries K) d = P (rev d F) d + y*S (rev d F) d ∧
    discS ((F-Polynomial.C y:K[X]):PowerSeries K) d = S (rev d F) d := by
  let Q := F-Polynomial.C y
  let l := discRoots (Q:PowerSeries K) d
  have hl : (↑l : Multiset K) = Q.roots := (h.fiber hy).actual
  have hx (r : K) (hr : r ∈ l) :
      value (derivative (Q:PowerSeries K)) r = (Polynomial.derivative F).eval r := by
    obtain ⟨p⟩ := (h.fiber hy).shape.factor
    rw [derivative_coe,value_poly _ (p.root_unit hr),show Q = _ from rfl,
      Polynomial.derivative_sub,Polynomial.derivative_C,sub_zero]
  constructor
  · refine Eq.trans (b:=(l.map fun x => x*((Polynomial.derivative F).eval x)^2).sum)
      ?_ (P_trace hl h.degree h.positive he)
    apply congrArg List.sum
    apply List.map_congr_left
    intro r hr
    change derivTraceTerm (Q:PowerSeries K) 1 r = _
    rw [derivTraceTerm,hx _ hr,pow_one]
  refine Eq.trans (b:=(l.map fun x => (Polynomial.derivative F).eval x).sum)
    ?_ (S_trace hl h.degree h.positive he)
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  change derivTraceTerm (Q:PowerSeries K) 0 r = _
  rw [derivTraceTerm,hx _ hr,pow_zero,one_mul,zero_add,pow_one]

end CP20.Tate
