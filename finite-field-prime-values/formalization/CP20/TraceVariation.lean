import CP20.FactorApprox

/-!
# First variation of P with a sharp Gauss quadratic remainder
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {A B : PowerSeries K} {U : K[X]} {b η θ : ℝ} {d : ℕ} {l t : List K}

theorem Factor.response_near (p : Factor A d η) (q : Factor B d θ)
    (hl : (↑l : Multiset K) = p.poly.roots)
    (he : Cap ((q.poly:PowerSeries K) - (p.poly:PowerSeries K)) b)
    (hu : Cap (U:PowerSeries K) 1)
    (h1 : Cap (p.unitSeries - (U:PowerSeries K)) b)
    (h2 : Cap (q.unitSeries - (U:PowerSeries K)) b) :
    Near (b^2) (variationList A (B-A) l) (evalSum l (responsePoly p.poly q.poly U)) := by
  apply Near.sum (sq_nonneg _)
  intro x hx
  have hm : x ∈ p.poly.roots := by rw [← hl];exact Multiset.mem_coe.mpr hx
  have hx' := ((p.roots _).mp hm).1
  have hh := (q.unit_near hx' h2).prod (p.unit_near hx' h1) (hu.poly_bound hx')
    (p.prepared.value_unit hx').le
  have hd := p.prepared.monic.bounded.deriv
  rw [derivative_coe] at hd
  have hw : ‖q.poly.eval x-p.poly.eval x‖ ≤ b := he.poly_near hx'
  have hh' := (hh.unit_left (hd.poly_bound hx')).mul_left hw
  rw [p.variable_at q hm,p.at_root hm,responsePoly,Polynomial.eval_mul,Polynomial.eval_mul,
    Polynomial.eval_sub,Polynomial.eval_pow,sq]
  convert hh' using 1 <;> ring

variable [CharP K 2] [IsAlgClosed K]

theorem Factor.first_variation_pos (p : Factor A d η) (q : Factor B d θ)
    (hl : (↑l : Multiset K) = p.poly.roots) (ht : (↑t : Multiset K) = q.poly.roots)
    (hd : 0 < d) (he : 2 ∣ d) (hb : 0 < b) (h : Cap (B-A) b) :
    ‖traceList B 1 t - traceList A 1 l - variationList A (B-A) l‖ ≤ b^2 := by
  obtain ⟨U,hu,h1⟩ := p.approx_unit hb
  obtain ⟨hw,hq⟩ := p.stable q h
  have h2 := hq.chain h1
  have hp : Cap ((p.poly:PowerSeries K)-(p.poly:PowerSeries K)) b := by
    rw [sub_self];exact Cap.zero hb.le
  have cw := p.prepared.monic.bounded
  have cv := q.prepared.monic.bounded
  have h3 := q.trace_near ht cw hw h2
  have h4 := p.trace_near hl cw hp h1
  have h5 := p.response_near q hl hw hu h1 h2
  have h6 : Near (b^2) (evalSum t (tracePoly p.poly U) - evalSum l (tracePoly p.poly U))
      (evalSum l (responsePoly p.poly q.poly U)) :=
    polynomial_response hl ht hd he p.degree q.degree p.monic q.monic cw cv hw hu
  exact ((h3.sub h4).trans h6).trans h5.symm

theorem Factor.first_variation (p : Factor A d η) (q : Factor B d θ)
    (hl : (↑l : Multiset K) = p.poly.roots) (ht : (↑t : Multiset K) = q.poly.roots)
    (hd : 0 < d) (he : 2 ∣ d) (h : Cap (B-A) b) :
    ‖traceList B 1 t - traceList A 1 l - variationList A (B-A) l‖ ≤ b^2 := by
  rcases eq_or_lt_of_le h.nonneg with hb|hb
  · subst b
    have hw : q.poly = p.poly :=
      Polynomial.coe_injective K (cap_eq (p.stable q h).1)
    have hp : t.Perm l := Multiset.coe_eq_coe.mp (by rw [hl,ht,hw])
    have ha := cap_eq h
    subst B
    rw [traceList,traceList,(hp.map _).sum_eq,sub_self,sub_self]
    simp [variationList,value]
  exact p.first_variation_pos q hl ht hd he hb h

end CP20.Tate
