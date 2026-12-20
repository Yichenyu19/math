import CP20.NearTrace

/-!
# Transfer polynomial trace estimates to prepared restricted series
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] {A B : PowerSeries K} {U W : K[X]}
variable {b η θ : ℝ} {d : ℕ} {x : K} {l : List K}

def variationList (A E : PowerSeries K) (l : List K) :=
  (l.map fun r => value E r * value (derivative A) r).sum

variable [IsUltrametricDist K]

theorem Factor.fades (p : Factor A d η) : Fades A := by
  rw [p.equation];exact (fades_poly p.poly).mul p.prepared.vanish

theorem Factor.stable (p : Factor A d η) (q : Factor B d θ) (he : Cap (B-A) b) :
    Cap ((q.poly:PowerSeries K) - (p.poly:PowerSeries K)) b ∧
    Cap (q.unitSeries - p.unitSeries) b := by
  apply linear_stability p.prepared q.prepared.monic (q.prepared.monic.diff p.prepared.monic)
    (q.prepared.vanish.sub p.prepared.vanish) he.nonneg
  rw [show ((q.poly:PowerSeries K) - (p.poly:PowerSeries K))*p.unitSeries +
      (q.poly:PowerSeries K)*(q.unitSeries - p.unitSeries) =
      (q.poly:PowerSeries K)*q.unitSeries - (p.poly:PowerSeries K)*p.unitSeries by ring,
    ← q.equation,← p.equation]
  exact he

omit [IsUltrametricDist K] in
theorem Factor.approx_unit (p : Factor A d η) (h : 0 < b) :
    ∃ U : K[X], Cap (U:PowerSeries K) 1 ∧ Cap (p.unitSeries - (U:PowerSeries K)) b := by
  obtain ⟨N,hN⟩ := p.prepared.vanish.truncated 0 b h
  exact ⟨trunc (0+N+1) p.unitSeries,cap_of_trunc p.prepared.bounded _,(hN N le_rfl).flip⟩

variable [CompleteSpace K]

theorem Factor.unit_near (p : Factor A d η) (hx : ‖x‖ ≤ 1)
    (hu : Cap (p.unitSeries - (U:PowerSeries K)) b) :
    Near b (value p.unitSeries x) (U.eval x) := by
  rw [← value_poly U hx]
  exact p.prepared.vanish.near (fades_poly U) hu hx

theorem Factor.deriv_near (p : Factor A d η) (hx : x ∈ p.poly.roots)
    (hw : Cap (W:PowerSeries K) 1)
    (he : Cap ((p.poly:PowerSeries K) - (W:PowerSeries K)) b)
    (hu : Cap (p.unitSeries - (U:PowerSeries K)) b) :
    Near b (value (derivative A) x) ((Polynomial.derivative W).eval x * U.eval x) := by
  have hx' := ((p.roots _).mp hx).1
  have h1 := he.deriv
  rw [map_sub,derivative_coe,derivative_coe] at h1
  have h2 := hw.deriv
  rw [derivative_coe] at h2
  rw [p.at_root hx]
  exact (h1.poly_near hx').prod (p.unit_near hx' hu) (h2.poly_bound hx')
    (p.prepared.value_unit hx').le

theorem Factor.variable_at (p : Factor A d η) (q : Factor B d θ) (hx : x ∈ p.poly.roots) :
    value (B-A) x = (q.poly.eval x - p.poly.eval x) * value q.unitSeries x := by
  obtain ⟨hx',hs⟩ := (p.roots _).mp hx
  have hr := (Polynomial.mem_roots p.monic.ne_zero).mp hx
  rw [q.fades.sub_value p.fades hx',show value A x = 0 from hs.tsum_eq,sub_zero,show p.poly.eval x = 0 from hr,sub_zero,
    congrArg (fun T => value T x) q.equation,q.prepared.vanish.poly_mul hx']

variable [CharP K 2]

theorem Factor.trace_near (p : Factor A d η) (hl : (↑l : Multiset K) = p.poly.roots)
    (hw : Cap (W:PowerSeries K) 1)
    (he : Cap ((p.poly:PowerSeries K) - (W:PowerSeries K)) b)
    (hu : Cap (p.unitSeries - (U:PowerSeries K)) b) :
    Near (b^2) (traceList A 1 l) (evalSum l (tracePoly W U)) := by
  apply Near.sum (sq_nonneg _)
  intro x hx
  have hx' : x ∈ p.poly.roots := by rw [← hl];exact Multiset.mem_coe.mpr hx
  rw [derivTraceTerm,pow_one,tracePoly,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_pow,
    Polynomial.eval_mul]
  exact (p.deriv_near hx' hw he hu).square.unit_left ((p.roots _).mp hx').1

end CP20.Tate
