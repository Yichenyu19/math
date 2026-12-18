import CP20.DiscEvaluation
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Disc factors, including the derivative on their entire root multiset
-/
noncomputable section
open IsUltrametricDist PowerSeries Filter Topology Finset
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] {A B U W : PowerSeries K} {P : K[X]}
variable {x y c : K} {d : ℕ} {η : ℝ}

structure Factor (A : PowerSeries K) (d : ℕ) (η : ℝ) where
  poly : K[X]
  unitSeries : PowerSeries K
  equation : A = (poly:PowerSeries K)*unitSeries
  monic : poly.Monic
  degree : poly.natDegree = d
  prepared : Prepared (poly:PowerSeries K) unitSeries d η

variable [IsUltrametricDist K]

theorem Fades.deriv (ha : Fades A) : Fades (derivative A) := by
  have hh := (tendsto_zero_iff_norm_tendsto_zero.mp ha).comp (tendsto_add_atTop_nat 1)
  apply squeeze_zero_norm _ hh
  intro i
  change ‖coeff i (derivative A)‖ ≤ ‖coeff (i+1) A‖
  rw [coeff_derivative,norm_mul,← Nat.cast_succ]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one K _)

theorem Cap.deriv {b : ℝ} (ha : Cap A b) : Cap (derivative A) b := by
  intro i
  rw [coeff_derivative,norm_mul,← Nat.cast_succ]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one K _)).trans (ha _)

theorem Factor.unique (h h' : Factor A d η) : h'.poly = h.poly ∧ h'.unitSeries = h.unitSeries := by
  obtain ⟨hp,hu⟩ := h.prepared.unique h'.prepared (h'.equation.symm.trans h.equation)
  refine ⟨?_,hu⟩
  ext i
  simpa only [Polynomial.coeff_coe] using congrArg (coeff i) hp

variable [CompleteSpace K]

theorem Shape.factor [IsAlgClosed K] (h : Shape A d η) : Nonempty (Factor A d η) := by
  obtain ⟨W,U,hW,hU⟩ := h.prepare
  obtain ⟨P,rfl,hm,hd⟩ := hW.monic.polynomial
  exact ⟨⟨P,U,hU,hm,hd,hW⟩⟩

theorem Fades.add_value (ha : Fades A) (hb : Fades B) (hx : ‖x‖ ≤ 1) :
    value (A+B) x = value A x + value B x := by
  have hh := (ha.sum hx).add (hb.sum hx)
  simpa only [value,map_add,add_mul] using hh.tsum_eq

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem value_C (c x : K) : value (C c) x = c := by
  unfold value
  rw [tsum_eq_single 0]
  · rw [coeff_zero_C,pow_zero,mul_one]
  intro i hi
  rw [coeff_C,ite_eq_right hi,zero_mul]

theorem Factor.roots (h : Factor A d η) (x : K) :
    x ∈ h.poly.roots ↔ ‖x‖ ≤ 1 ∧ HasSum (fun n => coeff n A*x^n) 0 := by
  rw [Polynomial.mem_roots h.monic.ne_zero]
  exact h.prepared.zeros h.equation x

theorem Factor.product_deriv (h : Factor A d η) (hx : ‖x‖ ≤ 1) :
    value (derivative A) x = h.poly.eval x * value (derivative h.unitSeries) x +
      (Polynomial.derivative h.poly).eval x * value h.unitSeries x := by
  have he := congrArg derivative h.equation
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_coe,
    mul_comm h.unitSeries] at he
  have hu := h.prepared.vanish
  rw [he,((fades_poly h.poly).mul hu.deriv).add_value
    ((fades_poly (Polynomial.derivative h.poly)).mul hu) hx,
    hu.deriv.poly_mul hx,hu.poly_mul hx]

theorem Factor.at_root (h : Factor A d η) (hx : x ∈ h.poly.roots) :
    value (derivative A) x = (Polynomial.derivative h.poly).eval x * value h.unitSeries x := by
  have hr := (Polynomial.mem_roots h.monic.ne_zero).mp hx
  rw [h.product_deriv ((h.roots x).mp hx).1,show h.poly.eval x = 0 from hr,zero_mul,zero_add]

theorem Factor.simple (h : Factor A d η) (hd : derivative A = C c) (hc : c ≠ 0) :
    h.poly.roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  rw [Polynomial.count_roots]
  by_contra! hh
  obtain ⟨h1,h2⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot h.monic.ne_zero).mp hh
  have he := h.at_root ((Polynomial.mem_roots h.monic.ne_zero).mpr h1)
  rw [hd,value_C,show (Polynomial.derivative h.poly).eval z = 0 from h2,zero_mul] at he
  exact hc he

end CP20.Tate
