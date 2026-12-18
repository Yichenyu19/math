import CP20.TraceSign

/-!
# The exact second difference of the Möbius product

For the triple and matroid family of §2 an unbalanced collection of
indices has a nontrivial coefficient. At matched degrees one can
therefore choose the leading coefficient of the second shift so that the
four-point product is −1 uniformly throughout the derivative stratum.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Quadratic
open Roots
variable {K L ι : Type} [Field K] [Fintype K] [CharP K 2] [Field L] [CharP L 2]

def multiplier (d γ β a : K) : K := d^4 * (β^3*a/γ^4)^2

omit [Fintype K] [CharP K 2] in
theorem multiplier_ne_zero {d γ β a : K} (hd : d ≠ 0) (hγ : γ ≠ 0)
    (hb : β ≠ 0) (ha : a ≠ 0) : multiplier d γ β a ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hd)
    (pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ hb) ha) (pow_ne_zero _ hγ)))

omit [Fintype K] [CharP K 2] in
theorem multiplier_eq (d γ β a b : K) :
    multiplier d γ β a * b^4 = d^4 * (β^3*a*b^2/γ^4)^2 := by
  unfold multiplier
  ring

omit [Fintype K] [CharP K 2] in
theorem four_mapped [Algebra K L] [IsAlgClosed L] {F u v : K[X]}
    (h0 : F.derivative ≠ 0) (u0 : u ≠ 0) (huv : u.natDegree < v.natDegree)
    (hv : v.natDegree < F.natDegree) (hu' : u.derivative = 0) (hv' : v.derivative = 0)
    (he : 2 + 3*F.derivative.natDegree + u.natDegree + 2*v.natDegree = 4*F.natDegree) :
    fourMoment (F.map (algebraMap K L)) (u.map (algebraMap K L)) (v.map (algebraMap K L)) =
      algebraMap K L (F.derivative.leadingCoeff^3 * u.leadingCoeff * v.leadingCoeff^2 /
        F.leadingCoeff^4) := by
  let φ := algebraMap K L
  have h := four_moment_top (F := F.map φ) (u := u.map φ) (v := v.map φ)
    (by rw [derivative_map]; exact Polynomial.map_ne_zero h0)
    (Polynomial.map_ne_zero u0) (by rwa [natDegree_map,natDegree_map])
    (by rwa [natDegree_map,natDegree_map]) (by rw [derivative_map,hu',Polynomial.map_zero])
    (by rw [derivative_map,hv',Polynomial.map_zero])
    (by simpa only [derivative_map,natDegree_map])
  have hf : F ≠ 0 := fun h => h0 (by rw [h,derivative_zero])
  rw [_root_.map_div₀,eq_div_iff (pow_ne_zero 4 (leadingCoeff_ne_zero.mpr hf) |>
    fun hh => (map_ne_zero_iff φ φ.injective).mpr hh),mul_comm]
  simp only [derivative_map,leadingCoeff_map] at h
  simpa only [_root_.map_pow,_root_.map_mul,φ] using h

variable [Fintype ι]

theorem four_sign_at (L : Type) [Field L] [CharP L 2] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] {c : ι → K} (hc : ∀ i, c i ≠ 0)
    {F u v : K[X]} (hu : u.natDegree < F.natDegree) (hv : v.natDegree < F.natDegree) :
    SignAt K ((algebraMap K L (∑ i, (c i)⁻¹))^4 *
      (fourMoment (F.map (algebraMap K L)) (u.map (algebraMap K L)) (v.map (algebraMap K L)))^2)
      (tupleSign c F * tupleSign c (F+u) * (tupleSign c (F+v) * tupleSign c (F+v+u))) := by
  have hu1 := (lt_shift hu).1
  have hv1 := (lt_shift hv).1
  have hh := (lt_shift (show u.natDegree < (F+v).natDegree by omega)).1
  have h := ((sign_at L hc (F:=F) (by omega)).mul (sign_at L hc (F:=F+u) (by omega))).mul
      ((sign_at L hc (F:=F+v) (by omega)).mul (sign_at L hc (F:=F+v+u) (by omega)))
  have hadd (a b c : L) : a+b+(a+c) = b+c := by
    rw [add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]
  rw [hh,hu1,hv1,hadd,hadd] at h
  rw [fourMoment,CharTwo.add_sq,CharTwo.add_sq,CharTwo.add_sq,
    mul_add,mul_add,mul_add]
  simpa only [Polynomial.map_add] using h

theorem four_flip {c : ι → K} (hc : ∀ i, c i ≠ 0)
    {F u v : K[X]} (h0 : F.derivative ≠ 0) (u0 : u ≠ 0) (huv : u.natDegree < v.natDegree)
    (hv : v.natDegree < F.natDegree) (hu' : u.derivative = 0) (hv' : v.derivative = 0)
    (he : 2 + 3*F.derivative.natDegree + u.natDegree + 2*v.natDegree = 4*F.natDegree)
    (ha : ∀ x : K, x^2+x ≠ multiplier (∑ i, (c i)⁻¹)
      F.leadingCoeff F.derivative.leadingCoeff u.leadingCoeff * v.leadingCoeff ^ 4) :
    tupleSign c F * tupleSign c (F+u) * (tupleSign c (F+v) * tupleSign c (F+v+u)) = -1 := by
  have h := four_sign_at (AlgebraicClosure K) hc (huv.trans hv) hv
  rw [four_mapped h0 u0 huv hv hu' hv' he,← _root_.map_pow,← _root_.map_pow,
    ← _root_.map_mul, ← multiplier_eq] at h
  exact h.negative ha

end CP20.Quadratic
