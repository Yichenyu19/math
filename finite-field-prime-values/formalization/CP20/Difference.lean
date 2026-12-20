import CP20.Residues

/-!
# A four-point identity for the quadratic family

If the two shifts u,v are derivative-zero polynomials of different
degrees below n, with 2 + 3 deg F' + deg u + 2 deg v = 4n, the second
difference of the root moment is determined entirely by leading
coefficients. In particular no splitting, squarefreeness or coprimality
conditions on F and its translates are imposed.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Roots
variable {L : Type} [Field L]

theorem lt_shift {F u : L[X]} (h : u.natDegree < F.natDegree) :
    (F+u).natDegree = F.natDegree ∧ (F+u).leadingCoeff = F.leadingCoeff ∧ F+u ≠ 0 := by
  have hd := natDegree_add_eq_left_of_natDegree_lt h
  exact ⟨hd,leadingCoeff_add_of_degree_lt' (degree_lt_degree h),
    fun he => by rw [he,natDegree_zero] at hd;omega⟩

def fourMoment (F u v : L[X]) :=
  (rootMoment F + rootMoment (F+u)) + (rootMoment (F+v) + rootMoment (F+v+u))

variable [CharP L 2]

theorem pair_residue [IsAlgClosed L] {F u : L[X]} (hu : u.natDegree < F.natDegree)
    (hu' : u.derivative = 0) :
    AtInfinity (F*(F+u)) (X * F.derivative ^ 3 * u)
      (rootMoment F + rootMoment (F+u)) := by
  have hf : F ≠ 0 := fun h => by rw [h,natDegree_zero] at hu; omega
  obtain ⟨hd,_,hne⟩ := lt_shift hu
  have h := AtInfinity.add (by omega) (by omega)
    (rootMoment_residue hf) (rootMoment_residue hne)
  rw [derivative_add,hu',add_zero,← mul_add,add_right_comm F u F,
    CharTwo.add_self_eq_zero,zero_add] at h
  exact h

theorem denominator_difference (F u v : L[X]) :
    (F+v)*(F+v+u) + F*(F+u) = v*(u+v) := by
  rw [mul_add,mul_add F F u,← sq,← sq,CharTwo.add_sq,add_mul F v u]
  rw [show F^2 + v^2 + (F*u + v*u) + (F^2+F*u) =
      v*(u+v) + ((F^2+F*u)+(F^2+F*u)) by ring, CharTwo.add_self_eq_zero,add_zero]

theorem four_residue [IsAlgClosed L] {F u v : L[X]}
    (hu : u.natDegree < F.natDegree) (hv : v.natDegree < F.natDegree)
    (hu' : u.derivative = 0) (hv' : v.derivative = 0) :
    AtInfinity ((F*(F+u))*((F+v)*(F+v+u)))
      (X * F.derivative ^ 3 * u * v * (u+v)) (fourMoment F u v) := by
  obtain ⟨h1,_,hu0⟩ := lt_shift hu
  obtain ⟨h2,_,hv0⟩ := lt_shift hv
  have huv : u.natDegree < (F+v).natDegree := by omega
  obtain ⟨h3,_,huv0⟩ := lt_shift huv
  have hf : F ≠ 0 := fun h => by rw [h,natDegree_zero] at hu;omega
  have h := AtInfinity.add
    (by rw [natDegree_mul hf hu0]; omega)
    (by rw [natDegree_mul hv0 huv0]; omega)
    (pair_residue hu hu') (pair_residue huv hu')
  rw [derivative_add,hv',add_zero,← mul_add,denominator_difference,← mul_assoc (X * F.derivative ^ 3 * u) v (u+v)] at h
  exact h

/-- Exact matching of degrees is enough, even when F has repeated roots. -/
theorem four_moment_top [IsAlgClosed L] {F u v : L[X]}
    (h0 : F.derivative ≠ 0) (u0 : u ≠ 0) (huv : u.natDegree < v.natDegree)
    (hv : v.natDegree < F.natDegree) (hu' : u.derivative = 0) (hv' : v.derivative = 0)
    (he : 2 + 3*F.derivative.natDegree + u.natDegree + 2*v.natDegree = 4*F.natDegree) :
    F.leadingCoeff ^ 4 * fourMoment F u v =
      F.derivative.leadingCoeff ^ 3 * u.leadingCoeff * v.leadingCoeff ^ 2 := by
  have hu := huv.trans hv
  obtain ⟨h1,l1,hu0⟩ := lt_shift hu
  obtain ⟨h2,l2,hv0⟩ := lt_shift hv
  obtain ⟨h3,l3,huv0⟩ := lt_shift (show u.natDegree < (F+v).natDegree by omega)
  have hf : F ≠ 0 := fun h => by rw [h,natDegree_zero] at hu;omega
  have hvne : v ≠ 0 := fun h => by rw [h,natDegree_zero] at huv;omega
  have hn : u+v ≠ 0 := (add_comm v u) ▸ (lt_shift huv).2.2
  have hD : ((F*(F+u))*((F+v)*(F+v+u))).natDegree = 4*F.natDegree := by
    rw [natDegree_mul (mul_ne_zero hf hu0) (mul_ne_zero hv0 huv0),natDegree_mul hf hu0,
      natDegree_mul hv0 huv0]
    omega
  have hX : (X : L[X]) * F.derivative^3 ≠ 0 := mul_ne_zero X_ne_zero (pow_ne_zero _ h0)
  have hN : (X * F.derivative ^ 3 * u * v * (u+v)).natDegree = 4*F.natDegree-1 := by
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero hX u0) hvne) hn,
      natDegree_mul (mul_ne_zero hX u0) hvne, natDegree_mul hX u0,
      natDegree_mul X_ne_zero (pow_ne_zero _ h0),natDegree_X,natDegree_pow,
      natDegree_add_eq_right_of_natDegree_lt huv]
    omega
  have h := (four_residue hu hv hu' hv').small (by omega)
  rw [hD,← hN,coeff_natDegree] at h
  simp only [leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_X,one_mul,l1,l3,l2,
    leadingCoeff_add_of_degree_lt (degree_lt_degree huv)] at h
  calc
    _ = _ := by
      rw [show F.leadingCoeff^4 =
        F.leadingCoeff*F.leadingCoeff*(F.leadingCoeff*F.leadingCoeff) by ring,← h]
      ring

end CP20.Roots
