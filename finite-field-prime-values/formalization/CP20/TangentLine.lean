import CP20.TestTangent

/-!
# Vary only the derivatives of the free coefficients, keeping their central values fixed
-/
noncomputable section
open PowerSeries IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] {F : K[X]} {a : PowerSeries K} {m : ℕ}

def tangentLine (a : PowerSeries K) (F : K[X]) (m : ℕ) (x : K) (i : ℕ) :=
  if i = m then a else C (F.coeff i)+C (x*(tangent F).coeff i)*X

def fixedTop (a : PowerSeries K) (m : ℕ) : K[X] := Polynomial.C (coeff 1 a)*Polynomial.X^m

theorem tangent_line [IsUltrametricDist K] (ha : Cap a 1) (hf : Allowed F (coeff 0 a) m)
    (hb : Cap (F:PowerSeries K) 1) : LocalTest (tangentLine a F m) a m where
  leading := fun _ => ite_eq_left rfl
  gap := by
    intro x i hi hi'
    rw [tangentLine,ite_eq_right hi'.ne,tangent_coeff,hf.gap i hi hi',zero_mul,
      mul_zero,map_zero,zero_mul,zero_add]
  bounded := by
    intro x hx i _
    rw [tangentLine]
    split
    · exact ha
    have hi := hb i
    rw [Polynomial.coeff_coe] at hi
    refine ((Cap.C _).mono hi).plus ((cap_linear _).mono (unit_product hx ?_))
    rw [tangent_coeff]
    exact unit_product hi (norm_natCast_le_one _ _)
  polynomial := by
    intro i hi
    refine ⟨Polynomial.C (F.coeff i),Polynomial.X*Polynomial.C ((tangent F).coeff i),?_⟩
    intro x
    rw [tangentLine,ite_eq_right hi.ne,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,Polynomial.eval_C]

theorem tangent_head (hf : Allowed F (coeff 0 a) m) (x : K) :
    headPoly (tangentLine a F m x) 0 m = F := by
  apply head_eq hf.degree.le
  intro i _
  rw [tangentLine]
  split
  next hi => rw [hi,← hf.degree,← Polynomial.leadingCoeff,hf.lead]
  rw [map_add,coeff_C,ite_eq_left rfl,linear_coeff,ite_eq_right (by decide),add_zero]

theorem tangent_first [CharP K 2] (hf : Allowed F (coeff 0 a) m) (he : 2 ∣ m) (x : K) :
    headPoly (tangentLine a F m x) 1 m = fixedTop a m + Polynomial.C x*tangent F := by
  apply head_eq
  · apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow _).le
    exact (Polynomial.natDegree_C_mul_le _ _).trans (tangent_degree hf.degree)
  intro i _
  rw [tangentLine,Polynomial.coeff_add,fixedTop,Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul]
  split
  next hi =>
    rw [hi,tangent_coeff,(CharP.cast_eq_zero_iff K 2 _).mpr he,mul_zero,mul_zero,add_zero]
  rw [map_add,coeff_C,ite_eq_right (by decide),linear_coeff,ite_eq_left rfl]

theorem tangent_signal [CharP K 2] [IsAlgClosed K] (hf : Allowed F (coeff 0 a) m)
    (hm : 0 < m) (he : 2 ∣ m) (x : K) :
    dotS F (headPoly (tangentLine a F m x) 1 m) =
      dotS F (fixedTop a m)+x*S (rev m F) m := by
  rw [tangent_first hf he,dotS_add,dotS_tangent hf.degree hm he]

end CP20.Tate
