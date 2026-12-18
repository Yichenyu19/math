import CP20.Recenter

/-!
# Independent leading parameters for centres with distinct reductions
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {n m : ℕ} {r s d : K} {a b : PowerSeries K} {F : K[X]}

def isolate (a : PowerSeries K) (F : K[X]) (m : ℕ) (d x : K) (k : ℕ) :=
  let p := (F.scaleRoots x).coeff k
  if k = m then a else C p + C (d*p)*X

theorem isolate_test (ha : Cap a 1) (hf : Allowed F (coeff 0 a) m)
    (hb : Cap (F:PowerSeries K) 1) (hd : ‖d‖ ≤ 1) : LocalTest (isolate a F m d) a m where
  leading := fun _ => ite_eq_left rfl
  gap := by
    intro x i hi hi'
    simp only [isolate,ite_eq_right hi'.ne,(hf.scale x).gap i hi hi',mul_zero,map_zero,
      zero_mul,zero_add]
  bounded := by
    intro x hx i _
    have hp : ‖(F.scaleRoots x).coeff i‖ ≤ 1 := by
      have hc := hb i
      rw [Polynomial.coeff_coe] at hc
      rw [Polynomial.coeff_scaleRoots,norm_mul,norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans hc
    simp only [isolate]
    split
    · exact ha
    exact ((Cap.C _).mono hp).plus ((cap_linear _).mono (unit_product hd hp))
  polynomial := by
    intro i hi
    let p := Polynomial.C (F.coeff i)*Polynomial.X^(m-i)
    refine ⟨p,Polynomial.C d*p,?_⟩
    intro x
    simp only [isolate,ite_eq_right hi.ne,Polynomial.coeff_scaleRoots,hf.degree,p,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]

omit [IsUltrametricDist K] in
theorem isolate_jets (a : PowerSeries K) (F : K[X]) (d x : K) {k : ℕ} (hk : k < m) :
    coeff 0 (isolate a F m d x k) = (F.scaleRoots x).coeff k ∧
    coeff 1 (isolate a F m d x k) = d*(F.scaleRoots x).coeff k := by
  simp only [isolate,ite_eq_right hk.ne,map_add,coeff_C,linear_coeff,ite_true,
    ite_eq_right (show 0 ≠ 1 by decide),ite_eq_right (show 1 ≠ 0 by decide),
    add_zero,zero_add,and_self]

omit [IsUltrametricDist K] in
theorem isolate_head (hf : Allowed F (coeff 0 a) m) (d x : K) :
    headPoly (isolate a F m d x) 0 m = headPoly (weightLine a F m x) 0 m := by
  rw [weight_head hf]
  have hx := hf.scale x
  apply head_eq hx.degree.le
  intro i hi
  rcases hi.eq_or_lt with rfl | hi
  · simp only [isolate,ite_true]
    rw [← hx.degree,← Polynomial.leadingCoeff,hx.lead]
  exact (isolate_jets _ _ _ _ hi).1

theorem isolate_partner (h : LocalTest (isolate a F m (r-s)⁻¹) a m) (hr : ‖r‖ ≤ 1)
    (hs : r ≠ s) (hn : 2 ≤ n) {x : K} (hx : ‖x‖ ≤ 1) (b : PowerSeries K) :
    headPoly (coefficientBox b s (boxPath (n:=n) h hr x)) 0 m =
      Polynomial.C (coeff 0 b)*Polynomial.X^m := by
  apply head_eq ((Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]))
  intro i hi
  rw [Polynomial.coeff_C_mul_X_pow]
  rcases hi.eq_or_lt with rfl | hi
  · rw [box_leading,ite_eq_left rfl]
  rw [ite_eq_right hi.ne,(boxPath_pair h hr hn hx b s i hi).1,
    (isolate_jets _ _ _ _ hi).1,(isolate_jets _ _ _ _ hi).2,
    ← mul_assoc,← neg_sub r s,neg_mul,mul_inv_cancel₀ (sub_ne_zero.mpr hs),neg_one_mul,
    add_neg_cancel]

end CP20.Tate
