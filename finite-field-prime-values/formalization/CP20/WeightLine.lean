import CP20.TestUnit

/-!
# Admissible one-parameter tests on the actual coefficient polydisc

The leading series is fixed, all lower variations are polynomial in the
parameter, affine in the position T, and the eight-term gap is preserved.
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] {F : K[X]} {a : PowerSeries K} {m : ℕ}

structure LocalTest (A : K → ℕ → PowerSeries K) (a : PowerSeries K) (m : ℕ) : Prop where
  leading : ∀ x, A x m = a
  gap : ∀ x i, m-8 < i → i < m → A x i = 0
  bounded : ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ m, Cap (A x i) 1
  polynomial : ∀ i, i < m → ∃ p q : K[X], ∀ x, A x i = C (p.eval x)+C (q.eval x)*X

def weightLine (a : PowerSeries K) (F : K[X]) (m : ℕ) (x : K) (i : ℕ) :=
  if i = m then a else C ((F.scaleRoots x).coeff i)

theorem weight_line (ha : Cap a 1) (hf : Allowed F (coeff 0 a) m) (hb : Cap (F:PowerSeries K) 1) :
    LocalTest (weightLine a F m) a m where
  leading := fun _ => ite_eq_left rfl
  gap := by
    intro x i hi hi'
    rw [weightLine,ite_eq_right hi'.ne,(hf.scale x).gap i hi hi',map_zero]
  bounded := by
    intro x hx i _
    rw [weightLine]
    split
    · exact ha
    apply (Cap.C _).mono
    have hc := hb i
    rw [Polynomial.coeff_coe] at hc
    rw [Polynomial.coeff_scaleRoots,norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans hc
  polynomial := by
    intro i hi
    refine ⟨Polynomial.C (F.coeff i)*Polynomial.X^(m-i),0,?_⟩
    intro x
    rw [weightLine,ite_eq_right hi.ne,Polynomial.coeff_scaleRoots,hf.degree,
      Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_zero,map_zero,zero_mul,add_zero]

theorem head_eq {A : ℕ → PowerSeries K} {j : ℕ} (hd : F.natDegree ≤ m)
    (h : ∀ i ≤ m, coeff j (A i) = F.coeff i) : headPoly A j m = F := by
  ext i
  rw [head_coeff]
  split
  next hi => exact h i hi
  next hi => exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hi))).symm

theorem weight_head (hf : Allowed F (coeff 0 a) m) (x : K) :
    headPoly (weightLine a F m x) 0 m = F.scaleRoots x := by
  have hx := hf.scale x
  apply head_eq hx.degree.le
  intro i _
  rw [weightLine]
  split
  next hi => rw [hi,← hx.degree,← Polynomial.leadingCoeff,hx.lead]
  rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_C]

theorem weight_signal (hf : Allowed F (coeff 0 a) m) (hm : 0 < m) (x : K) :
    S (rev m (headPoly (weightLine a F m x) 0 m)) m = x^(m-1)*S (rev m F) m := by
  rw [weight_head hf,rev_scale hf.degree,weight_S x (rev_ne hf.degree hm)]

end CP20.Tate
