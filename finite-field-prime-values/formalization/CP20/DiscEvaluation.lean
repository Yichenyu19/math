import CP20.GaussLimit

/-!
# Evaluation of restricted series on the entire closed disc
-/
noncomputable section
open IsUltrametricDist PowerSeries Filter Topology Finset
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] {A U W : PowerSeries K} {P : K[X]}
variable {x y : K} {d : ℕ} {η : ℝ}

def value (A : PowerSeries K) (x : K) := ∑' n, coeff n A * x^n

theorem sum_shift (h : HasSum (fun n => coeff n A*x^n) y) :
    HasSum (fun n => coeff n (X*A)*x^n) (x*y) := by
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,coeff_zero_X_mul,zero_mul,sub_zero]
  convert h.mul_left x using 1
  funext n
  rw [coeff_succ_X_mul,pow_succ']
  ring

theorem sum_poly_mul (P : K[X]) (h : HasSum (fun n => coeff n A*x^n) y) :
    HasSum (fun n => coeff n ((P:PowerSeries K)*A)*x^n) (P.eval x*y) := by
  induction P using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.coe_C,Polynomial.eval_C]
    simpa only [coeff_C_mul,mul_assoc] using h.mul_left c
  | add p q ih ih' =>
    rw [Polynomial.coe_add,Polynomial.eval_add,add_mul,add_mul]
    simpa only [map_add,add_mul] using ih.add ih'
  | monomial n a ih =>
    rw [pow_succ',← mul_assoc,mul_comm (Polynomial.C a),mul_assoc,
      Polynomial.coe_mul,Polynomial.eval_mul,Polynomial.coe_X,Polynomial.eval_X,mul_assoc,mul_assoc]
    exact sum_shift ih

theorem Distinguished.polynomial (h : Distinguished W d) :
    ∃ P : K[X], W = P ∧ P.Monic ∧ P.natDegree = d := by
  let P := trunc (d+1) W
  have he : W = P := by
    ext n
    rw [Polynomial.coeff_coe,show P = _ from rfl,coeff_trunc]
    split
    · rfl
    exact h.high _ (by omega)
  have ht : P.coeff d = 1 := by rw [← Polynomial.coeff_coe,← he,h.top]
  have hd := Nat.le_of_lt_succ (natDegree_trunc_lt W d)
  exact ⟨P,he,Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hd ht,
    le_antisymm hd (Polynomial.le_natDegree_of_ne_zero (ht ▸ one_ne_zero))⟩

variable [IsUltrametricDist K]

theorem Distinguished.root_bound (h : Distinguished (P : PowerSeries K) d)
    (hx : P.IsRoot x) : ‖x‖ ≤ 1 := by
  have hd : P.natDegree ≤ d := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    (fun n hn => by rw [← Polynomial.coeff_coe];exact h.high _ hn)
  have he := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd) x
  rw [sum_range_succ,← Polynomial.coeff_coe,h.top,one_mul,show P.eval x = 0 from hx] at he
  by_contra! hn
  have hp := zero_lt_one.trans hn
  have hh : ‖∑ i ∈ range d, P.coeff i*x^i‖ < ‖x‖^d := by
    by_cases hz : d = 0
    · simp [hz]
    refine lt_of_le_of_lt (b:=‖x‖^(d-1)) ?_ (pow_lt_pow_right₀ hn (by omega))
    apply norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hp.le _)
    intro i hi
    rw [mem_range] at hi
    rw [norm_mul,norm_pow,← Polynomial.coeff_coe]
    exact (mul_le_mul (h.bounded _) (pow_le_pow_right₀ hn.le (by omega : i ≤ d-1))
      (pow_nonneg hp.le _) zero_le_one).trans_eq (one_mul _)
  have hg := congrArg norm (eq_neg_of_add_eq_zero_left he.symm)
  rw [norm_neg,norm_pow] at hg
  exact hh.ne hg

variable [CompleteSpace K]

theorem Fades.sum (h : Fades A) (hx : ‖x‖ ≤ 1) :
    HasSum (fun n => coeff n A*x^n) (value A x) := by
  apply Summable.hasSum
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm ?_ (tendsto_zero_iff_norm_tendsto_zero.mp h)
  intro n
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)

theorem Fades.poly_mul (h : Fades U) (hx : ‖x‖ ≤ 1) (P : K[X]) :
    value ((P:PowerSeries K)*U) x = P.eval x * value U x :=
  ((fades_poly P |>.mul h).sum hx).unique (sum_poly_mul P (h.sum hx))

theorem Fades.sub_value {B : PowerSeries K} (ha : Fades A) (hb : Fades B) (hx : ‖x‖ ≤ 1) :
    value (A-B) x = value A x - value B x := by
  apply ((ha.sub hb).sum hx).unique
  simpa only [map_sub,sub_mul] using (ha.sum hx).sub (hb.sum hx)

theorem Fades.value_bound {b : ℝ} (ha : Fades A) (hb : Cap A b) (hx : ‖x‖ ≤ 1) :
    ‖value A x‖ ≤ b := by
  apply Disc.norm_hasSum (ha.sum hx) hb.nonneg
  intro n
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans (hb n)

theorem Prepared.value_unit (h : Prepared W U d η) (hx : ‖x‖ ≤ 1) :
    ‖value U x‖ = 1 := by
  have he := Disc.norm_hasSum_off (h.vanish.sum hx) h.nonneg 0 (by
    intro i hi
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans
      (h.tail _ (Nat.pos_of_ne_zero hi)))
  rw [pow_zero,mul_one,coeff_zero_eq_constantCoeff_apply] at he
  have ht := (he.trans_lt h.small).trans_eq h.unit.symm
  have hr := norm_add_eq_max_of_norm_ne_norm ht.ne
  rwa [sub_add_cancel,max_eq_right ht.le,h.unit] at hr

theorem Prepared.zeros (h : Prepared (P : PowerSeries K) U d η)
    (hf : A = (P:PowerSeries K)*U) (x : K) :
    P.IsRoot x ↔ ‖x‖ ≤ 1 ∧ HasSum (fun n => coeff n A*x^n) 0 := by
  subst A
  constructor
  · intro hp
    have hx := h.monic.root_bound hp
    have hh := sum_poly_mul P (h.vanish.sum hx)
    rw [show P.eval x = 0 from hp,zero_mul] at hh
    exact ⟨hx,hh⟩
  rintro ⟨hx,hs⟩
  have he := (sum_poly_mul P (h.vanish.sum hx)).unique hs
  exact (mul_eq_zero.mp he).resolve_right (norm_ne_zero_iff.mp
    ((h.value_unit hx).trans_ne one_ne_zero))

end CP20.Tate
