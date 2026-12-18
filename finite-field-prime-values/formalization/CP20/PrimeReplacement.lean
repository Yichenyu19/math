import CP20.ProperPowers

/-!
# Prime-tuple replacement in Section 11

A fully normalized estimate for the exact input progression. Both sides
are rational; the constant depends only on s. The main term for the
weighted average remains a separate problem.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Separation
open Classes Divisor Fixed
variable {K ι : Type} [Field K] [Fintype K] [Fintype ι] {p : ℕ} [Fact p.Prime] [CharP K p]
variable {Q : ι → K[X][X]} {r : ∀ i, Core p (Q i)} {F S : K[X]} {D : ℕ}

theorem Window.prime_replacement_sum (h : Window Q r F S D) :
    |(∑ Y ∈ progression F S D, tupleWeight Q Y) -
      (((progression F S D).filter (AllPrime Q)).card:ℚ)| ≤
        (pointConstant (outerSize Q):ℚ)^F.natDegree * (Fintype.card K:ℚ)^(D-D/5) := by
  let P (Y : K[X]) := HasSquare ((∏ i, Q i).eval Y) (D/5)
  have hb := h.square_bound (H:=D/5) (by omega) ((progression F S D).filter P)
    (fun _ hy => (Finset.mem_filter.mp hy).1) (fun _ hy => (Finset.mem_filter.mp hy).2)
  rw [← Finset.sum_boole,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ Y ∈ progression F S D, if P Y then (1:ℚ) else 0 := by
      refine Finset.sum_le_sum fun Y hy => weight_error (h.eval_ne hy) ?_
      intro i
      exact le_trans (by have := h.fits;omega : 3*(D/5) ≤ F.natDegree) (h.degree_min hy i)
    _ ≤ _ := by rw [Finset.sum_boole]; exact_mod_cast hb

theorem Window.prime_replacement (h : Window Q r F S D) :
    |(∑ Y ∈ progression F S D, tupleWeight Q Y) / (Fintype.card K:ℚ)^D -
      (((progression F S D).filter (AllPrime Q)).card:ℚ) / (Fintype.card K:ℚ)^D| ≤
        (pointConstant (outerSize Q):ℚ)^F.natDegree / (Fintype.card K:ℚ)^(D/5) := by
  have hq : 0 < (Fintype.card K:ℚ) := by exact_mod_cast Fintype.card_pos
  rw [← sub_div,abs_div,abs_of_pos (pow_pos hq D)]
  refine (div_le_div_of_nonneg_right h.prime_replacement_sum (pow_pos hq D).le).trans ?_
  apply le_of_eq
  rw [div_eq_div_iff (pow_pos hq D).ne' (pow_pos hq _).ne',mul_assoc,← pow_add,
    Nat.sub_add_cancel (by omega : D/5 ≤ D)]

end CP20.Separation
