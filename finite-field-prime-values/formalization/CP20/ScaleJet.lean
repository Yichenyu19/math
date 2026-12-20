import CP20.JetBound

/-!
# Rescaling an arbitrary integral formal series by a strict contraction
-/
noncomputable section
open PowerSeries IsUltrametricDist Filter Topology
namespace CP20.Tate
variable {K : Type} [NormedField K] {Y : PowerSeries K} {q : K}

theorem Cap.even_series (h : Cap Y 1) : Cap (sheetEven Y) 1 := by
  intro n;rw [sheetEven,coeff_mk];exact h _

theorem Cap.odd_series (h : Cap Y 1) : Cap (sheetOdd Y) 1 := by
  intro n;rw [sheetOdd,coeff_mk];exact h _

theorem Cap.rescale_size (h : Cap Y 1) (q : K) (n : ℕ) :
    ‖coeff n (rescale q Y)‖ ≤ ‖q‖^n := by
  rw [coeff_rescale,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (h _)

theorem Cap.rescale_fades (h : Cap Y 1) (hq : ‖q‖ < 1) : Fades (rescale q Y) :=
  squeeze_zero_norm (h.rescale_size q)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq)

theorem Cap.rescale_jet (h : Cap Y 1) (hq : ‖q‖ < 1) :
    JetBound (rescale q Y) (PowerSeries.C (coeff 0 Y)) (PowerSeries.C (q*coeff 1 Y)*X) ‖q‖ := by
  have hv : Cap (rescale q Y) 1 := fun i =>
    (h.rescale_size q i).trans (pow_le_one₀ (norm_nonneg _) hq.le)
  refine ⟨(Cap.C _).mono (h _),hv,?_,?_,h.rescale_fades hq⟩
  · intro i
    rw [map_sub,coeff_C]
    split
    next hi =>
      rw [hi,coeff_rescale,pow_zero,one_mul,sub_self,norm_zero];exact norm_nonneg _
    next hi =>
      rw [sub_zero]
      exact (h.rescale_size q i).trans (by
        simpa only [pow_one] using
          pow_le_pow_of_le_one (norm_nonneg q) hq.le (show 1 ≤ i by omega))
  intro i
  rw [map_sub,map_sub,coeff_C,linear_coeff]
  by_cases h0 : i = 0
  · rw [ite_eq_left h0,ite_eq_right (by omega),h0,coeff_rescale,pow_zero,one_mul,
      sub_self,sub_zero,norm_zero]
    exact sq_nonneg _
  rw [ite_eq_right h0,sub_zero]
  split
  next h1 =>
    rw [h1,coeff_rescale,pow_one,sub_self,norm_zero]
    exact sq_nonneg _
  next h1 =>
    rw [sub_zero]
    exact (h.rescale_size q i).trans
      (pow_le_pow_of_le_one (norm_nonneg q) hq.le (show 2 ≤ i by omega))

variable [IsUltrametricDist K]

theorem Cap.inverse_unit (h : Cap Y 1) (h0 : ‖constantCoeff Y‖ = 1) : Cap Y⁻¹ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff_inv]
    split
    · rw [norm_inv,h0,inv_one]
    rw [norm_mul,norm_neg,norm_inv,h0,inv_one,one_mul]
    apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro p _
    split
    next hp =>
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (h _)).trans (ih _ hp)
    rw [norm_zero];exact zero_le_one

end CP20.Tate
