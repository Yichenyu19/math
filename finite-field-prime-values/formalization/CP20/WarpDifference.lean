import CP20.WarpSeries

/-!
# Sharp coefficient error relative to the singleton chart
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {D : ℕ → PowerSeries K} {Y : PowerSeries K} {g τ : K} {m : ℕ}

theorem warpCommon_delta (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1) (hD : ∀ k ≤ m, Cap (D k) 1) :
    Cap (warpCommon g τ D m - commonSeries (g^2) D Polynomial.X m) (‖g‖^2*‖τ‖^2) := by
  intro i
  rw [warpCommon,commonSeries,Polynomial.coe_X,← sum_sub_distrib,map_sum]
  apply norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  intro k hk
  rw [← sub_mul]
  exact ((warped_near (hD k (Nat.le_of_lt_succ (mem_range.mp hk))) hg ht).mul_unit
    (X_distinguished K k).bounded) i

theorem warpBase_delta (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1) (hD : ∀ k ≤ m, Cap (D k) 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) :
    Cap (warpBase g τ D m Y - singleSeries (g^2) D m Y) (‖g‖^2*‖τ‖^2) := by
  have hq := contraction_square hg
  have he := (warpCommon_delta hg ht hD).minus (warped_near hy.even_series hg ht)
  rw [sub_sub_sub_comm] at he
  have h1 := he.mul_unit (warped_cap (hy.inverse_odd hc) hg ht)
  have h2 := ((common_jet hq hD bounded_X).value.minus
    (hy.even_series.rescale_jet hq).value).unit_mul (warped_near (hy.inverse_odd hc) hg ht)
  have h := h1.plus h2
  rw [warpBase,singleSeries,sheetDirection,sheetPsi,sheetUnit,map_one,one_mul]
  convert h using 1
  ring

def sepRadius (g τ : K) := max (‖g‖^2) (‖g‖*‖τ‖)

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K 2] in
theorem sepRadius_lt (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (ht : ‖τ‖ < 1) :
    sepRadius g τ < ‖g‖ := by
  rw [sepRadius,sq];exact max_lt (mul_lt_of_lt_one_right hg hg') (mul_lt_of_lt_one_right hg ht)

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K 2] in
theorem sepRadius_sq (g τ : K) : ‖g‖^2*‖τ‖^2 ≤ sepRadius g τ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (le_max_right _ _) _

end CP20.Tate
