import CP20.InsideEvaluation

/-!
# Applying the inverse chart costs at most |g|² |τ|² in each coefficient sheet
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {A : PowerSeries K} {g τ x : K}

def warped (g τ : K) (A : PowerSeries K) := inside A (chartW g τ)

theorem chartV_unit (ht : ‖τ‖ < 1) (hx : ‖x‖ ≤ 1) : ‖value (chartV τ) x‖ ≤ 1 :=
  (chartV_fades ht).value_bound (chartV_cap ht) hx

theorem warped_cap (ha : Cap A 1) (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1) :
    Cap (warped g τ A) 1 := inside_cap ha (chartW_cap ht g) (contraction_square hg)

theorem warped_fades (ha : Cap A 1) (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1) :
    Fades (warped g τ A) := inside_fades ha (chartW_cap ht g) (contraction_square hg)
      (chartW_fades ht g)

theorem warped_value (ha : Cap A 1) (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1) (hx : ‖x‖ ≤ 1) :
    value (warped g τ A) x = value (rescale (g^2) A) (value (chartV τ) x) := by
  rw [warped,inside_value ha (chartW_cap ht g) (contraction_square hg) (chartW_fades ht g) hx,
    chartW,value_C_mul]
  exact (ha.rescale_sum (contraction_square hg) (chartV_unit ht hx)).tsum_eq

theorem warped_near [IsAlgClosed K] [CharP K 2] (ha : Cap A 1) (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1) :
    Cap (warped g τ A - rescale (g^2) A) (‖g‖^2*‖τ‖^2) := by
  have hq := contraction_square hg
  have hf := warped_fades ha hg ht
  apply (hf.sub (ha.rescale_fades hq)).uniform
  intro x hx
  rw [hf.sub_value (ha.rescale_fades hq) hx,warped_value ha hg ht hx]
  have hv := chartV_unit ht hx
  have hd : Near (‖g‖^2*‖τ‖^2) (g^2*value (chartV τ) x) (g^2*x) := by
    rw [Near,← mul_sub,chartV_value ht hx,add_sub_cancel_left,norm_mul,norm_pow,norm_pow]
    have hu := (chartE_fades ht).value_bound (chartE_cap ht) hx
    rw [chartE_value ht hx] at hu
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu _) (sq_nonneg _)
  apply Disc.norm_hasSum ((ha.rescale_sum hq hv).sub (ha.rescale_sum hq hx))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  intro j
  exact (hd.pow (unit_product hq.le hv) (unit_product hq.le hx) j).unit_left (ha j)

end CP20.Tate
