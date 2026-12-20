import CP20.SheetModel

/-!
# Recovering the original sheet equation from the even-odd splitting
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] {g x v : K} {Y G A : PowerSeries K}

theorem rescale_twice (g : K) (A : PowerSeries K) :
    rescale g (twice A) = twice (rescale (g^2) A) := by
  ext n
  rw [coeff_rescale]
  by_cases h : 2 ∣ n
  · obtain ⟨k,rfl⟩ := h
    rw [twice,twice,coeff_expand_mul,coeff_expand_mul,coeff_rescale,pow_mul]
  rw [twice,twice,coeff_expand_of_not_dvd _ _ _ h,coeff_expand_of_not_dvd _ _ _ h,mul_zero]

theorem rescale_sheet (g : K) (Y : PowerSeries K) :
    rescale g Y = twice (sheetPsi (g^2) Y) + C g*X*twice (sheetBeta (g^2) Y) := by
  conv_lhs => rw [sheet_decomposition Y]
  rw [map_add,map_mul,rescale_X,rescale_twice,rescale_twice]
  rfl

theorem disc_square (hx : ‖x‖ ≤ 1) : ‖x^2‖ ≤ 1 := by
  rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hx

theorem contraction_square (hg : ‖g‖ < 1) : ‖g^2‖ < 1 := by
  rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) hg (by decide)

variable [IsUltrametricDist K] [CompleteSpace K]

theorem Fades.square_sum (h : Fades A) (hx : ‖x‖ ≤ 1) :
    HasSum (fun n => coeff n A*x^(2*n)) (value A (x^2)) := by
  simpa only [pow_mul] using h.sum (disc_square hx)

theorem Fades.twice_value (h : Fades A) (hx : ‖x‖ ≤ 1) :
    value (twice A) x = value A (x^2) :=
  ((twice_sum A x _).mpr (h.square_sum hx)).tsum_eq

theorem Cap.rescale_sum (h : Cap Y 1) (hg : ‖g‖ < 1) (hx : ‖x‖ ≤ 1) :
    HasSum (fun n => coeff n Y*(g*x)^n) (value (rescale g Y) x) := by
  apply ((h.rescale_fades hg).sum hx).congr_fun
  intro n
  rw [coeff_rescale,mul_pow];ring

theorem Cap.sheet_eval (h : Cap Y 1) (hg : ‖g‖ < 1) (hx : ‖x‖ ≤ 1) :
    value Y (g*x) = value (sheetPsi (g^2) Y) (x^2) +
      g*x*value (sheetBeta (g^2) Y) (x^2) := by
  have hp : Fades (sheetPsi (g^2) Y) := h.even_series.rescale_fades (contraction_square hg)
  have hb : Fades (sheetBeta (g^2) Y) := h.odd_series.rescale_fades (contraction_square hg)
  have he : value Y (g*x) = value (rescale g Y) x := (h.rescale_sum hg hx).tsum_eq
  rw [he,rescale_sheet,hp.twice_bound.add_value ((linear_fades _).mul hb.twice_bound) hx,
    (linear_fades _).mul_value hb.twice_bound hx,hp.twice_value hx,hb.twice_value hx]
  exact congrArg (fun w => value (sheetPsi (g^2) Y) (x^2) + w*value (sheetBeta (g^2) Y) (x^2))
    (linear_sum g x).tsum_eq

theorem Cap.sheet_inverse_eval (h : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1)
    (hg : ‖g‖ < 1) (hx : ‖x‖ ≤ 1) :
    value (sheetUnit g Y) x * value (sheetBeta g Y) x = 1 := by
  have hu : Fades (sheetUnit g Y) := (h.inverse_odd hc).rescale_fades hg
  have hb : Fades (sheetBeta g Y) := h.odd_series.rescale_fades hg
  rw [← hu.mul_value hb hx,sheet_inv_product hc,← Polynomial.coe_one,value_poly _ hx,Polynomial.eval_one]

theorem Cap.sheet_equation (h : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1)
    (hg : ‖g‖ < 1) (hx : ‖x‖ ≤ 1) (hf : Fades G) (v : K) :
    HasSum (fun n => coeff n (G*sheetUnit (g^2) Y+PowerSeries.C v*sheetDirection (g^2) Y)*x^(2*n))
      (v*g*x) ↔ value G (x^2) = v*value Y (g*x) := by
  have hp : Fades (sheetPsi (g^2) Y) := h.even_series.rescale_fades (contraction_square hg)
  have hu : Fades (sheetUnit (g^2) Y) := (h.inverse_odd hc).rescale_fades (contraction_square hg)
  have hv : Fades (PowerSeries.C v) := by rw [← Polynomial.coe_C];exact fades_poly _
  have hq := disc_square hx
  rw [sheetDirection,show G*sheetUnit (g^2) Y+PowerSeries.C v*-(sheetPsi (g^2) Y*sheetUnit (g^2) Y) =
    (G-PowerSeries.C v*sheetPsi (g^2) Y)*sheetUnit (g^2) Y by ring,h.sheet_eval hg hx]
  have ha := ((hf.sub (hv.mul hp)).mul hu).square_sum hx
  rw [(hf.sub (hv.mul hp)).mul_value hu hq,hf.sub_value (hv.mul hp) hq,hv.mul_value hp hq,
    value_C] at ha
  have he := h.sheet_inverse_eval hc (contraction_square hg) hq
  constructor
  · intro hs
    have hh := ha.unique hs
    rw [mul_add,← sub_eq_iff_eq_add']
    rw [← mul_one (value G (x^2) - _),← he,← mul_assoc,hh]
    ring
  intro hh
  rw [hh,mul_add,add_sub_cancel_left,show v*(g*x*value (sheetBeta (g^2) Y) (x^2))*
      value (sheetUnit (g^2) Y) (x^2) = v*g*x*(value (sheetUnit (g^2) Y) (x^2)*
      value (sheetBeta (g^2) Y) (x^2)) by ring,he,mul_one] at ha
  exact ha

end CP20.Tate
