import CP20.SeparatedJet

/-!
# The separated series and the original disc equation have precisely the same roots
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [CharP K 2] {D : ℕ → PowerSeries K} {Y : PowerSeries K} {g τ x z : K} {m : ℕ}

def chartInverse (τ z : K) := z+E τ (z^2)

theorem inverse_point (ht : ‖τ‖ < 1) (hz : ‖z‖ ≤ 1) :
    ‖chartInverse τ z‖ ≤ 1 ∧ chartInverse τ z + τ*(chartInverse τ z)^2 = z :=
  ((inverse_chart ht hz).2 _).mpr rfl

theorem chartV_square (ht : ‖τ‖ < 1) (hz : ‖z‖ ≤ 1) :
    value (chartV τ) (z^2) = (chartInverse τ z)^2 := by
  rw [chartV_value ht (disc_square hz),chartInverse,CharTwo.add_sq]

theorem warpCommon_value (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1)
    (hD : ∀ k ≤ m, Cap (D k) 1) (hz : ‖z‖ ≤ 1) :
    value (warpCommon g τ D m) (z^2) =
      ∑ k ∈ range (m+1), value (D k) ((g*chartInverse τ z)^2)*(z^2)^k := by
  have hu (k) (hk : k ∈ range (m+1)) := hD k (Nat.le_of_lt_succ (mem_range.mp hk))
  have hf (k) (hk : k ∈ range (m+1)) := warped_fades (hu k hk) hg ht
  have hz' := disc_square hz
  rw [warpCommon,Fades.sum_value (fun k hk => (hf k hk).mul (X_fades.pow k)) hz']
  apply Finset.sum_congr rfl
  intro k hk
  rw [(hf k hk).mul_value (X_fades.pow k) hz',warped_value (hu k hk) hg ht hz',
    chartV_square ht hz,X_fades.pow_value hz',← Polynomial.coe_X,value_poly _ hz',
    Polynomial.eval_X,mul_pow]
  exact congrArg (fun a => a*(z^2)^k)
    ((hu k hk).rescale_sum (contraction_square hg) (disc_square (inverse_point ht hz).1)).tsum_eq.symm

theorem warpBase_value (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1)
    (hD : ∀ k ≤ m, Cap (D k) 1) (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1)
    (hz : ‖z‖ ≤ 1) :
    value (warpBase g τ D m Y) (z^2) =
      (value (warpCommon g τ D m) (z^2)-value (sheetPsi (g^2) Y) ((chartInverse τ z)^2))*
        value (sheetUnit (g^2) Y) ((chartInverse τ z)^2) := by
  have h1 := warpCommon_fades hg ht hD
  have h2 := warped_fades hy.even_series hg ht
  have h3 := warped_fades (hy.inverse_odd hc) hg ht
  have hx := disc_square hz
  rw [warpBase,(h1.sub h2).mul_value h3 hx,h1.sub_value h2 hx,warped_value hy.even_series hg ht hx,
    warped_value (hy.inverse_odd hc) hg ht hx,chartV_square ht hz]
  rfl

theorem separated_equation (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1)
    (hD : ∀ k ≤ m, Cap (D k) 1) (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1)
    (hz : ‖z‖ ≤ 1) :
    HasSum (fun n => coeff n (separatedSeries g τ D m Y)*z^(2*n)) (g*z) ↔
      (∑ k ∈ range (m+1), value (D k) ((g*chartInverse τ z)^2)*(z^2)^k) =
        value Y (g*chartInverse τ z) := by
  have hx := (inverse_point ht hz).1
  have hs := (separated_fades hg ht hD hy hc).square_sum hz
  rw [separatedSeries,(warpBase_fades hg ht hD hy hc).add_value
    (chartCorrection_fades g ht) (disc_square hz),value_C_mul,chartE_value ht (disc_square hz),
    warpBase_value hg ht hD hy hc hz] at hs
  rw [← warpCommon_value hg ht hD hz,hy.sheet_eval hg hx]
  have he := hy.sheet_inverse_eval hc (contraction_square hg) (disc_square hx)
  let G := value (warpCommon g τ D m) (z^2)
  let P := value (sheetPsi (g^2) Y) ((chartInverse τ z)^2)
  let B := value (sheetBeta (g^2) Y) ((chartInverse τ z)^2)
  let U := value (sheetUnit (g^2) Y) ((chartInverse τ z)^2)
  change U*B = 1 at he
  constructor
  · intro h
    have hh : (G-P)*U+g*E τ (z^2) = g*z := hs.unique h
    have h' : (G-P)*U = g*chartInverse τ z := by
      rw [chartInverse,mul_add,← sub_eq_iff_eq_add,CharTwo.sub_eq_add];exact hh
    change G = P+g*chartInverse τ z*B
    rw [← h',mul_assoc,he,mul_one,add_sub_cancel]
  intro h
  change G = P+g*chartInverse τ z*B at h
  have hh : (G-P)*U+g*E τ (z^2) = g*z := by
    rw [h,add_sub_cancel_left,mul_assoc,mul_comm B U,he,mul_one,chartInverse,mul_add,
      add_assoc,CharTwo.add_self_eq_zero,add_zero]
  exact hh ▸ hs

end CP20.Tate
