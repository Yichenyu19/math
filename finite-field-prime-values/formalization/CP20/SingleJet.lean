import CP20.SingleMain

/-!
# The actual separated series for a singleton, including its first-order coefficients
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {D : ℕ → PowerSeries K} {m : ℕ} {q x : K} {Y : PowerSeries K}

omit [IsUltrametricDist K] in
theorem bounded_X : Cap ((Polynomial.X:K[X]):PowerSeries K) (1:ℝ) := by
  rw [Polynomial.coe_X]
  simpa only [pow_one] using (X_distinguished K 1).bounded

def singleSeries (q : K) (D : ℕ → PowerSeries K) (m : ℕ) (Y : PowerSeries K) :=
  commonSeries q D Polynomial.X m * sheetUnit q Y + C 1*sheetDirection q Y

theorem single_jet (hq : ‖q‖ < 1) (hD : ∀ k ≤ m, Cap (D k) 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) :
    ∃ M : K[X], JetBound (singleSeries q D m Y)
      (singleBase (headPoly D 0 m) (coeff 0 Y) (coeff 1 Y)⁻¹:PowerSeries K)
      (singleCorrection (headPoly D 0 m) (headPoly D 1 m) M (coeff 0 Y) (coeff 1 Y)⁻¹
        q (coeff 2 Y):PowerSeries K) ‖q‖ := by
  have hu : ‖coeff 0 (sheetOdd Y)⁻¹‖ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,norm_inv,sheetOdd_zero,hc,inv_one]
  have hh := model_jet (common_jet hq hD bounded_X)
    ((hy.inverse_odd hc).rescale_jet hq) (hy.even_series.rescale_jet hq) hu
    (show ‖(1:K)‖ ≤ 1 from norm_one.le)
  have h0 : coeff 0 (sheetOdd Y)⁻¹ = (coeff 1 Y)⁻¹ := by
    rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,sheetOdd_zero]
  have he : coeff 0 (sheetEven Y) = coeff 0 Y := by rw [sheetEven,coeff_mk,mul_zero]
  have hb : coeff 1 (sheetEven Y) = coeff 2 Y := by rw [sheetEven,coeff_mk,mul_one]
  rw [h0,he,hb,head_comp,head_first,Polynomial.comp_X,Polynomial.comp_X,
    levelSeries,one_mul,one_mul] at hh
  exact ⟨_,hh⟩

theorem single_peak (hD : ∀ k ≤ m, Cap (D k) 1) (ht : ‖coeff 0 (D m)‖ = 1)
    (hm : 0 < m) (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) :
    PeakLevel (singleBase (headPoly D 0 m) (coeff 0 Y) (coeff 1 Y)⁻¹) m := by
  have hu : ‖(coeff 1 Y)⁻¹‖ = 1 := by rw [norm_inv,hc,inv_one]
  exact ((head_peak hD ht hm).scale hu).fiber (by rw [norm_mul,hu,one_mul];exact hy 0)

theorem common_single_value [CompleteSpace K] (hq : ‖q‖ < 1)
    (hD : ∀ k ≤ m, Cap (D k) 1) (hx : ‖x‖ ≤ 1) :
    value (commonSeries q D Polynomial.X m) x =
      ∑ k ∈ range (m+1), value (D k) (q*x) * x^k := by
  have hp (k : ℕ) : Fades (((Polynomial.X:K[X]):PowerSeries K)^k) := by
    rw [← Polynomial.coe_pow];exact fades_poly _
  have hf (k : ℕ) (hk : k ∈ range (m+1)) : Cap (D k) 1 :=
    hD k (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [commonSeries,Fades.sum_value (fun k hk => ((hf k hk).rescale_fades hq).mul (hp k)) hx]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [((hf k hk).rescale_fades hq).mul_value (hp k) hx,← Polynomial.coe_pow,
    value_poly _ hx,Polynomial.eval_pow,← show value (D k) (q*x) = value (rescale q (D k)) x
    from ((hf k hk).rescale_sum hq hx).tsum_eq,Polynomial.eval_X]

end CP20.Tate
