import CP20.MergeHead

/-!
# Explicit jet of the merged restricted series before taking traces
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {D : ℕ → PowerSeries K} {m : ℕ} {q δ : K} {Y : PowerSeries K}

def mergedSeries (q δ : K) (D : ℕ → PowerSeries K) (m : ℕ) (Y : PowerSeries K) :=
  commonSeries q D (twoCentre δ) m * sheetUnit q Y + C 1*sheetDirection q Y

theorem merged_jet (hq : ‖q‖ < 1) (hδ : ‖δ‖ ≤ 1) (hD : ∀ k ≤ m, Cap (D k) 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) :
    ∃ M : K[X], JetBound (mergedSeries q δ D m Y)
      (mergeBase (headPoly D 0 m) δ (coeff 0 Y) (coeff 1 Y)⁻¹:PowerSeries K)
      (mergeCorrection (headPoly D 0 m) (headPoly D 1 m) M δ (coeff 0 Y) (coeff 1 Y)⁻¹
        q (coeff 2 Y):PowerSeries K) ‖q‖ := by
  have hu : ‖coeff 0 (sheetOdd Y)⁻¹‖ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,norm_inv,sheetOdd_zero,hc,inv_one]
  have hh := model_jet (common_jet hq hD (centre_bounded hδ))
    ((hy.inverse_odd hc).rescale_jet hq) (hy.even_series.rescale_jet hq) hu
    (show ‖(1:K)‖ ≤ 1 from norm_one.le)
  have h0 : coeff 0 (sheetOdd Y)⁻¹ = (coeff 1 Y)⁻¹ := by
    rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,sheetOdd_zero]
  have he : coeff 0 (sheetEven Y) = coeff 0 Y := by rw [sheetEven,coeff_mk,mul_zero]
  have hb : coeff 1 (sheetEven Y) = coeff 2 Y := by rw [sheetEven,coeff_mk,mul_one]
  rw [h0,he,hb,head_comp,head_first,levelSeries,one_mul,one_mul] at hh
  exact ⟨_,hh⟩

theorem merged_peak (hδ : ‖δ‖ ≤ 1) (hD : ∀ k ≤ m, Cap (D k) 1)
    (ht : ‖coeff 0 (D m)‖ = 1) (hm : 0 < m) (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) :
    PeakLevel (mergeBase (headPoly D 0 m) δ (coeff 0 Y) (coeff 1 Y)⁻¹) (2*m) := by
  have h := (common_data (show ‖(0:K)‖ < 1 by simp) hD (centre_bounded hδ)
    (centre_degree _) (centre_monic _) hm ht).1
  rw [head_comp] at h
  have hu : ‖(coeff 1 Y)⁻¹‖ = 1 := by rw [norm_inv,hc,inv_one]
  exact (h.scale hu).fiber (by rw [norm_mul,hu,one_mul];exact hy 0)

end CP20.Tate
