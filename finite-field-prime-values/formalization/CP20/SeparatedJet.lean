import CP20.WarpDifference

/-!
# Separated chart: a strict first-order jet with an infinite correction
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {D : ℕ → PowerSeries K} {Y : PowerSeries K} {g τ : K} {m : ℕ}

theorem separated_jet (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1)
    (hD : ∀ k ≤ m, Cap (D k) 1) (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) :
    ∃ M : K[X], JetBound (separatedSeries g τ D m Y)
      (singleBase (headPoly D 0 m) (coeff 0 Y) (coeff 1 Y)⁻¹:PowerSeries K)
      ((singleCorrection (headPoly D 0 m) (headPoly D 1 m) M (coeff 0 Y) (coeff 1 Y)⁻¹
        (g^2) (coeff 2 Y):PowerSeries K) + C g * chartE τ) (sepRadius g τ) := by
  obtain ⟨M,hj⟩ := single_jet (contraction_square hg) hD hy hc
  have hq : ‖g^2‖ ≤ sepRadius g τ := by rw [norm_pow];exact le_max_left _ _
  have hw := warpBase_delta hg ht hD hy hc
  have hu : Cap (C g*chartE τ) (‖g‖*‖τ‖) := (Cap.C _).mul (chartE_cap ht)
  have hv := (warpCommon_cap hg ht hD).minus (warped_cap hy.even_series hg ht)
  have hb := hv.mul_unit (warped_cap (hy.inverse_odd hc) hg ht)
  refine ⟨M,hj.base,hb.plus (hu.mono ((mul_le_of_le_one_right (norm_nonneg _) ht.le).trans hg.le)),
    ?_,?_,separated_fades hg ht hD hy hc⟩
  · have he := (hw.mono ((mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (norm_nonneg _) ht.le)).trans (show ‖g‖^2 ≤ sepRadius g τ from le_max_left _ _))).plus
      (hj.nearby.mono hq)
    rw [sub_add_sub_cancel] at he
    rw [separatedSeries,add_sub_right_comm]
    exact he.plus (hu.mono (le_max_right _ _))
  have he := (hw.mono (sepRadius_sq g τ)).plus
    (hj.next.mono (pow_le_pow_left₀ (norm_nonneg _) hq _))
  rw [separatedSeries]
  convert he using 1
  ring

end CP20.Tate
