import CP20.ParameterDivision

/-!
# A contraction step for the prepared polynomial uniform in parameters

If A=WU and V approximates W, then dividing a truncation of A by V
provides a new polynomial V+c⁻¹ rem_V A. The error is multiplied by
the bound on U−c, up to the uniform truncation error.
-/
noncomputable section
open PowerSeries IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {W U V Q L P : PowerSeries K} {d : ℕ} {η b δ : ℝ} {c : K}

theorem Prepared.unit_close (h : Prepared W U d η) (hc : Near η (coeff d (W*U)) c) :
    Cap (U-C c) η := by
  have hh := (h.monic.bounded.unit_mul h.constant) d
  rw [mul_sub,map_sub,coeff_mul_C,h.monic.top,one_mul] at hh
  have hu : Near η (coeff d (W*U)) (constantCoeff U) := hh
  have ht := hu.symm.trans hc
  intro n
  rw [map_sub,coeff_C]
  split
  next hn => rw [hn,coeff_zero_eq_constantCoeff_apply];exact ht
  next hn => rw [sub_zero];exact h.tail _ (Nat.pos_of_ne_zero hn)

theorem restore_step (h : Prepared W U d η) (hc : ‖c‖ = 1)
    (hu : Cap (U-C c) η) (hv : Distinguished V d)
    (hl : Low L d) (hq : Fades Q) (hp : P = L + V*Q)
    (he : Cap (V-W) b) (ht : Cap (P-W*U) δ) :
    Cap (V+C c⁻¹*L-W) (max δ (b*η)) := by
  have hi : C c⁻¹ * C c = (1:PowerSeries K) := by
    rw [← map_mul,inv_mul_cancel₀ (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)),map_one]
  have hl' : Low (V+C c⁻¹*L-W) d := by
    intro n hn
    rw [map_sub,map_add,coeff_C_mul,hl _ hn,mul_zero,add_zero,← map_sub]
    exact hv.diff h.monic _ hn
  refine (linear_split hv hl' (hq.sub h.vanish) hc (ht.nonneg.trans (le_max_left _ _)) ?_).1
  have halg : (V+C c⁻¹*L-W)*C c + V*(Q-U) =
      (P-W*U) - (V-W)*(U-C c) := by
    rw [hp,sub_mul,add_mul,mul_right_comm (C c⁻¹) L,hi]
    ring
  rw [halg]
  exact ht.sub (he.mul hu)

theorem step_monic (h : Prepared W U d η) (hv : Distinguished V d) (hl : Low L d)
    (he : Cap (V+C c⁻¹*L-W) b) (hb : b ≤ 1) :
    Distinguished (V+C c⁻¹*L) d where
  bounded := by
    have ht := (he.mono hb).add h.monic.bounded
    rwa [sub_add_cancel,max_self] at ht
  top := by rw [map_add,coeff_C_mul,hl _ le_rfl,mul_zero,add_zero,hv.top]
  high := by
    intro n hn
    rw [map_add,coeff_C_mul,hl _ hn.le,mul_zero,add_zero,hv.high _ hn]

end CP20.Tate
