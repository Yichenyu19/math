import CP20.ReciprocalTest

/-!
# Polynomial trace variation in characteristic two, including multiple roots
-/
noncomputable section
open PowerSeries
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K 2]
variable {A B D : PowerSeries K} {W V U : K[X]} {l t : List K} {b : ℝ} {d n : ℕ}

theorem response_coeff (ha : Cap A 1) (hb : Cap B 1) (ha' : constantCoeff A = 1)
    (hb' : constantCoeff B = 1) (he : Cap (B-A) b) (hu : Cap D 1) (hn : ¬2 ∣ n) :
    ‖coeff n ((euler A*D)^2 * (euler B * B⁻¹)) -
      coeff n ((euler A*D)^2 * (euler A * A⁻¹)) -
      coeff n ((B-A) * euler A * D^2 * (euler A * A⁻¹))‖ ≤ b^2 := by
  have hw : Cap ((euler A*D)^2) 1 := by simpa only [one_pow] using (ha.euler.mul_unit hu).pow 2
  have h := (hw.unit_mul (log_response ha hb ha' hb' he)) n
  rw [mul_sub,mul_sub,map_sub,map_sub,mul_comm _ (euler ((B-A)*A⁻¹)),← odd_square hn] at h
  rw [show (B-A) * euler A * D^2 * (euler A * A⁻¹) = (B-A)*A⁻¹*(euler A*D)^2 by ring]
  exact h

variable [IsAlgClosed K]

theorem polynomial_response (hl : (↑l : Multiset K) = W.roots)
    (ht : (↑t : Multiset K) = V.roots) (hd : 0 < d) (he : 2 ∣ d)
    (hw : W.natDegree = d) (hv : V.natDegree = d) (hm : W.Monic) (hm' : V.Monic)
    (cw : Cap (W:PowerSeries K) 1) (cv : Cap (V:PowerSeries K) 1)
    (ce : Cap ((V:PowerSeries K)-(W:PowerSeries K)) b)
    (cu : Cap (U:PowerSeries K) 1) :
    ‖evalSum t (tracePoly W U) - evalSum l (tracePoly W U) -
      evalSum l (responsePoly W V U)‖ ≤ b^2 := by
  obtain ⟨hg,rg⟩ := rev_trace hd he hw.le (le_refl U.natDegree)
  obtain ⟨hj,rj⟩ := rev_response hd he hw.le hv.le (le_refl U.natDegree)
  rw [trace_at_infinity ht hv hd he hg,trace_at_infinity hl hw hd he hg,
    trace_at_infinity hl hw hd he hj,rg,rj]
  have hf : Cap (rev d V-rev d W) b := by
    rw [← rev_sub]
    apply Cap.rev _ ((Polynomial.natDegree_sub_le V W).trans (max_le hv.le hw.le))
    rw [Polynomial.coe_sub];exact ce
  exact response_coeff (cw.rev hw.le) (cv.rev hv.le)
    ((rev_const hw).trans hm.leadingCoeff) ((rev_const hv).trans hm'.leadingCoeff) hf
    (cu.rev le_rfl) (by omega)

end CP20.Tate
