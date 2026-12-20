import CP20.LeadingShift

/-!
# Isolating a single inadmissible end in a joint analytic AS class
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K ι κ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {m n : ℕ} {g τ r s : K} {a b : PowerSeries K}
variable {Y : ι → PowerSeries K} {Z : κ → PowerSeries K} {H : Finset ι} {L : Finset κ}

theorem distinct_necessary (ha : Cap a 1) (ha' : ‖coeff 0 a‖ = 1) (hr : ‖r‖ ≤ 1)
    (hb : Cap b 1) (hb' : ‖coeff 0 b‖ = 1) (hs : ‖s‖ ≤ 1) (hd : ‖r-s‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hz : ∀ i ∈ L, Cap (Z i) 1) (hk : ∀ i ∈ L, ‖coeff 1 (Z i)‖ = 1)
    (hm : 44 ≤ m) (he : 4 ∣ m) (hn : 2 ≤ n)
    (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ < 1)
    (hv : Vseries Y H ≠ 0 → ‖V (J Y 0) (J Y 1) H‖ = 1)
    (h : HasAS (boxCode a r Y H m n g τ + boxCode b s Z L m n g τ)) :
    Vseries Y H = 0 := by
  by_contra h0
  obtain ⟨F,hF,hB,hS⟩ := S_unit ha' hm (by omega)
  have hA := isolate_test ha hF hB (d:=(r-s)⁻¹) (by rw [norm_inv,hd,inv_one])
  obtain ⟨f,hf,hl⟩ := h.line (boxPath hA hr) (boxPath_analytic hA hr)
  let c := leadingPart (Polynomial.C (coeff 0 b)*Polynomial.X^m) m g
    (D (J Z 1) L) (V (J Z 0) (J Z 1) L)
  have h1 : 1 < ‖g‖⁻¹ := (one_lt_inv₀ hg).mpr hg'
  have h2 : ‖g‖⁻¹ < (‖g‖⁻¹)^2 := by rw [sq];exact lt_mul_of_one_lt_right (by positivity) h1
  apply leading_test_shift hF (by omega) (by omega) (hv h0) hS (D (J Y 1) H) c hg hg' h2
  refine ⟨f,hf,?_⟩
  intro x hx
  rw [hl x hx,Pi.add_apply]
  have hne : r ≠ s := sub_ne_zero.mp (norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero))
  have h3 := boxCode_main ha ha' hr hy hc (by omega) he hg hg' hτ (boxPath (n:=n) hA hr x)
  have h4 := boxCode_main hb hb' hs hz hk (by omega) he hg hg' hτ (boxPath (n:=n) hA hr x)
  rw [boxPath_head hA hr hn hx,isolate_head hF] at h3
  rw [isolate_partner hA hr hne hn hx] at h4
  exact h3.add h4

end CP20.Tate
