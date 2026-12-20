import CP20.SeparatedEquation

/-!
# Quantitative jet sign bounds at two scales, for non-polynomial perturbations
-/
noncomputable section
open PowerSeries IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
open CP20.Roots
open CP20.Disc (theta)
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [CharP K 2] [IsAlgClosed K]
variable {A T : PowerSeries K} {F : K[X]} {d : ℕ} {g : K} {r : ℝ}

theorem JetBound.sign_at (h : JetBound A (F:PowerSeries K) T (‖g‖*r)) (ht : Fades T)
    (hp : PeakLevel F d) (he : 4 ∣ d) (hg : 0 < ‖g‖) (hg' : ‖g‖ ≤ r) (hr : r < 1) :
    let R := (↑(discRoots (wild A g) (2*d)) : Multiset K)
    R.card = 2*d ∧ R.Nodup ∧
    (∀ x, x ∈ R ↔ ‖x‖ ≤ 1 ∧ HasSum (fun n => coeff n A*x^(2*n)) (g*x)) ∧
    ∀ l : List K, ↑l = R →
      Near (r^2) (orient l^2+orient l)
        ((g⁻¹)^2 * (discP (F:PowerSeries K) d + discResponse (F:PowerSeries K) T d)) ∧
      Near r (theta l) (g⁻¹*discS (F:PowerSeries K) d) := by
  have hb := hg'.trans hr.le
  have hr' := hg.le.trans hg'
  have hq := (mul_lt_of_lt_one_right hg hr).trans_le hb
  have h1' : ‖g‖*r ≤ r^2 := by rw [sq];exact mul_le_mul_of_nonneg_right hg' hr'
  have h2' : ‖g‖*r ≤ r := mul_le_of_le_one_left hr' hb
  have hf := h.fades.sub (fades_poly F)
  have hs := hp.shape.perturbed hf h.nearby hq
  rw [add_sub_cancel,max_eq_right (mul_nonneg hg.le hr')] at hs
  obtain ⟨hv,hn,hx,hz⟩ := hs.disc_sign hp.positive he hg hb
  refine ⟨hv,hn,hx,?_⟩
  intro l hl
  obtain ⟨h1,h2⟩ := hz l hl
  constructor
  · have ha := hp.shape.expansion hp.positive (by omega) hf h.nearby hq ht h.next
    rw [add_sub_cancel,max_self,mul_pow] at ha
    refine Near.trans (le_trans h1 h1') ?_
    rw [Near,← mul_sub,norm_mul,norm_pow,norm_inv,inv_pow,inv_mul_le_iff₀ (pow_pos hg _)]
    exact ha
  have h3 := hp.shape.S_near hp.positive (by omega) hf h.nearby hq
  rw [add_sub_cancel,Near] at h3
  refine Near.trans (le_trans h2 h2') ?_
  rw [Near,← mul_sub,norm_mul,norm_inv,inv_mul_le_iff₀ hg]
  exact h3

end CP20.Tate
