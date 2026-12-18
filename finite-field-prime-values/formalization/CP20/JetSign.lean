import CP20.MergeZero

/-!
# Quantitative sign and translation estimates from a coefficient jet
-/
noncomputable section
open PowerSeries IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
open CP20.Roots
open CP20.Disc (theta)
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [CharP K 2] [IsAlgClosed K]
variable {A : PowerSeries K} {F T : K[X]} {d : ℕ} {g : K}

theorem JetBound.sign (h : JetBound A (F:PowerSeries K) (T:PowerSeries K) ‖g^2‖)
    (hp : PeakLevel F d) (he : 4 ∣ d) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) :
    let R := (↑(discRoots (wild A g) (2*d)) : Multiset K)
    R.card = 2*d ∧ R.Nodup ∧
    (∀ x, x ∈ R ↔ ‖x‖ ≤ 1 ∧ HasSum (fun n => coeff n A*x^(2*n)) (g*x)) ∧
    ∀ l : List K, ↑l = R →
      Near (‖g‖^2) (orient l^2+orient l)
        ((g⁻¹)^2 * (discP (F:PowerSeries K) d + discResponse (F:PowerSeries K) (T:PowerSeries K) d)) ∧
      Near ‖g‖ (theta l) (g⁻¹*discS (F:PowerSeries K) d) := by
  have hq := contraction_square hg'
  have hf := h.fades.sub (fades_poly F)
  have hs := hp.shape.perturbed hf h.nearby hq
  rw [add_sub_cancel,max_eq_right (norm_nonneg _),norm_pow] at hs
  obtain ⟨hr,hn,hx,hz⟩ := hs.disc_sign hp.positive he hg hg'.le
  refine ⟨hr,hn,hx,?_⟩
  intro l hl
  obtain ⟨h1,h2⟩ := hz l hl
  constructor
  · have ha := hp.shape.expansion hp.positive (by omega) hf h.nearby hq (fades_poly T) h.next
    rw [add_sub_cancel,max_self,norm_pow] at ha
    apply h1.trans
    rw [Near,← mul_sub,norm_mul,norm_pow,norm_inv,inv_pow,
      inv_mul_le_iff₀ (pow_pos hg _),← sq]
    exact ha
  have hl' : ‖g‖^2 ≤ ‖g‖ := by rw [sq];exact mul_le_of_le_one_left hg.le hg'.le
  have h3 := hp.shape.S_near hp.positive (by omega) hf h.nearby hq
  rw [add_sub_cancel,Near,norm_pow] at h3
  refine Near.trans (le_trans h2 hl') ?_
  rw [Near,← mul_sub,norm_mul,norm_inv,inv_mul_le_iff₀ hg,← sq]
  exact h3

end CP20.Tate
