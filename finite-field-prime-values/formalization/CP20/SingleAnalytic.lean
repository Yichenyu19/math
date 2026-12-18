import CP20.SingleFamily

/-!
# The normalized leading coefficient is constant modulo |g|² across the polydisc
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Roots
variable {K T ι : Type} [NormedField K] [IsUltrametricDist K] {R : UniformRing T K}
variable {A : T → ℕ → PowerSeries K} {a Y : PowerSeries K} {m : ℕ} {g : K}

theorem single_profile {D : ℕ → PowerSeries K}
    (hD : ∀ k ≤ m, Cap (D k) 1) (ht : ‖coeff 0 (D m)‖ = 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hm : 0 < m) (hg : ‖g‖ < 1) :
    Shape (singleSeries (g^2) D m Y) m ‖g^2‖ ∧
    Near ‖g^2‖ (coeff m (singleSeries (g^2) D m Y)) ((coeff 1 Y)⁻¹*coeff 0 (D m)) := by
  obtain ⟨M,hj⟩ := single_jet (contraction_square hg) hD hy hc
  have hp := single_peak hD ht hm hy hc
  have hs := hp.shape.perturbed (hj.fades.sub (fades_poly _)) hj.nearby (contraction_square hg)
  rw [add_sub_cancel,max_eq_right (norm_nonneg _)] at hs
  refine ⟨hs,?_⟩
  have hh := hj.nearby m
  rw [map_sub,Polynomial.coeff_coe,singleBase,Polynomial.coeff_sub,
    Polynomial.coeff_C,ite_eq_right (by omega),sub_zero,Polynomial.coeff_C_mul,
    head_coeff,ite_eq_left le_rfl] at hh
  exact hh

def singleOrder (A : ℕ → PowerSeries K) (Y : ι → PowerSeries K)
    (H : Finset ι) (m : ℕ) (g : K) :=
  ∑ i ∈ H, orient (wildList (singleSeries (g^2) A m (Y i)) g m)

variable [IsAlgClosed K] [CharP K 2] [CompleteSpace K]

theorem scaled_single_sheet (hA : ∀ k ≤ m, R.Series (fun x => A x k))
    (hb : ∀ x, ∀ k ≤ m, Cap (A x k) 1) (ht : ∀ x, A x m = a) (ha : ‖coeff 0 a‖ = 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hm : 0 < m) (hg : 0 < ‖g‖)
    (hg' : ‖g‖ < 1) :
    R.Mem (fun x => g^2*wildSign (singleSeries (g^2) (A x) m Y) g m) := by
  have hp (x) := single_profile (hb x) (by rw [ht,ha]) hy hc hm hg'
  have hu : ‖(coeff 1 Y)⁻¹*coeff 0 a‖ = 1 := by rw [norm_mul,norm_inv,hc,ha,inv_one,mul_one]
  apply (single_analytic hA hy hc hg').scaled_sign (single_tail hb hy hc hg')
    (fun x => (hp x).1) (by omega) hg hg'.le hu _ (norm_nonneg _) (contraction_square hg')
  intro x
  have h := (hp x).2
  rwa [ht] at h

theorem scaled_single_order {Y : ι → PowerSeries K} {H : Finset ι}
    (hA : ∀ k ≤ m, R.Series (fun x => A x k))
    (hb : ∀ x, ∀ k ≤ m, Cap (A x k) 1) (ht : ∀ x, A x m = a) (ha : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) :
    R.Mem (fun x => g^2 * (singleOrder (A x) Y H m g^2 + singleOrder (A x) Y H m g)) := by
  have hh (f : ι → K) : (∑ i ∈ H, f i)^2 = ∑ i ∈ H, f i^2 := map_sum (frobenius K 2) _ _
  simp only [singleOrder,hh,← Finset.sum_add_distrib,Finset.mul_sum]
  exact R.sum (u:=fun i x => g^2*wildSign (singleSeries (g^2) (A x) m (Y i)) g m)
    H (fun i hi => scaled_single_sheet hA hb ht ha (hy i hi) (hc i hi) hm hg hg')

end CP20.Tate
