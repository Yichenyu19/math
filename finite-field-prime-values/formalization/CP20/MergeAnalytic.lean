import CP20.MergeFamily

/-!
# The normalized leading coefficient is constant modulo |g|² across the polydisc
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Roots
variable {K T ι : Type} [NormedField K] [IsUltrametricDist K] {R : UniformRing T K}
variable {A : T → ℕ → PowerSeries K} {a Y : PowerSeries K} {m : ℕ} {g δ : K}

theorem merged_profile {D : ℕ → PowerSeries K}
    (hD : ∀ k ≤ m, Cap (D k) 1) (ht : ‖coeff 0 (D m)‖ = 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hm : 0 < m) (hg : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1) :
    Shape (mergedSeries (g^2) δ D m Y) (2*m) ‖g^2‖ ∧
    Near ‖g^2‖ (coeff (2*m) (mergedSeries (g^2) δ D m Y)) ((coeff 1 Y)⁻¹*coeff 0 (D m)) := by
  obtain ⟨M,hj⟩ := merged_jet (contraction_square hg) hδ hD hy hc
  have hp := merged_peak hδ hD ht hm hy hc
  have hs := hp.shape.perturbed (hj.fades.sub (fades_poly _)) hj.nearby (contraction_square hg)
  rw [add_sub_cancel,max_eq_right (norm_nonneg _)] at hs
  refine ⟨hs,?_⟩
  have hh := hj.nearby (2*m)
  rw [map_sub,Polynomial.coeff_coe,mergeBase,Polynomial.coeff_sub,
    Polynomial.coeff_C,ite_eq_right (by omega),sub_zero,Polynomial.coeff_C_mul,
    ← head_comp,common_top D (centre_degree δ) (centre_monic δ) m] at hh
  exact hh

def mergedOrder (A : ℕ → PowerSeries K) (Y : ι → PowerSeries K)
    (H : Finset ι) (m : ℕ) (δ g : K) :=
  ∑ i ∈ H, orient (wildList (mergedSeries (g^2) δ A m (Y i)) g (2*m))

variable [IsAlgClosed K] [CharP K 2] [CompleteSpace K]

theorem scaled_merged_sheet (hA : ∀ k ≤ m, R.Series (fun x => A x k))
    (hb : ∀ x, ∀ k ≤ m, Cap (A x k) 1) (ht : ∀ x, A x m = a) (ha : ‖coeff 0 a‖ = 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hm : 0 < m) (hg : 0 < ‖g‖)
    (hg' : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1) :
    R.Mem (fun x => g^2*wildSign (mergedSeries (g^2) δ (A x) m Y) g (2*m)) := by
  have hp (x) := merged_profile (hb x) (by rw [ht,ha]) hy hc hm hg' hδ
  have hu : ‖(coeff 1 Y)⁻¹*coeff 0 a‖ = 1 := by rw [norm_mul,norm_inv,hc,ha,inv_one,mul_one]
  apply (merged_analytic hA hy hc hg' hδ).scaled_sign (merged_tail hb hy hc hg' hδ)
    (fun x => (hp x).1) (by omega) hg hg'.le hu _ (norm_nonneg _) (contraction_square hg')
  intro x
  have h := (hp x).2
  rwa [ht] at h

theorem scaled_merged_order {Y : ι → PowerSeries K} {H : Finset ι}
    (hA : ∀ k ≤ m, R.Series (fun x => A x k))
    (hb : ∀ x, ∀ k ≤ m, Cap (A x k) 1) (ht : ∀ x, A x m = a) (ha : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1) :
    R.Mem (fun x => g^2 * (mergedOrder (A x) Y H m δ g^2 + mergedOrder (A x) Y H m δ g)) := by
  have hh (f : ι → K) : (∑ i ∈ H, f i)^2 = ∑ i ∈ H, f i^2 := map_sum (frobenius K 2) _ _
  simp only [mergedOrder,hh,← Finset.sum_add_distrib,Finset.mul_sum]
  exact R.sum (u:=fun i x => g^2*wildSign (mergedSeries (g^2) δ (A x) m (Y i)) g (2*m))
    H (fun i hi => scaled_merged_sheet hA hb ht ha (hy i hi) (hc i hi) hm hg hg' hδ)

end CP20.Tate
