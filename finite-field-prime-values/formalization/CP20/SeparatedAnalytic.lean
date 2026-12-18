import CP20.SeparatedFamily

/-!
# The normalized leading coefficient is constant at the separated scale across the polydisc
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Roots
variable {K T ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {R : UniformRing T K}
variable {A : T → ℕ → PowerSeries K} {a Y : PowerSeries K} {m : ℕ} {g τ : K}

variable [IsAlgClosed K] [CharP K 2]

theorem separated_profile {D : ℕ → PowerSeries K}
    (hD : ∀ k ≤ m, Cap (D k) 1) (ht : ‖coeff 0 (D m)‖ = 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hm : 0 < m) (hg : ‖g‖ < 1) (ht' : ‖τ‖ < 1) :
    Shape (separatedSeries g τ D m Y) m (sepRadius g τ) ∧
    Near (sepRadius g τ) (coeff m (separatedSeries g τ D m Y)) ((coeff 1 Y)⁻¹*coeff 0 (D m)) := by
  obtain ⟨M,hj⟩ := separated_jet hg ht' hD hy hc
  have hp := single_peak hD ht hm hy hc
  have hr : sepRadius g τ < 1 := by
    rw [sepRadius_eq];exact (mul_le_of_le_one_right (norm_nonneg _)
      (max_le hg.le ht'.le)).trans_lt hg
  have hs := hp.shape.perturbed (hj.fades.sub (fades_poly _)) hj.nearby hr
  rw [add_sub_cancel,max_eq_right hj.nearby.nonneg] at hs
  refine ⟨hs,?_⟩
  have hh := hj.nearby m
  rw [map_sub,Polynomial.coeff_coe,singleBase,Polynomial.coeff_sub,
    Polynomial.coeff_C,ite_eq_right (by omega),sub_zero,Polynomial.coeff_C_mul,
    head_coeff,ite_eq_left le_rfl] at hh
  exact hh

def separatedOrder (A : ℕ → PowerSeries K) (Y : ι → PowerSeries K)
    (H : Finset ι) (m : ℕ) (g τ : K) :=
  ∑ i ∈ H, orient (wildList (separatedSeries g τ A m (Y i)) g m)


theorem scaled_separated_sheet (hA : ∀ k ≤ m, R.Series (fun x => A x k))
    (hb : ∀ x, ∀ k ≤ m, Cap (A x k) 1) (ht : ∀ x, A x m = a) (ha : ‖coeff 0 a‖ = 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hm : 0 < m) (hg : 0 < ‖g‖)
    (hg' : ‖g‖ < 1) (ht' : ‖τ‖ < 1) :
    R.Mem (fun x => g^2*wildSign (separatedSeries g τ (A x) m Y) g m) := by
  have hp (x) := separated_profile (hb x) (by rw [ht,ha]) hy hc hm hg' ht'
  have hu : ‖(coeff 1 Y)⁻¹*coeff 0 a‖ = 1 := by rw [norm_mul,norm_inv,hc,ha,inv_one,mul_one]
  apply (separated_analytic hA hb hy hc hg' ht').scaled_sign (separated_tail hb hy hc hg' ht')
    (fun x => (hp x).1) (by omega) hg hg'.le hu _ (le_max_of_le_left (sq_nonneg _)) ((sepRadius_lt hg hg' ht').trans hg')
  intro x
  have h := (hp x).2
  rwa [ht] at h

theorem scaled_separated_order {Y : ι → PowerSeries K} {H : Finset ι}
    (hA : ∀ k ≤ m, R.Series (fun x => A x k))
    (hb : ∀ x, ∀ k ≤ m, Cap (A x k) 1) (ht : ∀ x, A x m = a) (ha : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (ht' : ‖τ‖ < 1) :
    R.Mem (fun x => g^2 * (separatedOrder (A x) Y H m g τ^2 + separatedOrder (A x) Y H m g τ)) := by
  have hh (f : ι → K) : (∑ i ∈ H, f i)^2 = ∑ i ∈ H, f i^2 := map_sum (frobenius K 2) _ _
  simp only [separatedOrder,hh,← Finset.sum_add_distrib,Finset.mul_sum]
  exact R.sum (u:=fun i x => g^2*wildSign (separatedSeries g τ (A x) m (Y i)) g m)
    H (fun i hi => scaled_separated_sheet hA hb ht ha (hy i hi) (hc i hi) hm hg hg' ht')

end CP20.Tate
