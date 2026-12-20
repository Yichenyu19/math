import CP20.DistinctNecessary

/-!
# A reusable small-solution criterion, even when only a scalar multiple was shown integral
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K σ ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {m n : ℕ} {g τ r : K} {a : PowerSeries K} {Y : ι → PowerSeries K} {H : Finset ι}

theorem as_small {Z : (σ → integers K) → K} {c : K} {b : ℝ}
    (hc : c ≠ 0) (hs : PolyApprox id (fun x => c*(Z x^2+Z x)))
    (hb : 0 ≤ b) (hb' : b < 1) (hz : ∀ x, ‖Z x^2+Z x‖ ≤ b) :
    HasAS (fun x => Z x^2+Z x) := by
  let R := analyticRing (id : (σ → integers K) → σ → integers K)
  have h : R.Mem (fun x => Z x^2+Z x) :=
    hs.cancel_scalar hc (fun x => (hz x).trans hb'.le)
  exact ⟨_,(analytic_iff.mpr (R.normalize h hb hb' hz)).disc,fun x => normalize_eq (Z x)⟩

theorem scaled_boxCode (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1) (hr : ‖r‖ ≤ 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ < 1) :
    PolyApprox id (fun x => g^2 * boxCode a r Y H m n g τ x) := by
  let R := analyticRing (id : (BoxIndex m n → integers K) → BoxIndex m n → integers K)
  have hu (k) (_ : k ≤ m) : R.Series (fun x => coefficientBox a r x k) :=
    fun j => analytic_iff.mp (box_coeff_analytic ha hr k j)
  exact scaled_separated_order (A:=fun x => coefficientBox a r x) hu
    (fun x k _ => box_bounded ha hr x k) (box_leading a r) ht hy hc hm hg hg' hτ

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem jump_zero {F : Polynomial K} (hf : PeakLevel F m) (he : 2 ∣ m)
    (hd : D (J Y 1) H = 0) : jumpTrace F Y H 0 = 0 := by
  unfold jumpTrace Tjump
  simp only [pow_zero,pow_one,level_Tzero hf.degree hf.positive he,div_eq_mul_inv,
    ← Finset.mul_sum]
  rw [show ∑ i ∈ H, (J Y 1 i)⁻¹ = 0 from hd,mul_zero]

end CP20.Tate
