import CP20.SingleSmall

/-!
# A dominant odd coefficient need not be the one with largest index
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2] {Q : K[X]} {n : ℕ} {r : ℝ}

theorem any_odd_test (ho : ∀ j, n ≤ j → 2 ∣ j → Q.coeff j = 0)
    (hc : 1 ≤ ‖Q.coeff n‖) (hr : r < ‖Q.coeff n‖) :
    ¬∃ A : PowerSeries K, Fades A ∧
      ∀ x, ‖x‖ ≤ 1 → ‖value A x ^ 2 + value A x - Q.eval x‖ ≤ r := by
  classical
  let s := Q.support.filter (fun j => ‖Q.coeff n‖ ≤ ‖Q.coeff j‖)
  have hm : n ∈ s := mem_filter.mpr
    ⟨Polynomial.mem_support_iff.mpr (norm_pos_iff.mp (zero_lt_one.trans_le hc)),le_rfl⟩
  let k := s.max' ⟨_,hm⟩
  have h1 : n ≤ k := le_max' _ _ hm
  have hk := mem_filter.mp (show k ∈ s from max'_mem _ _)
  apply stable_odd_test (n:=k) (fun he => Polynomial.mem_support_iff.mp hk.1 (ho k h1 he))
    (hc.trans hk.2) (hr.trans_le hk.2)
  intro j hj
  by_contra! hh
  have hx : ‖Q.coeff n‖ ≤ ‖Q.coeff j‖ := hk.2.trans hh
  have h : j ∈ s := mem_filter.mpr
    ⟨Polynomial.mem_support_iff.mpr (norm_pos_iff.mp ((zero_lt_one.trans_le hc).trans_le hx)),hx⟩
  exact hj.not_ge (le_max' _ _ h)

end CP20.Tate
