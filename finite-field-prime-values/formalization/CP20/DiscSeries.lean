import CP20.TruncationDisc

/-!
# Uniform approximation and fourth-power contraction on the unit disc
-/
noncomputable section
open scoped Classical
open Finset IsUltrametricDist Filter Topology
namespace CP20.Disc
variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {a : ℕ → K} {c x y : K} {d N : ℕ} {η : ℝ}

def series (a : ℕ → K) (x : K) := ∑' k, a k*x^(4*k)

theorem powers_near (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (k : ℕ) :
    ‖x^k-y^k‖ ≤ ‖x-y‖ := by
  rw [← geom_sum₂_mul,norm_mul]
  refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans_eq (one_mul _)
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i _
  rw [norm_mul,norm_pow,norm_pow]
  exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hx) (pow_le_one₀ (norm_nonneg _) hy)
    (pow_nonneg (norm_nonneg _) _) zero_le_one).trans_eq (one_mul _)

theorem series_sum [CompleteSpace K] (h : Restricted a c d η) (hx : ‖x‖ ≤ 1) :
    HasSum (fun k => a k*x^(4*k)) (series a x) := by
  apply Summable.hasSum
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  refine squeeze_zero_norm ?_ (tendsto_zero_iff_norm_tendsto_zero.mp h.vanish)
  intro n
  rw [norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hx)
    (norm_nonneg _)).trans_eq (mul_one _)

theorem series_close [CompleteSpace K] (h : Restricted a c d η) (hx : ‖x‖ ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (hN : ∀ k ≥ N, ‖a k‖ ≤ b) :
    ‖series a x - ∑ k ∈ range N, a k*x^(4*k)‖ ≤ b := by
  let f := fun k => a k*x^(4*k)
  let g := fun k => if k < N then f k else 0
  have hg : HasSum g (∑ k ∈ range N, a k*x^(4*k)) := by
    have hh : HasSum g (∑ k ∈ range N, g k) := hasSum_sum_of_ne_finset_zero
      (fun k hk => ite_eq_right (mt Finset.mem_range.mpr hk))
    have he : ∑ k ∈ range N, g k = ∑ k ∈ range N, f k :=
      Finset.sum_congr rfl (fun k hk => ite_eq_left (Finset.mem_range.mp hk))
    rwa [he] at hh
  apply norm_hasSum ((series_sum h hx).sub hg) hb
  intro k
  by_cases hk : k < N
  · rw [show g k = f k from ite_eq_left hk,show f k = _ from rfl,sub_self,norm_zero]
    exact hb
  rw [show g k = 0 from ite_eq_right hk,sub_zero,norm_mul,norm_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hx)
    (norm_nonneg _)).trans ((mul_one _).le.trans (hN k (not_lt.mp hk)))

variable [CharP K 2]

theorem term_lipschitz (h : Restricted a c d η)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (k : ℕ) :
    ‖a k*x^(4*k) - a k*y^(4*k)‖ ≤ ‖x-y‖^4 := by
  rw [← mul_sub,norm_mul,mul_comm 4 k,pow_mul,pow_mul]
  have he : (x^k)^4-(y^k)^4 = (x^k-y^k)^4 := (sub_pow_char_pow _ _ 2 (p:=2)).symm
  rw [he,norm_pow]
  exact (mul_le_mul (h.integral _) (pow_le_pow_left₀ (norm_nonneg _) (powers_near hx hy k) _)
    (pow_nonneg (norm_nonneg _) _) zero_le_one).trans_eq (one_mul _)

theorem series_lipschitz [CompleteSpace K] (h : Restricted a c d η)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖series a x - series a y‖ ≤ ‖x-y‖^4 :=
  norm_hasSum ((series_sum h hx).sub (series_sum h hy))
    (pow_nonneg (norm_nonneg _) _) (term_lipschitz h hx hy)

theorem poly_lipschitz (h : Restricted a c d η) (N : ℕ)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(∑ k ∈ range N, a k*x^(4*k)) - (∑ k ∈ range N, a k*y^(4*k))‖ ≤ ‖x-y‖^4 := by
  rw [← Finset.sum_sub_distrib]
  exact norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (norm_nonneg _) _)
    (fun k _ => term_lipschitz h hx hy k)

end CP20.Disc
