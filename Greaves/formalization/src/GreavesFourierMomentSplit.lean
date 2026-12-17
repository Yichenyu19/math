import GreavesFourierPeriod

namespace GreavesFinite

open Finset
open scoped BigOperators

private theorem norm_signedFourierValue {k : ℕ} (i : Fin k ⊕ Fin k) (z : ℂ) :
    ‖signedFourierValue i z‖ = ‖z‖ := by
  cases i <;> simp [signedFourierValue]

theorem moment_signed_tuple_norm_sum [Fintype σ] (c : σ → ℂ) (k : ℕ) :
    (∑ f : (Fin k ⊕ Fin k → σ), ‖tupleFourierCoeff c f‖) =
      (∑ x : σ, ‖c x‖) ^ (2*k) := by
  classical
  simp_rw [tupleFourierCoeff, norm_prod, norm_signedFourierValue]
  rw [← Fintype.prod_sum (fun (_ : Fin k ⊕ Fin k) (x : σ) => ‖c x‖)]
  simp [two_mul]

theorem tupleFourierPhase_unit [Fintype σ] (phase : σ → ℂ) (hUnit : ∀ j, ‖phase j‖ = 1)
    {k : ℕ} (f : Fin k ⊕ Fin k → σ) :
    ‖tupleFourierPhase phase f‖ = 1 := by
  simp [tupleFourierPhase, norm_prod, norm_signedFourierValue, hUnit]

/-- The exact finite moment is bounded by the diagonal contribution
    plus one incomplete period times the full L1 coefficient budget to
    the 2k-th power. The only off-diagonal input is a nontrivial root of
    unity of an explicitly bounded period. -/
theorem Fourier_even_moment_split [Fintype σ] (c phase : σ → ℂ)
    (hUnit : ∀ x, ‖phase x‖ = 1) (b Q s W k : ℕ) (hb : 0 < b)
    (diag : (Fin k ⊕ Fin k → σ) → Prop) [DecidablePred diag]
    (hOff : ∀ f, ¬ diag f → ∃ q : ℕ, 0 < q ∧ q ≤ Q ∧
      (tupleFourierPhase phase f)^q = 1 ∧ tupleFourierPhase phase f ≠ 1) :
    (∑ y ∈ Finset.range W, ‖∑ x : σ, c x * (phase x)^((s+y)/b)‖ ^ (2*k)) ≤
      (W : ℝ) * ∑ f ∈ Finset.univ.filter diag, ‖tupleFourierCoeff c f‖
      + (↑(b*Q : ℕ) : ℝ) * (∑ x : σ, ‖c x‖)^(2*k) := by
  classical
  let P (f : Fin k ⊕ Fin k → σ) := tupleFourierPhase phase f
  let C (f : Fin k ⊕ Fin k → σ) : ℝ := ‖tupleFourierCoeff c f‖
  have hP : ∀ f, ‖P f‖ = 1 := tupleFourierPhase_unit phase hUnit
  have hBound : ∀ f, ‖∑ y ∈ Finset.range W, (P f)^((s+y)/b)‖ ≤
      if diag f then (W : ℝ) else ↑(b*Q : ℕ) := by
    intro f
    by_cases hf : diag f
    · rw [ite_eq_left hf]
      exact (norm_sum_le _ _).trans_eq (by simp [norm_pow, hP])
    · rw [ite_eq_right hf]
      obtain ⟨q, hq, hqQ, hRoot, hNe⟩ := hOff f hf
      exact (sampled_root_of_unity_window_bound (P f) b q s W hb hq (hP f) hRoot hNe).trans
        (by exact_mod_cast Nat.mul_le_mul_left b hqQ)
  have hFirst : (∑ y ∈ Finset.range W, ‖∑ x : σ, c x * (phase x)^((s+y)/b)‖ ^ (2*k)) ≤
      ∑ f : (Fin k ⊕ Fin k → σ), C f * (if diag f then (W : ℝ) else ↑(b*Q : ℕ)) := by
    exact (complex_even_moment_triangle c phase (Finset.range W) (fun y => (s+y)/b) k).trans
      (Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (hBound f) (norm_nonneg _)))
  have hSeparate : (∑ f : (Fin k ⊕ Fin k → σ), C f *
      (if diag f then (W : ℝ) else ↑(b*Q : ℕ))) =
        (W : ℝ) * ∑ f ∈ Finset.univ.filter diag, C f
      + (↑(b*Q : ℕ) : ℝ) * ∑ f ∈ Finset.univ.filter (fun f => ¬ diag f), C f := by
    simp only [mul_ite]
    rw [Finset.sum_ite, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  rw [hSeparate] at hFirst
  have hTail : (∑ f ∈ Finset.univ.filter (fun f => ¬diag f), C f) ≤
      (∑ x : σ, ‖c x‖)^(2*k) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
      (fun _ _ _ => by dsimp [C]; positivity)).trans_eq ?_
    exact moment_signed_tuple_norm_sum c k
  exact hFirst.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hTail (by positivity)))

#print axioms moment_signed_tuple_norm_sum
#print axioms Fourier_even_moment_split

end GreavesFinite

#print axioms GreavesFinite.norm_signedFourierValue
