import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! Standalone unchanged proof of the Chebyshev square tail from the
R04 Mathlib bridge (apart from the namespace). -/

open scoped BigOperators Nat.Prime

namespace GreavesMertens

private theorem prime_log_sq_block (s : Finset ℕ) {w : ℝ} (hw : 0 < w)
    (hp : ∀ p ∈ s, p.Prime) (hlo : ∀ p ∈ s, w ≤ (p : ℝ))
    (hhi : ∀ p ∈ s, (p : ℝ) ≤ 2*w) :
    ∑ p ∈ s, Real.log (p : ℝ) / (p : ℝ)^2 ≤ (2 * Real.log 4) / w := by
  have hsubset : s ⊆ Nat.primesLE ⌊2*w⌋₊ := by
    intro p h
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hhi p h), hp p h⟩
  have hsum : ∑ p ∈ s, Real.log (p : ℝ) ≤ Real.log 4 * (2*w) := by
    calc
      _ ≤ ∑ p ∈ Nat.primesLE ⌊2*w⌋₊, Real.log (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsubset (by intros; exact Real.log_natCast_nonneg _)
      _ = Chebyshev.theta (2*w) := (Chebyshev.theta_eq_sum_primesLE _).symm
      _ ≤ _ := Chebyshev.theta_le_log4_mul_x (by positivity)
  calc
    _ ≤ ∑ p ∈ s, Real.log (p : ℝ) / w^2 := by
      apply Finset.sum_le_sum
      intro p h
      apply div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) (by positivity : 0 < w^2)
      exact pow_le_pow_left₀ hw.le (hlo p h) 2
    _ = (∑ p ∈ s, Real.log (p : ℝ)) / w^2 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ (Real.log 4 * (2*w)) / w^2 := div_le_div_of_nonneg_right hsum (by positivity)
    _ = _ := by field_simp

private theorem prime_log_sq_tail_aux (k : ℕ) (s : Finset ℕ) (w : ℝ) (hw : 0 < w)
    (hp : ∀ p ∈ s, p.Prime) (hlo : ∀ p ∈ s, w ≤ (p : ℝ))
    (hhi : ∀ p ∈ s, (p : ℝ) < (2 : ℝ)^k * w) :
    ∑ p ∈ s, Real.log (p : ℝ) / (p : ℝ)^2 ≤ (4 * Real.log 4) / w := by
  induction k generalizing s w with
  | zero =>
    have he : s = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun p hm => ?_
      have hh := hhi p hm
      simp only [pow_zero, one_mul] at hh
      exact (not_lt_of_ge (hlo p hm)) hh
    rw [he, Finset.sum_empty]
    positivity
  | succ k ih =>
    let P : ℕ → Prop := fun p => (p : ℝ) < 2 * w
    have h₁ := prime_log_sq_block (s.filter P) hw
      (fun p h => hp p (Finset.mem_filter.mp h).1)
      (fun p h => hlo p (Finset.mem_filter.mp h).1)
      (fun p h => (Finset.mem_filter.mp h).2.le)
    have h₂ := ih (s.filter (fun p => ¬ P p)) (2*w) (by positivity)
      (fun p h => hp p (Finset.mem_filter.mp h).1)
      (fun p h => le_of_not_gt (Finset.mem_filter.mp h).2)
      (fun p h => by
        have hh := hhi p (Finset.mem_filter.mp h).1
        rwa [pow_succ, mul_assoc] at hh)
    rw [← Finset.sum_filter_add_sum_filter_not s P]
    calc
      _ ≤ (2 * Real.log 4) / w + (4 * Real.log 4) / (2*w) := add_le_add h₁ h₂
      _ = _ := by field_simp; norm_num

/-- Uniform finite version of the Chebyshev tail used in R37. -/
theorem prime_log_sq_tail (s : Finset ℕ) {w : ℝ} (hw : 0 < w)
    (hp : ∀ p ∈ s, p.Prime) (hlo : ∀ p ∈ s, w ≤ (p : ℝ)) :
    ∑ p ∈ s, Real.log (p : ℝ) / (p : ℝ)^2 ≤ (4 * Real.log 4) / w := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((s.sup id : ℕ) / w) (by norm_num : (1 : ℝ) < 2)
  apply prime_log_sq_tail_aux k s w hw hp hlo
  intro p hps
  have hs : p ≤ s.sup id := Finset.le_sup (f := id) hps
  exact (Nat.cast_le.mpr hs).trans_lt <| (div_lt_iff₀ hw).mp hk

#print axioms prime_log_sq_tail

end GreavesMertens

#print axioms GreavesMertens.prime_log_sq_block

#print axioms GreavesMertens.prime_log_sq_tail_aux
