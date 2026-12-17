import GreavesDyadicWeighted

namespace GreavesFinite

open Finset
open scoped BigOperators

/-- Denominator LCM of one tuple of frequencies. -/
def denominatorTupleLCM {n : ℕ} (v : Fin n → ℕ) : ℕ := (Finset.univ : Finset (Fin n)).lcm v

theorem denominatorTupleLCM_pos {n : ℕ} (v : Fin n → ℕ) (hv : ∀ i, 0 < v i) :
    0 < denominatorTupleLCM v :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i _ => (hv i).ne'))

theorem denominatorTupleLCM_le {n M : ℕ} (v : Fin n → ℕ)
    (hv : ∀ i, 0 < v i) (hM : ∀ i, v i ≤ M) :
    denominatorTupleLCM v ≤ M^n := by
  have hd : denominatorTupleLCM v ∣ ∏ i : Fin n, v i :=
    Finset.lcm_dvd fun i hi => Finset.dvd_prod_of_mem v hi
  have hp : 0 < ∏ i : Fin n, v i := Finset.prod_pos (fun i _ => hv i)
  exact (Nat.le_of_dvd hp hd).trans (by
    have hh : (∏ i : Fin n, v i) ≤ ∏ _i : Fin n, M := Finset.prod_le_prod (fun i _ => hM i)
    simpa using hh)

/-- At fixed Q there are no more denominator tuples than choices of one
    divisor of Q at every coordinate. This bound does not assume that
    every such choice actually attains Q. -/
theorem denominatorTuple_fibre_card_le {n : ℕ} (S : Finset (Fin n → ℕ)) {Q : ℕ} (hQ : 0 < Q) :
    (S.filter (fun v => denominatorTupleLCM v = Q)).card ≤ Q.divisors.card ^ n := by
  classical
  apply le_trans (Finset.card_le_card (t := Fintype.piFinset (fun _i : Fin n => Q.divisors)) ?_)
  · rw [Fintype.card_piFinset]
    simp
  · intro v hv
    have hQv := (Finset.mem_filter.mp hv).2
    apply Fintype.mem_piFinset.mpr
    intro i
    have hd : v i ∣ denominatorTupleLCM v := Finset.dvd_lcm (Finset.mem_univ i)
    exact Nat.mem_divisors.mpr ⟨hQv ▸ hd, hQ.ne'⟩

/-- Sum fixed-denominator estimates by the exact finite LCM fibres. -/
theorem denominatorTuple_grouped_sum_bound {n M : ℕ} (S : Finset (Fin n → ℕ))
    (w : (Fin n → ℕ) → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hv : ∀ v ∈ S, ∀ i, 0 < v i ∧ v i ≤ M)
    (hw : ∀ v ∈ S, (denominatorTupleLCM v : ℝ) * w v ≤ B) :
    (∑ v ∈ S, w v) ≤
      B * (∑ Q ∈ Finset.Icc 1 (M^n), (Q.divisors.card : ℝ)^n / (Q : ℝ)) := by
  classical
  let t := Finset.Icc 1 (M^n)
  have hMaps : ∀ v ∈ S, denominatorTupleLCM v ∈ t := by
    intro v hm
    have hpos := denominatorTupleLCM_pos v (fun i => (hv v hm i).1)
    have hle := denominatorTupleLCM_le v (fun i => (hv v hm i).1) (fun i => (hv v hm i).2)
    exact Finset.mem_Icc.mpr ⟨hpos, hle⟩
  rw [← Finset.sum_fiberwise_of_maps_to hMaps w, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro Q hQt
  let fibre := S.filter (fun v => denominatorTupleLCM v = Q)
  have hQ : 0 < Q := (Finset.mem_Icc.mp hQt).1
  have hQR : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hfibre : (fibre.card : ℝ) ≤ (Q.divisors.card : ℝ)^n := by
    exact_mod_cast denominatorTuple_fibre_card_le S hQ
  calc
    ∑ v ∈ fibre, w v ≤ ∑ _v ∈ fibre, B / (Q : ℝ) := by
      apply Finset.sum_le_sum
      intro v hmem
      obtain ⟨hvS, hvQ⟩ := Finset.mem_filter.mp hmem
      have hb := hw v hvS
      rw [hvQ, mul_comm] at hb
      exact (le_div_iff₀ hQR).2 hb
    _ = (fibre.card : ℝ) * (B / (Q : ℝ)) := by simp
    _ ≤ (Q.divisors.card : ℝ)^n * (B / (Q : ℝ)) :=
      mul_le_mul_of_nonneg_right hfibre (div_nonneg hB hQR.le)
    _ = B * ((Q.divisors.card : ℝ)^n / (Q : ℝ)) := by ring

/-- Fixed dyadic bands' diagonal contribution to the moment, allowing all
    denominators in the prescribed finite tuple set. Leaves only the
    standard divisor-power harmonic sum and the non-diagonal estimates. -/
theorem total_dyadic_diagonal_coefficient_sum_bound {n M : ℕ}
    (S : Finset (Fin n → ℕ)) (U : Fin n → ℕ) (H D : ℝ)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hU : ∀ i, 0 < U i)
    (hv : ∀ v ∈ S, ∀ i, U i ≤ v i ∧ v i ≤ M)
    (coef : (Fin n → ℕ) → Fin n → ℤ → ℝ)
    (hc : ∀ v ∈ S, ∀ a ∈ dyadicDiagonal v U, ∀ i,
      |coef v i (a i)| ≤ D * dyadicFourierMajorant H (v i) (U i)) :
    (∑ v ∈ S, ∑ a ∈ dyadicDiagonal v U, ∏ i : Fin n, |coef v i (a i)|) ≤
      (D * (8 * Real.sqrt H))^n *
        ∑ Q ∈ Finset.Icc 1 (M^n), (Q.divisors.card : ℝ)^n / (Q : ℝ) :=
  denominatorTuple_grouped_sum_bound S _ _
    (pow_nonneg (mul_nonneg hD (mul_nonneg (by norm_num) (Real.sqrt_nonneg H))) _)
    (fun v hm i => ⟨(hU i).trans_le (hv v hm i).1, (hv v hm i).2⟩)
    (fun v hm => dyadic_weighted_coefficient_sum_bound v U H D hH hD hU
      (fun i => (hv v hm i).1) (coef v) (hc v hm))

#print axioms denominatorTuple_fibre_card_le
#print axioms denominatorTuple_grouped_sum_bound
#print axioms total_dyadic_diagonal_coefficient_sum_bound

end GreavesFinite
