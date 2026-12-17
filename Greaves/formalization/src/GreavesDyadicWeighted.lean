import GreavesDyadicTwoOrder

namespace GreavesFinite

open Finset
open scoped BigOperators

private theorem dyadicBudget_mul_le (u e : ℕ) :
    (dyadicBudget u e : ℝ) * (e : ℝ) ≤ (e : ℝ) + 4 * (u : ℝ) := by
  have h : dyadicBudget u e * e ≤ e + 4 * u := by
    unfold dyadicBudget
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm e]
    exact Nat.add_le_add_right (Nat.div_mul_le_self ..) _
  exact_mod_cast h

private theorem direction_budget_times_lcm {n : ℕ} (C Q : ℕ) (U e : Fin n → ℕ)
    (hCount : C ≤ ∏ i : Fin n, dyadicBudget (U i) (e i)) (hProd : (∏ i : Fin n, e i) = Q) :
    (C : ℝ) * (Q : ℝ) ≤ ∏ i : Fin n, ((e i : ℝ) + 4 * (U i : ℝ)) := by
  have hC : (C : ℝ) ≤ ∏ i : Fin n, (dyadicBudget (U i) (e i) : ℝ) := by exact_mod_cast hCount
  have hQ : (Q : ℝ) = ∏ i : Fin n, (e i : ℝ) := by exact_mod_cast hProd.symm
  calc
    _ ≤ (∏ i : Fin n, (dyadicBudget (U i) (e i) : ℝ)) * (Q : ℝ) :=
      mul_le_mul_of_nonneg_right hC (by positivity)
    _ = ∏ i : Fin n, ((dyadicBudget (U i) (e i) : ℝ) * (e i : ℝ)) := by
      rw [hQ, Finset.prod_mul_distrib]
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => dyadicBudget_mul_le ..)

private theorem sqrt_finset_prod {s : Finset τ} (f : τ → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.sqrt_mul (hf a (Finset.mem_insert_self ..)), ih hs]

/-- The normalized absolute-size bound for Fourier coefficients. -/
noncomputable def dyadicFourierMajorant (H : ℝ) (v U : ℕ) : ℝ :=
  min H ((v : ℝ) / U) / v

/-- Weighted diagonal estimate for fixed denominators and fixed dyadic
    numerator bands. The actual finite diagonal, forward and backward
    products, and Fourier cutoff shape all enter the bound. -/
theorem dyadic_weighted_count_bound {n : ℕ} (v U : Fin n → ℕ) (H : ℝ) (hH : 0 ≤ H)
    (hU : ∀ i, 0 < U i) (hUV : ∀ i, U i ≤ v i) :
    ((dyadicDiagonal v U).card : ℝ) * (↑((Finset.univ : Finset (Fin n)).lcm v : ℕ) : ℝ) *
      (∏ i : Fin n, dyadicFourierMajorant H (v i) (U i)) ≤
      (8 * Real.sqrt H)^n := by
  classical
  by_cases hDiag : (dyadicDiagonal v U).Nonempty
  · let Q := (Finset.univ : Finset (Fin n)).lcm v
    let C := (dyadicDiagonal v U).card
    let E (i : Fin n) := earlierGrowth v i.val
    let F (i : Fin n) := laterGrowth v i.val
    let A (i : Fin n) : ℝ := (E i : ℝ) + 4 * (U i : ℝ)
    let B (i : Fin n) : ℝ := (F i : ℝ) + 4 * (U i : ℝ)
    let W (i : Fin n) : ℝ := dyadicFourierMajorant H (v i) (U i)
    have hv : ∀ i, 0 < v i := fun i => (hU i).trans_le (hUV i)
    have hA0 : ∀ i, 0 ≤ A i := fun i => by dsimp [A]; positivity
    have hB0 : ∀ i, 0 ≤ B i := fun i => by dsimp [B]; positivity
    have hW0 : ∀ i, 0 ≤ W i := by
      intro i
      dsimp [W, dyadicFourierMajorant]
      exact div_nonneg (le_min hH (by positivity)) (by positivity)
    have hForward : (C : ℝ) * (Q : ℝ) ≤ ∏ i : Fin n, B i :=
      direction_budget_times_lcm C Q U F (dyadicDiagonal_card_forward_fin v U hv)
        (laterGrowth_prod_eq_total_lcm v)
    have hBackward : (C : ℝ) * (Q : ℝ) ≤ ∏ i : Fin n, A i :=
      direction_budget_times_lcm C Q U E (dyadicDiagonal_card_backward_fin v U hv)
        (earlierGrowth_prod_eq_total_lcm v)
    have hBoth : (C : ℝ) * (Q : ℝ) ≤ ∏ i : Fin n, Real.sqrt (A i * B i) := by
      have hnon : 0 ≤ (C : ℝ) * (Q : ℝ) := by positivity
      have hh := mul_le_mul hBackward hForward hnon (hnon.trans hBackward)
      rw [← Finset.prod_mul_distrib] at hh
      have hroot := Real.sqrt_le_sqrt hh
      rw [← pow_two, Real.sqrt_sq hnon,
        sqrt_finset_prod _ (fun i _ => mul_nonneg (hA0 i) (hB0 i))] at hroot
      exact hroot
    have hLocal : ∀ i, Real.sqrt (A i * B i) * W i ≤ 8 * Real.sqrt H := by
      intro i
      have hE : (1 : ℝ) ≤ E i := by exact_mod_cast Nat.succ_le_of_lt (earlierGrowth_pos v hv i.val)
      have hF : (1 : ℝ) ≤ F i := by exact_mod_cast Nat.succ_le_of_lt (laterGrowth_pos v hv i.val)
      have hu : (1 : ℝ) ≤ U i := by exact_mod_cast Nat.succ_le_of_lt (hU i)
      have hu' : (0 : ℝ) < U i := by exact_mod_cast hU i
      have hv' : (0 : ℝ) < v i := by exact_mod_cast hv i
      have huv : (U i : ℝ) ≤ v i := by exact_mod_cast hUV i
      have hDiv : E i * F i ∣ v i := actual_diagonal_growth_pair_dvd v U hv hDiag i
      have hD' : (E i : ℝ) * (F i : ℝ) ≤ (v i : ℝ) := by exact_mod_cast Nat.le_of_dvd (hv i) hDiv
      have hGeo := two_order_local_sqrt_bound (e := (E i : ℝ)) (f := (F i : ℝ))
        (u := 4 * (U i : ℝ)) (V := 4 * (v i : ℝ))
        hE hF (by linarith) (by linarith) (by linarith)
      have hrw : Real.sqrt ((4 * (v i : ℝ)) * (4 * (U i : ℝ))) =
          4 * Real.sqrt ((v i : ℝ) * (U i : ℝ)) := by
        rw [show (4 * (v i : ℝ)) * (4 * (U i : ℝ)) =
          16 * ((v i : ℝ) * (U i : ℝ)) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16)]
        have h16 : Real.sqrt 16 = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h16]
      rw [hrw] at hGeo
      have hBal : Real.sqrt ((v i : ℝ) * (U i : ℝ)) * W i ≤ Real.sqrt H := by
        simpa [W, dyadicFourierMajorant, mul_div_assoc] using
          two_order_geometric_balance hv' hu' hH
      exact (mul_le_mul_of_nonneg_right hGeo (hW0 i)).trans (by linarith)
    change (C : ℝ) * (Q : ℝ) * (∏ i : Fin n, W i) ≤ _
    calc
      _ ≤ (∏ i : Fin n, Real.sqrt (A i * B i)) * (∏ i : Fin n, W i) :=
        mul_le_mul_of_nonneg_right hBoth (Finset.prod_nonneg (fun i _ => hW0 i))
      _ = ∏ i : Fin n, (Real.sqrt (A i * B i) * W i) := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ _i : Fin n, 8 * Real.sqrt H := by
        exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) (hW0 i)) (fun i _ => hLocal i)
      _ = _ := by simp
  · have he := Finset.not_nonempty_iff_eq_empty.mp hDiag
    simp only [he, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity

/-- The same fixed-block estimate with varying Fourier coefficients
    controlled individually by a common multiple of the majorant. -/
theorem dyadic_weighted_coefficient_sum_bound {n : ℕ} (v U : Fin n → ℕ) (H D : ℝ)
    (hH : 0 ≤ H) (hD : 0 ≤ D) (hU : ∀ i, 0 < U i) (hUV : ∀ i, U i ≤ v i)
    (coef : Fin n → ℤ → ℝ)
    (hc : ∀ a ∈ dyadicDiagonal v U, ∀ i, |coef i (a i)| ≤ D * dyadicFourierMajorant H (v i) (U i)) :
    (↑((Finset.univ : Finset (Fin n)).lcm v : ℕ) : ℝ) *
      (∑ a ∈ dyadicDiagonal v U, ∏ i : Fin n, |coef i (a i)|) ≤
      (D * (8 * Real.sqrt H))^n := by
  let Q : ℝ := (↑((Finset.univ : Finset (Fin n)).lcm v : ℕ) : ℝ)
  let W (i : Fin n) := dyadicFourierMajorant H (v i) (U i)
  let C : ℝ := (dyadicDiagonal v U).card
  have hBound : ∀ a ∈ dyadicDiagonal v U,
      (∏ i : Fin n, |coef i (a i)|) ≤ D^n * ∏ i : Fin n, W i := by
    intro a ha
    calc
      _ ≤ ∏ i : Fin n, D * W i :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hc a ha i)
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  have hSum : (∑ a ∈ dyadicDiagonal v U, ∏ i : Fin n, |coef i (a i)|) ≤
      C * (D^n * ∏ i : Fin n, W i) :=
    (Finset.sum_le_sum hBound).trans_eq (by simp [C])
  have hcore := dyadic_weighted_count_bound v U H hH hU hUV
  change Q * _ ≤ _
  calc
    _ ≤ Q * (C * (D^n * ∏ i : Fin n, W i)) :=
      mul_le_mul_of_nonneg_left hSum (by dsimp [Q]; positivity)
    _ = D^n * (C * Q * ∏ i : Fin n, W i) := by ring
    _ ≤ D^n * (8 * Real.sqrt H)^n := mul_le_mul_of_nonneg_left hcore (pow_nonneg hD _)
    _ = _ := (mul_pow ..).symm

#print axioms dyadic_weighted_count_bound
#print axioms dyadic_weighted_coefficient_sum_bound

end GreavesFinite

#print axioms GreavesFinite.dyadicBudget_mul_le

#print axioms GreavesFinite.direction_budget_times_lcm

#print axioms GreavesFinite.sqrt_finset_prod
