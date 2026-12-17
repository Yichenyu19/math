import GreavesR03Interface
import GreavesData
import Mathlib.NumberTheory.Chebyshev

/-!
# Completing the statement interface after finite assembly

The repeated-prime-power cap and all-moduli discrepancy imply the weighted
prime-square tail by a finite dyadic decomposition. The last theorem turns
assembled data into all the conclusions of R37. Its construction input is
not proved in this file.
-/

open Filter
open scoped BigOperators Nat.Prime

namespace GreavesBridge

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

private theorem multiple_square_bound (A : Finset ℕ) {X : ℕ} {C : ℝ} {p : ℕ}
    (hC : 0 ≤ C) (hp : p.Prime) (hdis : UniformDiscrepancy C (X : ℝ) A)
    (hpow : ∀ a ∈ A, ∀ q j : ℕ, q.Prime → 2 ≤ j → q^j ∣ a → q^j ≤ X) :
    (multiples A (p^2) : ℝ) ≤ (C+1) * (X : ℝ) / (p : ℝ)^2 := by
  have hp2 : 0 < p^2 := pow_pos hp.pos _
  by_cases h : p^2 ≤ X
  · have hraw := (abs_le.mp (hdis (p^2) hp2)).2
    rw [Nat.cast_pow] at hraw
    have hz : 1 ≤ (X : ℝ) / (p : ℝ)^2 := by
      apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hp.pos : (0 : ℝ) < (p : ℝ)) 2)).mpr
      rw [one_mul]
      exact_mod_cast h
    rw [mul_div_assoc]
    nlinarith only [hraw, mul_nonneg hC (sub_nonneg.mpr hz)]
  · have hz : multiples A (p^2) = 0 := by
      unfold multiples
      rw [Finset.card_eq_zero]
      refine Finset.eq_empty_iff_forall_notMem.mpr (fun a ha => ?_)
      obtain ⟨ha', hd⟩ := Finset.mem_filter.mp ha
      exact h (hpow a ha' p 2 hp le_rfl hd)
    rw [hz, Nat.cast_zero]
    positivity

/-- Uniform all-moduli discrepancy and the power cap suffice for the R37
weighted tail, for every real w ≥ 2. -/
theorem weighted_square_tail (A : Finset ℕ) {X : ℕ} {C w : ℝ}
    (hC : 0 ≤ C) (hw : 2 ≤ w) (hdis : UniformDiscrepancy C (X : ℝ) A)
    (hpow : ∀ a ∈ A, ∀ p j : ℕ, p.Prime → 2 ≤ j → p^j ∣ a → p^j ≤ X) :
    ∑ p ∈ (Finset.range (X + 1)).filter
        (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ)),
      Real.log (p : ℝ) * (multiples A (p^2) : ℝ) ≤
        (4 * Real.log 4 * (C+1)) * (X : ℝ) / w := by
  let s := (Finset.range (X + 1)).filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ))
  have hp (p : ℕ) (hs : p ∈ s) : p.Prime := (Finset.mem_filter.mp hs).2.1
  have hlow (p : ℕ) (hs : p ∈ s) : w ≤ (p : ℝ) := (Finset.mem_filter.mp hs).2.2
  have hw0 : 0 < w := (by norm_num : (0:ℝ) < 2).trans_le hw
  have htail := prime_log_sq_tail s hw0 hp hlow
  change ∑ p ∈ s, Real.log (p : ℝ) * (multiples A (p^2) : ℝ) ≤ _
  let B : ℝ := (C+1) * (X : ℝ)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  calc
    _ ≤ ∑ p ∈ s, B * (Real.log (p : ℝ) / (p : ℝ)^2) := by
      apply Finset.sum_le_sum
      intro p hps
      rw [← mul_div_assoc, mul_comm B, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (multiple_square_bound A hC (hp p hps) hdis hpow)
        (Real.log_natCast_nonneg _)
    _ = B * ∑ p ∈ s, Real.log (p : ℝ) / (p : ℝ)^2 := (Finset.mul_sum ..).symm
    _ ≤ B * ((4 * Real.log 4) / w) := mul_le_mul_of_nonneg_left htail hB
    _ = _ := by unfold B; rw [← mul_div_assoc]; ring

/-- The exact remaining construction obligation at the interface to the
analytic and finite assembly. This proposition is not an imported axiom. -/
def R37FiniteClaim : Prop :=
  ∃ δ κ K₁ : ℝ, ∃ R₀ H C : ℕ, 0 < δ ∧ 0 < κ ∧ 0 ≤ K₁ ∧
    ∀ R : ℕ, R₀ ≤ R → ∀ᶠ X : ℕ in atTop, ∃ ys : List ℕ, ∃ Y N : ℕ,
      Y ≤ X^H ∧ (N : ℝ) ≤ K₁ * (X : ℝ)^(1 - 5 * κ) ∧
      GreavesFinite.FiniteR37Data ys Y X (Nat.floor ((X : ℝ)^(1 - κ)))
        (Nat.floor ((X : ℝ)^((R : ℝ) - δ))) R C N

/-- Fully verifies the interface from the quantified R37 construction data
to the paper's stated conclusion; no tail or short-count asymptotic is
assumed as an extra input. -/
theorem R37FiniteClaim.main (h : R37FiniteClaim) : R37MainClaim := by
  obtain ⟨δ, κ, K₁, R₀, H, C, hδ, hκ, hK₁, hrows⟩ := h
  refine ⟨δ, κ, (C : ℝ), K₁, 4 * Real.log 4 * ((C : ℝ)+1), R₀, H,
    hδ, hκ, Nat.cast_nonneg _, hK₁, by positivity, fun R hR => ?_⟩
  filter_upwards [hrows R hR, eventually_gt_atTop (0 : ℕ)] with X hX hXpos
  obtain ⟨ys, Y, N, hY, hN, hFin⟩ := hX
  obtain ⟨e, hshort, ms, hms, hmscard, hmsmem⟩ := hFin.short
  let T := Nat.floor ((X : ℝ)^(1-κ))
  let L : ℝ := (X : ℝ)^((R : ℝ) - δ)
  obtain ⟨A, hcard, hdis, ha, hs, hsparse⟩ :=
    R03_list_data_as_finset ys ms Y X T (Nat.floor L) R C N e hFin.nodup hFin.card
      hFin.rows hFin.discrepancy_all hshort hms hmscard hmsmem
  have hP : ∀ a ∈ A, ∀ p j : ℕ, p.Prime → 2 ≤ j → p^j ∣ a → p^j ≤ X :=
    fun a ha' => (ha a ha').2.2.2.2
  refine ⟨A, hcard, hdis, ?_, ?_, hP, fun w hw => weighted_square_tail A (Nat.cast_nonneg _) hw hdis hP⟩
  · intro a ha'
    obtain ⟨hpos, hlow, hhigh, hω, _⟩ := ha a ha'
    have hL : 0 ≤ L := Real.rpow_nonneg (Nat.cast_nonneg _) _
    obtain ⟨h₁, h₂⟩ := (floor_half_interval_iff hL).mp ⟨hlow, hhigh⟩
    exact ⟨hpos, h₁, h₂, hω⟩
  · refine ⟨Y, e, hY, ?_, sparse_from_repair_label_bound hXpos hN hsparse, ?_⟩
    · intro d hd hdX
      exact ⟨(hs d hd hdX).1, (hs d hd hdX).2.2⟩
    · intro d hd hdX ht
      exact (hs d hd hdX).2.1 (Nat.le_floor ht)

theorem not_zeroDefect_of_R37FiniteClaim (h : R37FiniteClaim) : ¬ ZeroDefect :=
  not_zeroDefect_of_R37MainClaim h.main

#print axioms prime_log_sq_tail
#print axioms weighted_square_tail
#print axioms R37FiniteClaim.main
#print axioms not_zeroDefect_of_R37FiniteClaim

end GreavesBridge


#print axioms GreavesBridge.prime_log_sq_block
#print axioms GreavesBridge.prime_log_sq_tail_aux
#print axioms GreavesBridge.multiple_square_bound
