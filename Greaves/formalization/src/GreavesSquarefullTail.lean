import GreavesPowerState
import GreavesDivisorSubpower
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Squarefree

open Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace GreavesPowerState

theorem h_ge_self (t : ℕ) (ht : t ≠ 0) : t ≤ h t :=
  Nat.le_of_dvd (h_pos ht) (dvd_mul_right _ _)

theorem squarefree_bound {t a b : ℕ} (ht : t ≠ 0) (he : a^2*b=t) (hs : Squarefree b) :
    (a*b)^2 ≤ h t := by
  have hd : b ∣ t := he ▸ dvd_mul_left _ _
  have hsub := Nat.primeFactors_mono hd ht
  have hrad : b ∣ ∏ p ∈ t.primeFactors, p := by
    simpa only [Nat.prod_primeFactors_of_squarefree hs] using
      (prod_dvd_prod_of_subset _ _ (fun i => i) hsub)
  apply Nat.le_of_dvd (h_pos ht)
  rw [show (a*b)^2=t*b by rw [← he]; ring]
  exact Nat.mul_dvd_mul_left _ hrad

private def powerKernel (i : ℕ × ℕ) : ℝ :=
  (i.1 : ℝ)^(-(5:ℝ)/4) * (i.2 : ℝ)^(-(5:ℝ)/4)

private lemma powerKernel_nonneg (i : ℕ × ℕ) : 0 ≤ powerKernel i :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma summable_powerKernel : Summable powerKernel := by
  have hf := (Real.summable_nat_rpow (p := -(5:ℝ)/4)).mpr (by norm_num)
  have hp : 0 ≤ fun n : ℕ => (n : ℝ)^(-(5:ℝ)/4) :=
    fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  exact hf.mul_of_nonneg hf hp hp

theorem squarefull_power_sum_uniform :
    ∃ K : ℝ, 0 < K ∧ ∀ S : Finset ℕ, (∀ t ∈ S, t ≠ 0) →
      (∑ t ∈ S, (h t : ℝ)^(-(5:ℝ)/8)) ≤ K := by
  classical
  choose a b he hs using (fun t : ℕ => exists_sq_mul_squarefree t)
  let f (t : ℕ) := (a t,b t)
  have hf : Function.Injective f := by
    intro t u ht
    have ha : a t = a u := congrArg Prod.fst ht
    have hb : b t = b u := congrArg Prod.snd ht
    exact (he t).symm.trans (by rw [ha,hb,he])
  refine ⟨(∑' i, powerKernel i)+1,add_pos_of_nonneg_of_pos
    (tsum_nonneg powerKernel_nonneg) zero_lt_one,?_⟩
  intro S hS
  have hsum := summable_powerKernel.sum_le_tsum (S.image f)
    (fun i _ => powerKernel_nonneg i)
  rw [Finset.sum_image hf.injOn] at hsum
  refine le_trans ?_ (hsum.trans (le_add_of_nonneg_right zero_le_one))
  apply Finset.sum_le_sum
  intro t ht
  have ha : a t*b t ≠ 0 := by
    intro hzero
    apply hS t ht
    rw [← he t, pow_two, mul_assoc,hzero,mul_zero]
  have hle : (((a t:ℝ)*(b t:ℝ))^2) ≤ (h t : ℝ) := by
    exact_mod_cast squarefree_bound (hS t ht) (he t) (hs t)
  have hpos : 0 < (a t:ℝ)*(b t:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
  refine (Real.rpow_le_rpow_of_nonpos (pow_pos hpos 2) hle (by norm_num : -(5:ℝ)/8 ≤ 0)).trans_eq ?_
  rw [← Real.rpow_natCast_mul hpos.le,show ((2:ℕ):ℝ)*(-(5:ℝ)/8) = -(5:ℝ)/4 by norm_num,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  rfl

/-- A coarse *unconditional* moment suffices. There is no conditioning
on h(u) dividing h(t), nor a uniform conditional Markov estimate. -/
theorem squarefull_divisor_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : ℕ), 1 ≤ D → ∀ (S : Finset ℕ) (w : ℕ → ℝ),
      (∀ t ∈ S, t ≠ 0) → (∀ t ∈ S, D^8 < h t) →
      (∀ t ∈ S, w t ≤ 1/(h t:ℝ)) →
      (∑ t ∈ S, (t.divisors.card:ℝ)*w t) ≤ C / (D:ℝ)^((8:ℝ)/3) := by
  obtain ⟨B,hB,hdiv⟩ := GreavesFinite.divisor_card_subpower (show (0:ℝ)<1/24 by norm_num)
  obtain ⟨K,hK,hpow⟩ := squarefull_power_sum_uniform
  refine ⟨B*K,mul_pos hB hK,?_⟩
  intro D hD S w hS hlarge hw
  have hD' : (0:ℝ) < D := by exact_mod_cast hD
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hD' _)).mpr
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hpow S hS) hB.le)
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  have hpos : 0 < (h t:ℝ) := by exact_mod_cast h_pos (hS t ht)
  have hupper : (t.divisors.card:ℝ) ≤ B * (h t:ℝ)^((1:ℝ)/24) :=
    (hdiv t (Nat.pos_of_ne_zero (hS t ht))).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h_ge_self t (hS t ht)) (by norm_num)) hB.le)
  have htail : (D:ℝ)^((8:ℝ)/3) ≤ (h t:ℝ)^((1:ℝ)/3) := by
    rw [show (8:ℝ)/3 = ((8:ℕ):ℝ)*((1:ℝ)/3) by norm_num,Real.rpow_natCast_mul hD'.le]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (hlarge t ht).le) (by norm_num)
  calc
    _ ≤ ((t.divisors.card:ℝ)*(1/(h t:ℝ))) * (D:ℝ)^((8:ℝ)/3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw t ht) (Nat.cast_nonneg _)) (by positivity)
    _ ≤ (B * (h t:ℝ)^((1:ℝ)/24) * (1/(h t:ℝ))) * (h t:ℝ)^((1:ℝ)/3) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hupper (by positivity)) htail (by positivity) (by positivity)
    _ = B * (h t : ℝ)^(-(5:ℝ)/8) := by
      rw [one_div (h t:ℝ),← Real.rpow_neg_one (h t:ℝ), mul_assoc B, ← Real.rpow_add hpos,
        mul_assoc,← Real.rpow_add hpos]
      congr 2
      norm_num

#print axioms h_ge_self
#print axioms squarefree_bound
#print axioms squarefull_power_sum_uniform
#print axioms squarefull_divisor_tail
end GreavesPowerState

#print axioms GreavesPowerState.powerKernel_nonneg

#print axioms GreavesPowerState.summable_powerKernel
