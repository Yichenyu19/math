import CP20.PowerSums
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 6: divided power sums on a unit disc

The Lagrange functionals of monomials have norm ≤ 1 even for
arbitrarily close nodes. The recurrence used here divides by no
root separation after summing.
-/
noncomputable section
open scoped Classical
open Polynomial Finset IsUltrametricDist
namespace CP20.Disc
variable {K : Type} [Field K]

def moment (S : Finset K) (n : ℕ) := ∑ x ∈ S, x^n

def weight (S : Finset K) (x : K) := (∏ y ∈ S.erase x, (x-y))⁻¹

def divided (S : Finset K) (n : ℕ) := ∑ x ∈ S, x^n * weight S x

theorem divided_low {S : Finset K} {n : ℕ} (hn : n < S.card) :
    divided S n = if S.card-1 = n then 1 else 0 := by
  have hd : ((X : K[X])^n).degree < (S.card : WithBot ℕ) := by
    rw [degree_X_pow]
    exact Nat.cast_lt.mpr hn
  have h := Lagrange.coeff_eq_sum (s:=S) (v:=(id:K → K)) (Set.injOn_id _) hd
  simpa only [divided,weight,coeff_X_pow,eval_pow,eval_X,id_eq,div_eq_mul_inv] using h.symm

theorem weight_drop {S : Finset K} {a x : K} (ha : a ∈ S) (hx : x ∈ S.erase a) :
    (x-a)*weight S x = weight (S.erase a) x := by
  have he := (mem_erase.mp hx).1
  have hw := prod_erase_mul (S.erase x) (fun y => x-y) (mem_erase.mpr ⟨he.symm,ha⟩)
  rw [weight,weight,erase_right_comm,← hw,mul_inv_rev,← mul_assoc,
    mul_inv_cancel₀ (sub_ne_zero.mpr he),one_mul]

theorem divided_succ {S : Finset K} {a : K} (ha : a ∈ S) (n : ℕ) :
    divided S (n+1) = a * divided S n + divided (S.erase a) n := by
  apply sub_eq_iff_eq_add'.mp
  rw [divided,divided,divided,Finset.mul_sum,← Finset.sum_sub_distrib]
  rw [← sum_erase_add _ _ ha]
  simp only [pow_succ]
  rw [show a^n*a*weight S a - a*(a^n*weight S a) = 0 by ring,add_zero]
  refine Finset.sum_congr rfl ?_
  intro x hx
  rw [← weight_drop ha hx]
  ring

section Ultra
variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem divided_norm {S : Finset F} (hs : ∀ x ∈ S, ‖x‖ ≤ 1) (n : ℕ) :
    ‖divided S n‖ ≤ 1 := by
  induction n generalizing S with
  | zero =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h,divided]
    rw [divided_low (card_pos.mpr h)]
    split <;> simp
  | succ n ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h,divided]
    obtain ⟨a,ha⟩ := h
    rw [divided_succ ha]
    apply (norm_add_le_max _ _).trans
    refine max_le ?_ (ih (fun x hx => hs x (mem_erase.mp hx).2))
    rw [norm_mul]
    exact (mul_le_mul (hs _ ha) (ih hs) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem moment_norm {S : Finset F} (hs : ∀ x ∈ S, ‖x‖ ≤ 1) (n : ℕ) :
    ‖moment S n‖ ≤ 1 := by
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro i hi
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hs i hi)

end Ultra
end CP20.Disc
