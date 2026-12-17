import GreavesGuardMobius

open Finset
open scoped BigOperators
namespace GreavesGuard
noncomputable section
set_option maxHeartbeats 1000000

abbrev Routing := (d M : ℕ) → Fin M → ℕ × ℕ

structure Balanced (D : ℕ) (Y : ℝ) (N : ℕ) (g : Routing) : Prop where
  legal : ∀ d, 0 < d → d ≤ D → ∀ M i, Allowed Y d (g d M i)
  one : ∀ d, 0 < d → d ≤ D → ∀ M a : ℕ,
    ((Finset.univ : Finset (Fin M)).filter
      (fun i => (g d M i).1 = a ∨ (g d M i).2 = a)).card ≤ M/N+1
  two : ∀ d, 0 < d → d ≤ D → ∀ M a b : ℕ, a.Prime → b.Prime → a ≠ b →
    ((Finset.univ : Finset (Fin M)).filter
      (fun i => (g d M i).1*(g d M i).2 = a*b)).card ≤ M/N^2+1

def batch (g : Routing) (d : ℕ) (e : ℤ) (n : ℕ) : ℤ :=
  e.sign * ∑ i : Fin e.natAbs, move d (g d e.natAbs i) n

theorem allowed_size_bound {D d : ℕ} {Y : ℝ} {p : ℕ × ℕ}
    (hd : d ≤ D) (hp : Allowed Y d p) : d*(p.1*p.2) ≤ D*(⌈2*Y⌉₊)^2 := by
  rw [sq]
  have h₁ : p.1 ≤ ⌈2*Y⌉₊ := by
    exact_mod_cast hp.2.2.2.2.1.trans (Nat.le_ceil (2*Y))
  have h₂ : p.2 ≤ ⌈2*Y⌉₊ := by
    exact_mod_cast hp.2.2.2.2.2.2.1.trans (Nat.le_ceil (2*Y))
  exact Nat.mul_le_mul hd (Nat.mul_le_mul h₁ h₂)

theorem rowSum_batch {D N : ℕ} {Y : ℝ} {g : Routing} (hg : Balanced D Y N g)
    {K : ℕ} (hK : D*(⌈2*Y⌉₊)^2 ≤ K) {d : ℕ} (hd₀ : 0 < d) (hdD : d ≤ D)
    (m : ℕ) (e : ℤ) :
    rowSum K m (batch g d e) =
      e.sign * ∑ i : Fin e.natAbs,
        if m = d ∨ m = d*(g d e.natAbs i).1 ∨ m = d*(g d e.natAbs i).2 ∨
          m = d*((g d e.natAbs i).1*(g d e.natAbs i).2) then 1 else 0 := by
  unfold batch
  rw [rowSum_mul,rowSum_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact move_row_allowed K m d _ hd₀ (hg.legal d hd₀ hdD _ _)
    ((allowed_size_bound hdD (hg.legal d hd₀ hdD _ i)).trans hK)

theorem rowSum_batch_self {D N : ℕ} {Y : ℝ} {g : Routing} (hg : Balanced D Y N g)
    {K : ℕ} (hK : D*(⌈2*Y⌉₊)^2 ≤ K) {d : ℕ} (hd₀ : 0 < d) (hdD : d ≤ D) (e : ℤ) :
    rowSum K d (batch g d e) = e := by
  rw [rowSum_batch hg hK hd₀ hdD]
  simpa using Int.sign_mul_natAbs e

theorem rowSum_batch_lower {D N : ℕ} {Y : ℝ} {g : Routing} (hg : Balanced D Y N g)
    {K : ℕ} (hK : D*(⌈2*Y⌉₊)^2 ≤ K) {m d : ℕ} (hmd : m < d) (hdD : d ≤ D) (e : ℤ) :
    rowSum K m (batch g d e) = 0 := by
  have hd₀ : 0 < d := Nat.zero_lt_of_lt hmd
  rw [rowSum_batch hg hK hd₀ hdD]
  suffices ∀ (i : Fin e.natAbs), ¬ (m = d ∨ m = d*(g d e.natAbs i).1 ∨ m = d*(g d e.natAbs i).2 ∨
          m = d*((g d e.natAbs i).1*(g d e.natAbs i).2)) by simp [this]
  intro i
  have h := allowed_ok (hg.legal d hd₀ hdD _ i)
  have ha : d ≤ d*(g d e.natAbs i).1 := Nat.le_mul_of_pos_right d (by omega)
  have hb : d ≤ d*(g d e.natAbs i).2 := Nat.le_mul_of_pos_right d (by omega)
  have hab : d ≤ d*((g d e.natAbs i).1*(g d e.natAbs i).2) :=
    Nat.le_mul_of_pos_right _ h.2.2.1
  omega

def schedule (K : ℕ) (g : Routing) (target seed : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => seed
  | d+1 => fun n => schedule K g target seed d n +
      batch g (d+1) (target (d+1) - rowSum K (d+1) (schedule K g target seed d)) n

def residual (K : ℕ) (g : Routing) (target seed : ℕ → ℤ) (d : ℕ) : ℤ :=
  target d - rowSum K d (schedule K g target seed (d-1))

theorem schedule_succ (K : ℕ) (g : Routing) (target seed : ℕ → ℤ) (d n : ℕ) :
    schedule K g target seed (d+1) n = schedule K g target seed d n +
      batch g (d+1) (residual K g target seed (d+1)) n := by
  simp [schedule,residual]

theorem schedule_as_sum (K : ℕ) (g : Routing) (target seed : ℕ → ℤ) (d n : ℕ) :
    schedule K g target seed d n = seed n +
      ∑ i ∈ Finset.range d, batch g (i+1) (residual K g target seed (i+1)) n := by
  induction d with
  | zero => simp [schedule]
  | succ d ih =>
    rw [schedule_succ,ih,Finset.sum_range_succ,add_assoc]

theorem schedule_correct {D N : ℕ} {Y : ℝ} {g : Routing} (hg : Balanced D Y N g)
    {K : ℕ} (hK : D*(⌈2*Y⌉₊)^2 ≤ K) (target seed : ℕ → ℤ)
    {j : ℕ} (hj : j ≤ D) {m : ℕ} (hm : 0 < m) (hmj : m ≤ j) :
    rowSum K m (schedule K g target seed j) = target m := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hfun : schedule K g target seed (j+1) = fun n =>
      schedule K g target seed j n + batch g (j+1) (residual K g target seed (j+1)) n :=
      funext fun n => schedule_succ K g target seed j n
    rw [hfun,rowSum_add]
    by_cases hEq : m = j+1
    · subst m
      rw [rowSum_batch_self hg hK (by omega) hj,residual]
      simp
    · rw [rowSum_batch_lower hg hK (by omega : m < j+1) hj,add_zero]
      exact ih (by omega) (by omega)

theorem rowSum_schedule_as_sum (K : ℕ) (g : Routing) (target seed : ℕ → ℤ) (d j : ℕ) :
    rowSum K d (schedule K g target seed j) = rowSum K d seed +
      ∑ i ∈ Finset.range j, rowSum K d (batch g (i+1) (residual K g target seed (i+1))) := by
  rw [show schedule K g target seed j = fun n => seed n +
      ∑ i ∈ Finset.range j, batch g (i+1) (residual K g target seed (i+1)) n from
    funext (schedule_as_sum K g target seed j),rowSum_add,rowSum_sum]

theorem residual_one_zero (K : ℕ) (g : Routing) (target seed : ℕ → ℤ)
    (h : rowSum K 1 seed = target 1) : residual K g target seed 1 = 0 := by
  simp [residual,schedule,h]

theorem schedule_unused_unchanged (K : ℕ) (g : Routing) (target seed : ℕ → ℤ)
    (d n : ℕ) (h : ∀ j, 0 < j → j ≤ d → ∀ i : Fin (residual K g target seed j).natAbs,
      ¬ ∃ l ∈ j.divisors, n = l * ((g j _ i).1*(g j _ i).2)) :
    schedule K g target seed d n = seed n := by
  rw [schedule_as_sum]
  suffices ∀ j ∈ Finset.range d, batch g (j+1) (residual K g target seed (j+1)) n = 0 by
    rw [Finset.sum_eq_zero this,add_zero]
  intro j hj
  unfold batch
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  exact move_zero_of_no_rep _ _ _ (h _ (by omega) (by have := Finset.mem_range.mp hj; omega) i)

#print axioms rowSum_batch
#print axioms schedule_correct
#print axioms rowSum_schedule_as_sum
#print axioms residual_one_zero
#print axioms schedule_unused_unchanged
end
end GreavesGuard
