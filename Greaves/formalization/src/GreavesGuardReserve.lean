import GreavesGuardParents

open Finset
open scoped BigOperators
namespace GreavesGuard
noncomputable section
set_option maxHeartbeats 1200000

def GuardRepresentation (Y : ℝ) (D n : ℕ) : Prop :=
  ∃ l p, 0 < l ∧ l ≤ D ∧ Allowed Y l p ∧ n = l*(p.1*p.2)

theorem representation_positive {Y : ℝ} {D n : ℕ} (h : GuardRepresentation Y D n) :
    0 < n := by
  obtain ⟨l,p,hl,_,hp,rfl⟩ := h
  exact Nat.mul_pos hl (allowed_ok hp).2.2.1

theorem move_representation {Y : ℝ} {D d n : ℕ} {p : ℕ × ℕ} (hd : d ≤ D)
    (h : Allowed Y d p) (hm : move d p n ≠ 0) :
    ∃ l ∈ d.divisors, 0 < l ∧ l ≤ D ∧ Allowed Y l p ∧ n = l*(p.1*p.2) := by
  by_contra! hn
  apply hm (move_zero_of_no_rep _ _ _ ?_)
  rintro ⟨l,hl,he⟩
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  exact hn l hl (Nat.pos_of_mem_divisors hl) ((Nat.divisor_le hl).trans hd)
    ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈.of_dvd_left (Nat.mem_divisors.mp hl).1⟩ he

def affectedBy (Y : ℝ) (n d : ℕ) : Finset (ℕ × ℕ) :=
  (twoParents Y n).filter (fun p => n/(p.1*p.2) ∣ d)

def reserveBudget (Y : ℝ) (D : ℕ) (cap : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ twoParents Y n,
    ∑ i ∈ Finset.range D, if n/(p.1*p.2) ∣ i+1 then cap (i+1) else 0

theorem batch_abs_le_count {D N d n : ℕ} {Y : ℝ} {g : Routing} (hg : Balanced D Y N g)
    (hd : 0 < d) (hD : d ≤ D) (e : ℤ) : |(batch g d e n : ℝ)| ≤ (e.natAbs : ℝ) := by
  unfold batch
  simp only [Int.cast_mul,Int.cast_sum,abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) (abs_cast_int_sign_le_one e) |>.trans ?_
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _ : Fin e.natAbs, (1:ℝ) := Finset.sum_le_sum (fun i _ => by
      exact_mod_cast move_abs_le_one d n _ (allowed_ok (hg.legal d hd hD _ i)).2.2.1)
    _ = _ := by simp

theorem batch_abs_bound_reserve {D N d n : ℕ} {Y : ℝ} {g : Routing} (hg : Balanced D Y N g)
    (hd : 0 < d) (hD : d ≤ D) (e : ℤ) (cap : ℕ → ℝ) (he : (e.natAbs:ℝ) ≤ cap d) :
    |(batch g d e n : ℝ)| ≤ ∑ p ∈ twoParents Y n, if n/(p.1*p.2) ∣ d then cap d else 0 := by
  classical
  have hcap : 0 ≤ cap d := (by positivity : 0 ≤ (e.natAbs:ℝ)).trans he
  by_cases h : ∃ p ∈ twoParents Y n, n/(p.1*p.2) ∣ d
  · obtain ⟨p,hp,hpd⟩ := h
    have hb := (batch_abs_le_count hg hd hD e (n := n)).trans he
    have hf := Finset.single_le_sum (f := fun p : ℕ × ℕ => if n/(p.1*p.2) ∣ d then cap d else 0)
      (fun _ _ => by split <;> simp [hcap]) hp
    rw [if_pos hpd] at hf
    exact hb.trans hf
  · have hz : batch g d e n = 0 := by
      unfold batch
      rw [Finset.sum_eq_zero,mul_zero]
      intro i _
      by_contra hi
      let p := g d e.natAbs i
      obtain ⟨l,hl,hl₀,hlD,ha,hn⟩ := move_representation hD (hg.legal d hd hD _ i) hi
      rcases ha with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
      have hp : 0 < p.1*p.2 := Nat.mul_pos h₁.pos h₂.pos
      have hn₀ : 0 < n := hn ▸ Nat.mul_pos hl₀ hp
      have hnD : p.1*p.2 ∣ n := hn ▸ Nat.dvd_mul_left _ _
      have hPA : p.1 ∈ oneParents Y n :=
        mk_oneParents h₁ ((Nat.dvd_mul_right p.1 p.2).trans hnD) hn₀ h₄ h₅
      have hPB : p.2 ∈ oneParents Y n :=
        mk_oneParents h₂ ((Nat.dvd_mul_left p.2 p.1).trans hnD) hn₀ h₆ h₇
      apply h ⟨p,mk_twoParents hPA hPB h₃,?_⟩
      exact (show n/(p.1*p.2) = l by rw [hn,Nat.mul_div_cancel _ hp]) ▸ (Nat.mem_divisors.mp hl).1
    rw [hz,Int.cast_zero,abs_zero]
    apply Finset.sum_nonneg
    intro p hp
    split <;> simp [hcap]

theorem schedule_abs_shift_le_reserveBudget {D N K : ℕ} {Y : ℝ} {g : Routing}
    (hg : Balanced D Y N g) (target seed : ℕ → ℤ) (cap : ℕ → ℝ)
    (hcap : ∀ d, 0 < d → d ≤ D → ((residual K g target seed d).natAbs:ℝ) ≤ cap d)
    (n : ℕ) :
    |((schedule K g target seed D n - seed n : ℤ):ℝ)| ≤ reserveBudget Y D cap n := by
  rw [schedule_as_sum]
  simp only [add_sub_cancel_left,Int.cast_sum,reserveBudget]
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hiD : i+1 ≤ D := Finset.mem_range.mp hi
  exact batch_abs_bound_reserve hg (by omega) hiD _ _ (hcap (i+1) (by omega) hiD)

theorem schedule_untouched {D N K : ℕ} {Y : ℝ} {g : Routing} (hg : Balanced D Y N g)
    (target seed : ℕ → ℤ) {n : ℕ} (hn : ¬ GuardRepresentation Y D n) :
    schedule K g target seed D n = seed n := by
  apply schedule_unused_unchanged
  intro j hj hjD i
  rintro ⟨l,hl,he⟩
  have h := hg.legal j hj hjD _ i
  rcases h with ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩
  exact hn ⟨l,g j _ i,Nat.pos_of_mem_divisors hl,(Nat.divisor_le hl).trans hjD,
    ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈.of_dvd_left (Nat.mem_divisors.mp hl).1⟩,he⟩

theorem schedule_end_nonneg_and_supported {D N K : ℕ} {Y : ℝ} {g : Routing}
    (hg : Balanced D Y N g) (target seed : ℕ → ℤ) (cap : ℕ → ℝ)
    (hcap : ∀ d, 0 < d → d ≤ D → ((residual K g target seed d).natAbs:ℝ) ≤ cap d)
    (hn : ∀ n, 0 ≤ seed n)
    (hR : ∀ n, GuardRepresentation Y D n → reserveBudget Y D cap n ≤ (seed n : ℝ))
    (hRep : ∀ n, GuardRepresentation Y D n → seed n > 0) :
    (∀ n, 0 ≤ schedule K g target seed D n) ∧
      (∀ n, schedule K g target seed D n ≠ 0 → seed n ≠ 0) := by
  constructor
  · intro n
    by_cases h : GuardRepresentation Y D n
    · have hB := (schedule_abs_shift_le_reserveBudget hg target seed cap hcap n).trans (hR n h)
      have hh := (abs_le.mp hB).1
      push_cast at hh
      have hn' : 0 ≤ (schedule K g target seed D n : ℝ) := by linarith
      exact_mod_cast hn'
    · rw [schedule_untouched hg target seed h]
      exact hn n
  · intro n he
    by_cases h : GuardRepresentation Y D n
    · exact (hRep n h).ne'
    · rwa [schedule_untouched hg target seed h] at he

#print axioms move_representation
#print axioms batch_abs_le_count
#print axioms batch_abs_bound_reserve
#print axioms schedule_abs_shift_le_reserveBudget
#print axioms schedule_untouched
#print axioms schedule_end_nonneg_and_supported
end
end GreavesGuard
