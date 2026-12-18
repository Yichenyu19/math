import CP20.CodePrincipal

/-!
# Moving a simultaneous coefficient path to the partner centre
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {n m : ℕ} {r s : K} {a b : PowerSeries K} {A : K → ℕ → PowerSeries K}

omit [IsUltrametricDist K] in
theorem raw_recenter (r s p q : K) (j : ℕ) :
    rawLine r p q j = rawLine s (p+(s-r)*q) q j := by
  rw [rawLine,rawLine]
  split
  · ring
  rfl

theorem boxPath_partner (h : LocalTest A a m) (hr : ‖r‖ ≤ 1)
    (hn : 2 ≤ n) {x : K} (hx : ‖x‖ ≤ 1) (b : PowerSeries K) (s : K) (k : ℕ) (hk : k < m) :
    coefficientBox b s (boxPath (n:=n) h hr x) k =
      C (coeff 0 (A x k)+(s-r)*coeff 1 (A x k)) + C (coeff 1 (A x k))*X := by
  rw [coefficientBox,ite_eq_right hk.ne]
  split
  next hi =>
    exact raw_expand hn _ _ _ (fun j =>
      (boxPath_on h hr hx (⟨k,hi⟩,j)).trans (raw_recenter r s _ _ _))
  next hi => rw [h.gap x k (by omega) hk];simp

theorem boxPath_pair (h : LocalTest A a m) (hr : ‖r‖ ≤ 1)
    (hn : 2 ≤ n) {x : K} (hx : ‖x‖ ≤ 1) (b : PowerSeries K) (s : K) (k : ℕ) (hk : k < m) :
    let B := coefficientBox b s (boxPath (n:=n) h hr x)
    coeff 0 (B k) = coeff 0 (A x k)+(s-r)*coeff 1 (A x k) ∧
      coeff 1 (B k) = coeff 1 (A x k) := by
  intro B
  simp only [B,boxPath_partner h hr hn hx b s k hk,map_add,coeff_C,linear_coeff,
    ite_true,ite_eq_right (show 0 ≠ 1 by decide),ite_eq_right (show 1 ≠ 0 by decide),
    add_zero,zero_add,and_self]

theorem boxPath_head (h : LocalTest A a m) (hr : ‖r‖ ≤ 1) (hn : 2 ≤ n)
    {x : K} (hx : ‖x‖ ≤ 1) (j : ℕ) :
    headPoly (coefficientBox a r (boxPath (n:=n) h hr x)) j m = headPoly (A x) j m := by
  exact Finset.sum_congr rfl (fun k hk =>
    by rw [boxPath_realizes h hr hn hx k (Nat.le_of_lt_succ (mem_range.mp hk))])

end CP20.Tate
