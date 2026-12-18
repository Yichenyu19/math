import CP20.DiscContinuity

/-!
# Section 7: a dominant odd coefficient obstructs Artin–Schreier splitting

This is the actual restricted-series obstruction, not merely the
corresponding residue-field polynomial test. No normalization of
the maximal coefficient or chosen residue map is needed.
-/
noncomputable section
open Filter Topology IsUltrametricDist
namespace CP20.Wild
variable {K : Type} [NormedField K] {f a : ℕ → K} {n : ℕ}

def doubled (f : ℕ → K) (j : ℕ) := if 2 ∣ j then (f (j/2))^2 else 0
def artin (f : ℕ → K) (j : ℕ) := f j + doubled f j

structure OddTop (a : ℕ → K) (n : ℕ) : Prop where
  odd : ¬2 ∣ n
  large : 1 ≤ ‖a n‖
  higher : ∀ j, n < j → ‖a j‖ < ‖a n‖

theorem artin_even (f : ℕ → K) (j : ℕ) : artin f (2*j) = f (2*j) + (f j)^2 := by
  rw [artin,doubled,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by decide)]

theorem artin_odd (f : ℕ → K) (hn : ¬2 ∣ n) : artin f n = f n := by
  rw [artin,doubled,ite_eq_right hn,add_zero]

variable [IsUltrametricDist K]

theorem odd_iteration (h : OddTop (artin f) n) (k : ℕ) :
    ‖artin f n‖ ≤ ‖f (2^k*n)‖ := by
  induction k with
  | zero => rw [pow_zero,one_mul,artin_odd f h.odd]
  | succ k ih =>
    have hp : n < 2*(2^k*n) := by
      have : n ≤ 2^k*n := Nat.le_mul_of_pos_left n (Nat.two_pow_pos _)
      have hn := h.odd
      omega
    have hx := h.higher _ hp
    rw [artin_even] at hx
    have h1 := h.large.trans ih
    have hs : ‖artin f n‖ ≤ ‖(f (2^k*n))^2‖ := by
      rw [norm_pow,sq]
      exact ih.trans (le_mul_of_one_le_right (norm_nonneg _) h1)
    rw [pow_succ',mul_assoc]
    by_contra! hh
    have hr := norm_add_le_max (f (2*(2^k*n)) + (f (2^k*n))^2) (-(f (2*(2^k*n))))
    rw [← sub_eq_add_neg,add_sub_cancel_left,norm_neg] at hr
    exact hs.not_gt (hr.trans_lt (max_lt hx hh))

theorem odd_obstruction (h : OddTop a n) (hf : Tendsto f atTop (𝓝 0)) : artin f ≠ a := by
  rintro rfl
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hf.norm.eventually_lt_const
    (by rw [norm_zero];exact (zero_lt_one : (0:ℝ) < 1)))
  have hn := h.odd
  have hb : N ≤ 2^N*n := Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ (by omega))
  exact (h.large.trans (odd_iteration h N)).not_gt (hN _ hb)

variable [CharP K 2] {x u : K}

omit [IsUltrametricDist K] in
theorem square_sum (h : HasSum (fun j => f j*x^j) u) :
    HasSum (fun j => doubled f j*x^j) (u^2) := by
  let even := fun j : ℕ => 2*j
  have hi : Function.Injective even := fun i j h' => by unfold even at h';omega
  have hz (j : ℕ) (hj : j ∉ Set.range even) : doubled f j*x^j = 0 := by
    have hn : ¬2 ∣ j := fun h' => hj (by obtain ⟨k,rfl⟩ := h';exact ⟨k,rfl⟩)
    rw [doubled,ite_eq_right hn,zero_mul]
  have hd := h.map (frobenius K 2) (show Continuous (fun z : K => z^2) from
    continuous_id.pow 2)
  apply (Function.Injective.hasSum_iff hi hz).mp
  convert hd using 1
  funext j
  simp only [Function.comp_apply,even,doubled,dvd_mul_right,ite_true,Nat.mul_div_cancel_left _
    (by decide : 0 < 2),frobenius_def,mul_pow]
  rw [mul_comm 2 j,pow_mul]
  rfl

omit [IsUltrametricDist K] in
theorem artin_sum (h : HasSum (fun j => f j*x^j) u) :
    HasSum (fun j => artin f j*x^j) (u^2+u) := by
  rw [add_comm]
  simpa only [artin,add_mul] using h.add (square_sum h)

end CP20.Wild
