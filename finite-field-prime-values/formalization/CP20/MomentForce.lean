import CP20.SecantSeries

/-!
# The trace moments are divisible in norm by the linear coefficient

The coefficient of largest norm gives a diagonal term. The high
tail is a strict contraction. This works uniformly as c tends to zero
and never divides by the separation of a pair of close roots.
-/
noncomputable section
open scoped Classical
open Finset IsUltrametricDist
namespace CP20.Disc
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem norm_hasSum {f : ℕ → K} {x : K} (h : HasSum f x) {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ k, ‖f k‖ ≤ b) : ‖x‖ ≤ b := by
  rw [← h.tsum_eq]
  exact norm_tsum_le_of_forall_le_of_nonneg hb hf

theorem norm_hasSum_off {f : ℕ → K} {x : K} (h : HasSum f x)
    {b : ℝ} (hb : 0 ≤ b) (d : ℕ) (hf : ∀ k, k ≠ d → ‖f k‖ ≤ b) :
    ‖x - f d‖ ≤ b := by
  apply norm_hasSum (h.sub (hasSum_ite_eq d (f d))) hb
  intro k
  by_cases he : k = d
  · simpa [he] using hb
  simpa [he] using hf k he

variable {S : Finset K} {a : ℕ → K} {c : K} {d : ℕ} {η : ℝ}

omit [IsUltrametricDist K] in
theorem convolution_low (h : RootsData S a c d η) {k : ℕ} (hk : k < d) (u : ℕ) :
    convolution S u k = 0 := by
  have hc := h.card
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_range] at hj
  rw [divided_low (by omega : j < S.card),ite_eq_right (by omega),mul_zero]

omit [IsUltrametricDist K] in
theorem convolution_mid (h : RootsData S a c d η) (u : ℕ) :
    convolution S u d = moment S u := by
  have hc := h.card
  have hd := h.degree
  unfold convolution
  rw [Finset.sum_eq_single_of_mem (4*d-1) (Finset.mem_range.mpr (by omega))]
  · rw [divided_low (by omega : 4*d-1 < S.card),ite_eq_left (by omega),
      Nat.sub_self,Nat.add_zero,mul_one]
  intro j hj hj'
  rw [Finset.mem_range] at hj
  rw [divided_low (by omega : j < S.card),ite_eq_right (by omega),mul_zero]

variable [CharP K 2]

theorem moment_force (h : RootsData S a c d η) {M : ℝ}
    (hm : ∀ j, ‖moment S j‖ ≤ M) (u : ℕ) :
    ‖c * divided S u - a d * moment S u‖ ≤ η * M := by
  have h0 := (norm_nonneg _).trans (hm 0)
  rw [← convolution_mid h]
  apply norm_hasSum_off (moment_sum h u) (mul_nonneg h.nonneg h0) d
  intro k hk
  rcases lt_or_gt_of_ne hk with hlt|hgt
  · rw [convolution_low h hlt,mul_zero,norm_zero]
    exact mul_nonneg h.nonneg h0
  rw [norm_mul]
  refine mul_le_mul (h.tail k hgt) ?_ (norm_nonneg _) h.nonneg
  apply norm_sum_le_of_forall_le_of_nonneg h0
  intro j _
  rw [norm_mul]
  exact (mul_le_mul (hm _) (divided_norm h.bounded _) (norm_nonneg _) h0).trans_eq (mul_one _)

theorem moment_iterate (h : RootsData S a c d η) (r u : ℕ) :
    ‖moment S u‖ ≤ max ‖c‖ (η^r) := by
  induction r generalizing u with
  | zero =>
    rw [pow_zero]
    exact (moment_norm h.bounded _).trans (le_max_right _ _)
  | succ r ih =>
    have hu := moment_force h ih u
    have hd : ‖c * divided S u‖ ≤ ‖c‖ := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_left (divided_norm h.bounded _) (norm_nonneg _)).trans_eq (mul_one _)
    have hm : ‖a d * moment S u‖ ≤ max ‖c‖ (η^(r+1)) := by
      have he := norm_add_le_max (a d*moment S u - c*divided S u) (c*divided S u)
      rw [sub_add_cancel,norm_sub_rev] at he
      refine he.trans (max_le (hu.trans ?_) (hd.trans (le_max_left _ _)))
      rw [mul_max_of_nonneg _ _ h.nonneg,pow_succ']
      exact max_le_max (by simpa using mul_le_mul_of_nonneg_right h.small.le (norm_nonneg c)) le_rfl
    rwa [norm_mul,h.unit,one_mul] at hm

theorem moment_bound (h : RootsData S a c d η) (u : ℕ) : ‖moment S u‖ ≤ ‖c‖ := by
  obtain ⟨r,hr⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr h.nonzero) h.small
  simpa only [max_eq_left hr.le] using moment_iterate h r u

theorem moment_small (h : RootsData S a c d η) {u : ℕ} (hu : u < 4*d-1) :
    ‖moment S u‖ ≤ η * ‖c‖ := by
  have hc := h.card
  have he := moment_force h (moment_bound h) u
  rwa [divided_low (by omega : u < S.card),ite_eq_right (by omega),mul_zero,
    zero_sub,norm_neg,norm_mul,h.unit,one_mul] at he

end CP20.Disc
