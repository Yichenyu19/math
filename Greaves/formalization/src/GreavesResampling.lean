import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# One-bin reciprocal resampling (R37 law.tex)

All statements are finite and work for arbitrary nonnegative atom weights.
Mertens and the choice of bins are not prerequisites.
-/

open scoped BigOperators

namespace GreavesResampling

variable {P : Type*} [DecidableEq P]

/-- Elementary symmetric sum of order k on the bin S. -/
def elementary (w : P → ℝ) (S : Finset P) (k : ℕ) : ℝ :=
  ∑ T ∈ S.powersetCard k, ∏ p ∈ T, w p

/-- Unnormalized mass of k-element samples containing A. -/
noncomputable def hitMass (w : P → ℝ) (S A : Finset P) (k : ℕ) : ℝ :=
  ∑ T ∈ (S.powersetCard k).filter (A ⊆ ·), ∏ p ∈ T, w p

/-- Probability of containing A under one-bin product-weight resampling,
provided the normalizer is positive. -/
noncomputable def hitProbability (w : P → ℝ) (S A : Finset P) (k : ℕ) : ℝ :=
  hitMass w S A k / elementary w S k

/-- A prescribed set larger than the sample (or outside the bin) cannot
occur. -/
theorem hitMass_zero (w : P → ℝ) {S A : Finset P} {k : ℕ}
    (h : ¬ A ⊆ S ∨ k < A.card) : hitMass w S A k = 0 := by
  unfold hitMass
  have he : (S.powersetCard k).filter (A ⊆ ·) = ∅ := by
    refine Finset.eq_empty_iff_forall_notMem.mpr fun T ht => ?_
    obtain ⟨hT, ha⟩ := Finset.mem_filter.mp ht
    obtain ⟨hTS, hTk⟩ := Finset.mem_powersetCard.mp hT
    rcases h with h | h
    · exact h (ha.trans hTS)
    · exact (not_lt_of_ge ((Finset.card_le_card ha).trans_eq hTk)) h
  rw [he, Finset.sum_empty]

/-- Exact numerator, removing the conditioned-on elements from the bin.
There is no replacement and no permitted coincidence between A and T\A. -/
theorem hitMass_eq (w : P → ℝ) {S A : Finset P} {k : ℕ}
    (hAS : A ⊆ S) (hAk : A.card ≤ k) :
    hitMass w S A k = (∏ p ∈ A, w p) * elementary w (S \ A) (k - A.card) := by
  have hdis (T : Finset P) (ht : T ∈ (S \ A).powersetCard (k-A.card)) :
      Disjoint T A :=
    Finset.disjoint_of_subset_left (Finset.mem_powersetCard.mp ht).1 disjoint_sdiff_self_left
  have hinj : Set.InjOn (fun T : Finset P => T ∪ A)
      ↑((S \ A).powersetCard (k - A.card)) := by
    intro T hT U hU h
    change T ∈ (S \ A).powersetCard (k-A.card) at hT
    change U ∈ (S \ A).powersetCard (k-A.card) at hU
    exact (Finset.union_sdiff_cancel_right (hdis T hT)).symm.trans
      ((congrArg (fun V : Finset P => V \ A) h).trans (Finset.union_sdiff_cancel_right (hdis U hU)))
  rw [hitMass, Finset.filter_powersetCard_subset A S k hAS hAk, Finset.sum_image hinj,
    elementary, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.prod_union (hdis T hT), mul_comm]

theorem hitProbability_eq (w : P → ℝ) {S A : Finset P} {k : ℕ}
    (hAS : A ⊆ S) (hAk : A.card ≤ k) :
    hitProbability w S A k =
      (∏ p ∈ A, w p) * (elementary w (S \ A) (k-A.card) / elementary w S k) := by
  rw [hitProbability, hitMass_eq w hAS hAk, mul_div_assoc]

omit [DecidableEq P] in
/-- Positivity of the denominator when there are enough positive-weight
atoms, giving a genuine distribution rather than a totalized division. -/
theorem elementary_pos (w : P → ℝ) {S : Finset P} {k : ℕ}
    (hk : k ≤ S.card) (h : ∀ p ∈ S, 0 < w p) : 0 < elementary w S k := by
  unfold elementary
  have hn : (S.powersetCard k).Nonempty := Finset.powersetCard_nonempty.mpr hk
  exact Finset.sum_pos (fun T hT => Finset.prod_pos fun p hp => h p ((Finset.mem_powersetCard.mp hT).1 hp)) hn

/-- Double count inserting one element into a k-element set, equivalently
choosing a distinguished element of a (k+1)-element set. -/
theorem elementary_succ_weighted (w : P → ℝ) (S : Finset P) (k : ℕ) :
    ((k+1 : ℕ) : ℝ) * elementary w S (k+1) =
      ∑ T ∈ S.powersetCard k, (∏ p ∈ T, w p) * ∑ p ∈ S \ T, w p := by
  let l : Finset (Sigma (fun _ : Finset P => P)) := (S.powersetCard k).sigma (fun T => S \ T)
  let r : Finset (Sigma (fun _ : Finset P => P)) := (S.powersetCard (k+1)).sigma id
  let forward (a : Sigma (fun _ : Finset P => P)) : Sigma (fun _ : Finset P => P) :=
    ⟨insert a.2 a.1, a.2⟩
  let backward (a : Sigma (fun _ : Finset P => P)) : Sigma (fun _ : Finset P => P) :=
    ⟨a.1.erase a.2, a.2⟩
  have hmL (a : Sigma (fun _ : Finset P => P)) (ha : a ∈ l) :
      (a.1 ⊆ S ∧ a.1.card = k) ∧ (a.2 ∈ S ∧ a.2 ∉ a.1) := by
    simpa only [l, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] using ha
  have hmR (a : Sigma (fun _ : Finset P => P)) (ha : a ∈ r) :
      (a.1 ⊆ S ∧ a.1.card = k+1) ∧ a.2 ∈ a.1 := by
    simpa only [r, Finset.mem_sigma, Finset.mem_powersetCard, id_eq] using ha
  have hbij :
      (∑ a ∈ l, (∏ p ∈ a.1, w p) * w a.2) = ∑ a ∈ r, ∏ p ∈ a.1, w p := by
    refine Finset.sum_nbij' forward backward ?_ ?_ ?_ ?_ ?_
    · intro a ha
      obtain ⟨⟨hS,hk⟩,hp,hnp⟩ := hmL a ha
      simp only [r, forward, Finset.mem_sigma, Finset.mem_powersetCard, id_eq]
      exact ⟨⟨Finset.insert_subset_iff.mpr ⟨hp,hS⟩,
        (Finset.card_insert_of_notMem hnp).trans (by rw [hk])⟩, Finset.mem_insert_self _ _⟩
    · intro a ha
      obtain ⟨⟨hS,hk⟩,hp⟩ := hmR a ha
      simp only [l, backward, Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff]
      exact ⟨⟨Finset.erase_subset _ _ |>.trans hS,
          by rw [Finset.card_erase_of_mem hp,hk]; omega⟩,
        hS hp, Finset.notMem_erase _ _⟩
    · intro a ha
      cases a with
      | mk T p => simp [forward, backward, Finset.erase_insert (hmL ⟨T,p⟩ ha).2.2]
    · intro a ha
      cases a with
      | mk T p => simp [forward, backward, Finset.insert_erase (hmR ⟨T,p⟩ ha).2]
    · intro a ha
      rw [show (forward a).1 = insert a.2 a.1 by rfl, Finset.prod_insert (hmL a ha).2.2, mul_comm]
  symm
  calc
    _ = ∑ T ∈ S.powersetCard k, ∑ p ∈ S \ T, (∏ j ∈ T, w j) * w p := by
      simp only [Finset.mul_sum]
    _ = ∑ a ∈ l, (∏ p ∈ a.1, w p) * w a.2 := Finset.sum_sigma' _ _ _
    _ = ∑ a ∈ r, ∏ p ∈ a.1, w p := hbij
    _ = ∑ T ∈ S.powersetCard (k+1), ∑ _p ∈ T, ∏ p ∈ T, w p := Finset.sum_sigma _ _ _
    _ = _ := by
      unfold elementary
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      simp only [Finset.sum_const, nsmul_eq_mul, (Finset.mem_powersetCard.mp hT).2]

#print axioms hitMass_eq
#print axioms hitProbability_eq
#print axioms elementary_pos
#print axioms elementary_succ_weighted

/-- A general upper bound: distinct unordered choices cost no more than
all k ordered choices, with factorial normalization. -/
theorem elementary_factorial_upper (w : P → ℝ) (S : Finset P) (k : ℕ)
    (hw : ∀ p ∈ S, 0 ≤ w p) :
    (Nat.factorial k : ℝ) * elementary w S k ≤ (∑ p ∈ S, w p)^k := by
  let L : ℝ := ∑ p ∈ S, w p
  have hL : 0 ≤ L := Finset.sum_nonneg hw
  induction k with
  | zero => simp [elementary]
  | succ k ih =>
    have hstep : ((k+1 : ℕ) : ℝ) * elementary w S (k+1) ≤ elementary w S k * L := by
      rw [elementary_succ_weighted]
      unfold elementary
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro T hT
      have ht : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun p hp _ => hw p hp))
        (Finset.prod_nonneg fun p hp => hw p (ht hp))
    calc
      _ = (Nat.factorial k : ℝ) * (((k+1 : ℕ) : ℝ) * elementary w S (k+1)) := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_left_comm, mul_assoc]
      _ ≤ (Nat.factorial k : ℝ) * (elementary w S k * L) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = ((Nat.factorial k : ℝ) * elementary w S k) * L := by ring
      _ ≤ L^k * L := mul_le_mul_of_nonneg_right ih hL
      _ = _ := (pow_succ L k).symm

/-- If at every preceding draw a uniform mass b remains, b^k bounds the
factorial-normalized elementary symmetric sum below. -/
theorem elementary_factorial_lower (w : P → ℝ) (S : Finset P) (k : ℕ) {b : ℝ}
    (hw : ∀ p ∈ S, 0 ≤ w p) (hb : 0 ≤ b)
    (havail : ∀ T : Finset P, T ⊆ S → T.card < k → b ≤ ∑ p ∈ S \ T, w p) :
    b^k ≤ (Nat.factorial k : ℝ) * elementary w S k := by
  induction k with
  | zero => simp [elementary]
  | succ k ih =>
    have hstep : elementary w S k * b ≤ ((k+1 : ℕ) : ℝ) * elementary w S (k+1) := by
      rw [elementary_succ_weighted]
      unfold elementary
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro T hT
      obtain ⟨ht,hk⟩ := Finset.mem_powersetCard.mp hT
      exact mul_le_mul_of_nonneg_left
        (havail T ht (hk.symm ▸ Nat.lt_succ_self k))
        (Finset.prod_nonneg fun p hp => hw p (ht hp))
    calc
      _ = b^k * b := pow_succ b k
      _ ≤ ((Nat.factorial k : ℝ) * elementary w S k) * b :=
        mul_le_mul_of_nonneg_right (ih fun T ht hc => havail T ht (hc.trans (Nat.lt_succ_self k))) hb
      _ = (Nat.factorial k : ℝ) * (elementary w S k * b) := by ring
      _ ≤ (Nat.factorial k : ℝ) * (((k+1 : ℕ) : ℝ) * elementary w S (k+1)) :=
        mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = _ := by rw [Nat.factorial_succ, Nat.cast_mul, mul_left_comm, mul_assoc]

/-- Uniform as the deleted set varies: if at most a weights of size ε
are removed and at most k new positions filled, the factorial-normalized
denominator lies between (L−(a+k)ε)^k and L^k. -/
theorem elementary_uniform_after_deletion (w : P → ℝ) (S A : Finset P) (a k : ℕ)
    {ε : ℝ} (hAS : A ⊆ S) (hA : A.card ≤ a) (hε : 0 ≤ ε)
    (hw₀ : ∀ p ∈ S, 0 ≤ w p) (hw₁ : ∀ p ∈ S, w p ≤ ε)
    (hb : 0 ≤ (∑ p ∈ S, w p) - ((a+k : ℕ) : ℝ)*ε) :
    ((∑ p ∈ S, w p) - ((a+k : ℕ) : ℝ)*ε)^k ≤
      (Nat.factorial k : ℝ) * elementary w (S \ A) k ∧
      (Nat.factorial k : ℝ) * elementary w (S \ A) k ≤ (∑ p ∈ S, w p)^k := by
  let L : ℝ := ∑ p ∈ S, w p
  let b : ℝ := L - ((a+k : ℕ) : ℝ)*ε
  have hn (p : P) (hp : p ∈ S \ A) : 0 ≤ w p := hw₀ p ((Finset.mem_sdiff.mp hp).1)
  constructor
  · apply elementary_factorial_lower w (S \ A) k hn hb
    intro T ht hT
    have hu : A ∪ T ⊆ S := Finset.union_subset hAS (ht.trans Finset.sdiff_subset)
    have hc : (A ∪ T).card ≤ a+k :=
      (Finset.card_union_le A T).trans (Nat.add_le_add hA hT.le)
    have hsum : ∑ p ∈ A ∪ T, w p ≤ ((a+k : ℕ) : ℝ)*ε := calc
      _ ≤ ∑ _p ∈ A ∪ T, ε := Finset.sum_le_sum fun p hp => hw₁ p (hu hp)
      _ = ((A ∪ T).card : ℝ)*ε := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hε
    have hsum0 : (∑ p ∈ S \ (A ∪ T), w p) + ∑ p ∈ A ∪ T, w p = L :=
      Finset.sum_sdiff hu
    have heq : (S \ A) \ T = S \ (A ∪ T) := by
      ext p
      simp [and_assoc, not_or]
    rw [heq]
    change L - ((a+k : ℕ) : ℝ)*ε ≤ _
    linarith only [hsum, hsum0]
  · have hL : ∑ p ∈ S \ A, w p ≤ L :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p hp _ => hw₀ p hp
    exact (elementary_factorial_upper w (S \ A) k hn).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg hn) hL _)

#print axioms elementary_factorial_upper
#print axioms elementary_factorial_lower
#print axioms elementary_uniform_after_deletion

/-- The conditional hit probability is squeezed between explicit factorial
ratios, uniformly over all A with card at most a. These bounds tend to the
same quantity when the maximum individual weight tends to zero and L is
bounded away from zero, for fixed a and k. -/
theorem hitProbability_uniform_ratio (w : P → ℝ) (S A : Finset P) (a k : ℕ)
    {ε : ℝ} (hAS : A ⊆ S) (hA : A.card ≤ a) (hAk : A.card ≤ k)
    (hε : 0 ≤ ε) (hw₀ : ∀ p ∈ S, 0 ≤ w p) (hw₁ : ∀ p ∈ S, w p ≤ ε)
    (hb : 0 < (∑ p ∈ S, w p) - ((a+k : ℕ) : ℝ)*ε) :
    let L : ℝ := ∑ p ∈ S, w p
    let b : ℝ := L - ((a+k : ℕ) : ℝ)*ε
    let j : ℕ := k - A.card
    let W : ℝ := ∏ p ∈ A, w p
    W * ((b^j / (Nat.factorial j : ℝ)) / (L^k / (Nat.factorial k : ℝ))) ≤
      hitProbability w S A k ∧
    hitProbability w S A k ≤
      W * ((L^j / (Nat.factorial j : ℝ)) / (b^k / (Nat.factorial k : ℝ))) := by
  set L : ℝ := ∑ p ∈ S, w p
  set b : ℝ := L - ((a+k : ℕ) : ℝ)*ε
  set j : ℕ := k - A.card
  set W : ℝ := ∏ p ∈ A, w p
  have hb0 : 0 < b := hb
  have hW : 0 ≤ W := Finset.prod_nonneg fun p hp => hw₀ p (hAS hp)
  have hL : 0 < L := hb0.trans_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hε))
  have hfact (n : ℕ) : 0 < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcap : (↑(a+j : ℕ) : ℝ) ≤ (↑(a+k : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.add_le_add_left (Nat.sub_le _ _) _)
  have hb' : b ≤ L - ((a+j : ℕ) : ℝ)*ε :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hcap hε) _
  have hA0 := elementary_uniform_after_deletion w S A a j hAS hA hε hw₀ hw₁ (hb0.le.trans hb')
  have hElo : b^j / (Nat.factorial j : ℝ) ≤ elementary w (S \ A) j := by
    apply (div_le_iff₀ (hfact j)).mpr
    exact (pow_le_pow_left₀ hb0.le hb' _).trans (by simpa only [mul_comm] using hA0.1)
  have hEhi : elementary w (S \ A) j ≤ L^j / (Nat.factorial j : ℝ) := by
    apply (le_div_iff₀ (hfact j)).mpr
    simpa only [mul_comm] using hA0.2
  have hS0 := elementary_uniform_after_deletion w S ∅ a k (Finset.empty_subset S)
    (by simp) hε hw₀ hw₁ hb0.le
  rw [Finset.sdiff_empty] at hS0
  have hDlo : b^k / (Nat.factorial k : ℝ) ≤ elementary w S k :=
    (div_le_iff₀ (hfact k)).mpr (by rw [mul_comm]; exact hS0.1)
  have hDhi : elementary w S k ≤ L^k / (Nat.factorial k : ℝ) :=
    (le_div_iff₀ (hfact k)).mpr (by simpa only [mul_comm] using hS0.2)
  have hdlo : 0 < b^k / (Nat.factorial k : ℝ) := div_pos (pow_pos hb0 _) (hfact k)
  have hd : 0 < elementary w S k := hdlo.trans_le hDlo
  have hnum : 0 ≤ b^j / (Nat.factorial j : ℝ) := (div_pos (pow_pos hb0 _) (hfact j)).le
  have hnum' : 0 ≤ elementary w (S \ A) j := hnum.trans hElo
  change _ ≤ hitProbability w S A k ∧ hitProbability w S A k ≤ _
  rw [hitProbability_eq w hAS hAk]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hW
    calc
      _ ≤ (b^j / (Nat.factorial j : ℝ)) / elementary w S k :=
        div_le_div_of_nonneg_left hnum hd hDhi
      _ ≤ _ := div_le_div_of_nonneg_right hElo hd.le
  · apply mul_le_mul_of_nonneg_left _ hW
    calc
      _ ≤ elementary w (S \ A) j / (b^k / (Nat.factorial k : ℝ)) :=
        div_le_div_of_nonneg_left hnum' hdlo hDlo
      _ ≤ _ := div_le_div_of_nonneg_right hEhi hdlo.le

#print axioms hitProbability_uniform_ratio

end GreavesResampling
