import GreavesSmoothedLaw

/-!
# Relative error bounds for the finite resampling law

These are quantitative algebraic bounds. The eventual small maximum weight
and uniform positive bin mass are the later analytic inputs.
-/

open scoped BigOperators
open GreavesPacketLaw

namespace GreavesResampling

variable {P : Type*} [DecidableEq P]

/-- Uniform lower ratio of the remaining bin mass, for counts ≤ M and
deletion sets of size ≤ M. -/
noncomputable def shrink (w : P → ℝ) (S : Finset P) (M : ℕ) (ε : ℝ) : ℝ :=
  ((∑ p ∈ S, w p) - (2*M : ℕ) * ε) / ∑ p ∈ S, w p

/-- The leading approximation in the one-bin exact formula:
product of marked weights times (k)_a / L^a. -/
noncomputable def leading (w : P → ℝ) (S A : Finset P) (k : ℕ) : ℝ :=
  (∏ p ∈ A, w p) * ((Nat.choose k A.card : ℝ) * (Nat.factorial A.card : ℝ)) /
    (∑ p ∈ S, w p)^A.card

omit [DecidableEq P] in
theorem shrink_mem (w : P → ℝ) (S : Finset P) (M : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) (hL : 0 < (∑ p ∈ S, w p) - (2*M : ℕ) * ε) :
    0 < shrink w S M ε ∧ shrink w S M ε ≤ 1 := by
  have h : 0 < ∑ p ∈ S, w p := hL.trans_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hε))
  exact ⟨div_pos hL h, (div_le_one h).mpr (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hε))⟩

/-- A normalized symmetric sum, with explicit uniform lower error
0 < shrink^M ≤ k! E_k/L^k ≤ 1 for all k≤M. -/
theorem elementary_relative (w : P → ℝ) (S : Finset P) (M k : ℕ) {ε : ℝ}
    (hk : k ≤ M) (hε : 0 ≤ ε) (hw₀ : ∀ p ∈ S, 0 ≤ w p)
    (hw₁ : ∀ p ∈ S, w p ≤ ε) (hL : 0 < (∑ p ∈ S, w p) - (2*M : ℕ) * ε) :
    (shrink w S M ε)^M ≤ (Nat.factorial k : ℝ) * elementary w S k / (∑ p ∈ S, w p)^k ∧
      (Nat.factorial k : ℝ) * elementary w S k / (∑ p ∈ S, w p)^k ≤ 1 := by
  let L : ℝ := ∑ p ∈ S, w p
  let b : ℝ := L - (2*M : ℕ) * ε
  have hLp : 0 < L := hL.trans_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hε))
  have hsh := shrink_mem w S M hε hL
  have hMk : (↑(M+k : ℕ) : ℝ) ≤ ↑(2*M : ℕ) := Nat.cast_le.mpr (by omega)
  have hB : b ≤ L - (M+k : ℕ)*ε :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hMk hε) _
  have hh := elementary_uniform_after_deletion w S ∅ M k (Finset.empty_subset S)
    (by simp) hε hw₀ hw₁ (hL.le.trans hB)
  rw [Finset.sdiff_empty] at hh
  constructor
  · apply (pow_le_pow_of_le_one hsh.1.le hsh.2 hk).trans
    change ((b / L)^k) ≤ _
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (pow_nonneg hLp.le _)
    exact (pow_le_pow_left₀ hL.le hB _).trans hh.1
  · exact (div_le_one (pow_pos hLp _)).mpr hh.2

/-- Uniform two-sided relative bounds for the per-bin hit probability. -/
theorem hitProbability_relative (w : P → ℝ) (S A : Finset P) (M k : ℕ)
    {ε : ℝ} (hAS : A ⊆ S) (hk : k ≤ M)
    (hε : 0 ≤ ε) (hw₀ : ∀ p ∈ S, 0 ≤ w p) (hw₁ : ∀ p ∈ S, w p ≤ ε)
    (hL : 0 < (∑ p ∈ S, w p) - (2*M : ℕ) * ε) :
    (shrink w S M ε)^M * leading w S A k ≤ hitProbability w S A k ∧
      hitProbability w S A k ≤ leading w S A k / (shrink w S M ε)^M := by
  by_cases hAk : A.card ≤ k
  · let L : ℝ := ∑ p ∈ S, w p
    let b : ℝ := L - (M+k : ℕ)*ε
    let j : ℕ := k - A.card
    let W : ℝ := ∏ p ∈ A, w p
    let K : ℝ := (Nat.choose k A.card : ℝ) * (Nat.factorial A.card : ℝ)
    let η : ℝ := b / L
    have hLp : 0 < L := hL.trans_le <| sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hε)
    have hW : 0 ≤ W := Finset.prod_nonneg fun p hp => hw₀ p (hAS hp)
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hfact (u : ℕ) : 0 < (Nat.factorial u : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos u)
    have hbb : L - (2*M : ℕ)*ε ≤ b :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hε) _
    have hb : 0 < b := hL.trans_le hbb
    have hη : 0 < η := div_pos hb hLp
    have hη' : η ≤ 1 := (div_le_one hLp).mpr <| sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hε)
    have hsh := shrink_mem w S M hε hL
    have heη : shrink w S M ε ≤ η := div_le_div_of_nonneg_right hbb hLp.le
    have hA : A.card ≤ M := hAk.trans hk
    have hr := hitProbability_uniform_ratio w S A M k hAS hA hAk hε hw₀ hw₁ hb
    have hsum : j + A.card = k := Nat.sub_add_cancel hAk
    have hLk : L^k = L^j * L^A.card := by rw [← pow_add, hsum]
    have hfactk : (Nat.factorial k : ℝ) = K * (Nat.factorial j : ℝ) := by
      dsimp only [K, j]
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hAk).symm
    have hLead : leading w S A k = W*K / L^A.card := rfl
    have hl :
        W * ((b^j / (Nat.factorial j : ℝ)) / (L^k / (Nat.factorial k : ℝ))) =
          η^j * leading w S A k := by
      rw [hLead, hLk, hfactk, show η = b/L by rfl, div_pow]
      field_simp [(hfact j).ne', hLp.ne']
    have hu :
        W * ((L^j / (Nat.factorial j : ℝ)) / (b^k / (Nat.factorial k : ℝ))) =
          leading w S A k / η^k := by
      rw [hLead, hfactk, show η = b/L by rfl, div_pow, hLk]
      field_simp [(hfact j).ne', hLp.ne', hb.ne']
    have hpow (n : ℕ) (hn : n ≤ M) : (shrink w S M ε)^M ≤ η^n :=
      (pow_le_pow_of_le_one hsh.1.le hsh.2 hn).trans (pow_le_pow_left₀ hsh.1.le heη _)
    have hv : 0 ≤ leading w S A k := by rw [hLead]; positivity
    have hl' : η^j * leading w S A k ≤ hitProbability w S A k :=
      hl ▸ hr.1
    have hu' : hitProbability w S A k ≤ leading w S A k / η^k :=
      hu ▸ hr.2
    exact ⟨(mul_le_mul_of_nonneg_right (hpow j ((Nat.sub_le _ _).trans hk)) hv).trans hl',
      hu'.trans (div_le_div_of_nonneg_left hv (pow_pos hsh.1 _) (hpow k hk))⟩
  · have hn := lt_of_not_ge hAk
    have hz : hitProbability w S A k = 0 := by
      rw [hitProbability, hitMass_zero w (Or.inr hn), zero_div]
    have hZ : leading w S A k = 0 := by
      simp [leading, Nat.choose_eq_zero_of_lt hn]
    simp [hz, hZ]

#print axioms shrink_mem
#print axioms elementary_relative
#print axioms hitProbability_relative

section System

variable {I : Type*} [Fintype I] [Fintype P] [DecidableEq I]

/-- Product of the uniform relative lower factors of the bins. -/
noncomputable def gamma (bins : I → Finset P) (w : P → ℝ) (M : ℕ) (ε : I → ℝ) : ℝ :=
  ∏ i, (shrink w (bins i) M (ε i))^M

/-- The raw product of prescribed atom weights, by bins. -/
def markedWeight (A : I → Finset P) (w : P → ℝ) : ℝ := ∏ i, ∏ p ∈ A i, w p

/-- Uniform finite formulation of the smoothing hypotheses, with the
support bound stated only where the input probability is nonzero. -/
structure GoodResampling (bins : I → Finset P) (ν : Finset P → ℝ)
    (w : P → ℝ) (M : ℕ) (ε : I → ℝ) : Prop where
  input_nonneg : ∀ T, 0 ≤ ν T
  atom_nonneg : ∀ p, 0 ≤ w p
  eps_nonneg : ∀ i, 0 ≤ ε i
  atom_le_eps : ∀ i p, p ∈ bins i → w p ≤ ε i
  bin_mass : ∀ i, 0 < (∑ p ∈ bins i, w p) - (2*M : ℕ) * ε i
  occupancy_le : ∀ T, ν T ≠ 0 → ∀ i, occupancy bins T i ≤ M

omit [Fintype P] [DecidableEq I] in
theorem GoodResampling.gamma_pos {bins : I → Finset P} {ν : Finset P → ℝ}
    {w : P → ℝ} {M : ℕ} {ε : I → ℝ} (H : GoodResampling bins ν w M ε) :
    0 < gamma bins w M ε := by
  exact Finset.prod_pos fun i _ =>
    pow_pos ((shrink_mem w (bins i) M (H.eps_nonneg i) (H.bin_mass i)).1) _

/-- Average the uniform leading approximation over the original law;
the two errors multiply across finitely many bins, not across packets. -/
theorem resampled_hit_vs_leading {bins A : I → Finset P} {ν : Finset P → ℝ}
    {w : P → ℝ} {M : ℕ} {ε : I → ℝ}
    (H : GoodResampling bins ν w M ε)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j))) (hA : ∀ i, A i ⊆ bins i) :
    let F : ℝ := ∑ T : Finset P, ν T * ∏ i, leading w (bins i) (A i) (occupancy bins T i)
    gamma bins w M ε * F ≤
      (∑ U : Finset P, resampledLaw bins ν w U * incidence (merge A) U) ∧
    (∑ U : Finset P, resampledLaw bins ν w U * incidence (merge A) U) ≤
      F / gamma bins w M ε := by
  have hγ := H.gamma_pos
  have hv i (k : ℕ) : 0 ≤ leading w (bins i) (A i) k := by
    unfold leading
    have hh : 0 ≤ ∏ p ∈ A i, w p := Finset.prod_nonneg fun p _ => H.atom_nonneg p
    have hL : 0 ≤ ∑ p ∈ bins i, w p := Finset.sum_nonneg fun p _ => H.atom_nonneg p
    positivity
  have hh i (k : ℕ) : 0 ≤ hitProbability w (bins i) (A i) k := by
    apply div_nonneg
    · exact Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun p _ => H.atom_nonneg p
    · exact Finset.sum_nonneg fun t _ => Finset.prod_nonneg fun p _ => H.atom_nonneg p
  have rel T (hn : ν T ≠ 0) (i : I) :=
    hitProbability_relative w (bins i) (A i) M (occupancy bins T i)
      (hA i) (H.occupancy_le T hn i) (H.eps_nonneg i)
      (fun p _ => H.atom_nonneg p) (H.atom_le_eps i) (H.bin_mass i)
  rw [resampledLaw_profile_hit bins A hdis hA]
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro T _
    by_cases hn : ν T = 0
    · simp [hn]
    · rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (H.input_nonneg T)
      rw [gamma, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod₀
      · intro i _
        exact mul_nonneg (pow_nonneg
          (shrink_mem w (bins i) M (H.eps_nonneg i) (H.bin_mass i)).1.le _) (hv i _)
      · intro i _
        exact (rel T hn i).1
  · simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    apply Finset.sum_le_sum
    intro T _
    by_cases hn : ν T = 0
    · simp [hn]
    · apply mul_le_mul_of_nonneg_left _ (H.input_nonneg T)
      rw [← div_eq_mul_inv, gamma, ← Finset.prod_div_distrib]
      apply Finset.prod_le_prod₀
      · intro i _
        exact hh i _
      · intro i _
        exact (rel T hn i).2

/-- The expected leading term from the exact short moments factorizes into
the marked product times one normalized elementary symmetric sum per bin. -/
theorem leading_expectation_eq
    (bins A : I → Finset P) (ν : Finset P → ℝ) (w : P → ℝ)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    (hshort : ∀ C ∈ profileChoices bins (fun i => (A i).card),
      ∑ T : Finset P, ν T * incidence (merge C) T = ∏ p ∈ merge C, w p) :
    (∑ T : Finset P, ν T * ∏ i, leading w (bins i) (A i) (occupancy bins T i)) =
      markedWeight A w * ∏ i,
        (Nat.factorial (A i).card : ℝ) * elementary w (bins i) (A i).card /
          (∑ p ∈ bins i, w p)^(A i).card := by
  let g (i : I) : ℝ := (∏ p ∈ A i, w p) * (Nat.factorial (A i).card : ℝ) /
    (∑ p ∈ bins i, w p)^(A i).card
  have hLead (i : I) (k : ℕ) :
      leading w (bins i) (A i) k = g i * (Nat.choose k (A i).card : ℝ) := by
    simp only [leading, g, div_eq_mul_inv]
    ring
  have hn := joint_binomial_moment bins hdis (fun i => (A i).card) ν w hshort
  simp only [hLead, Finset.prod_mul_distrib]
  calc
    _ = (∏ i, g i) * ∑ T : Finset P, ν T * ∏ i,
        (Nat.choose (occupancy bins T i) (A i).card : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T _
      ring
    _ = _ := by
      change (∏ i, g i) * (∑ T : Finset P, ν T * ∏ i,
        (Nat.choose (T ∩ bins i).card (A i).card : ℝ)) = _
      rw [hn, ← Finset.prod_mul_distrib]
      unfold markedWeight
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      simp only [g, div_eq_mul_inv]
      ring

/-- Final explicit short-moment comparison. As gamma→1 this is the
uniform statement (1+o(1))/d after specializing w(p)=1/p. -/
theorem resampled_short_moment {bins A : I → Finset P} {ν : Finset P → ℝ}
    {w : P → ℝ} {M : ℕ} {ε : I → ℝ} (H : GoodResampling bins ν w M ε)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j))) (hA : ∀ i, A i ⊆ bins i)
    (ha : ∀ i, (A i).card ≤ M)
    (hshort : ∀ C ∈ profileChoices bins (fun i => (A i).card),
      ∑ T : Finset P, ν T * incidence (merge C) T = ∏ p ∈ merge C, w p) :
    markedWeight A w * (gamma bins w M ε)^2 ≤
      (∑ U : Finset P, resampledLaw bins ν w U * incidence (merge A) U) ∧
    (∑ U : Finset P, resampledLaw bins ν w U * incidence (merge A) U) ≤
      markedWeight A w / gamma bins w M ε := by
  have h := resampled_hit_vs_leading H hdis hA
  dsimp only at h
  rw [leading_expectation_eq bins A ν w hdis hshort] at h
  let E (i : I) := (Nat.factorial (A i).card : ℝ) * elementary w (bins i) (A i).card /
    (∑ p ∈ bins i, w p)^(A i).card
  have hE (i : I) := elementary_relative w (bins i) M (A i).card (ha i)
    (H.eps_nonneg i) (fun p _ => H.atom_nonneg p) (H.atom_le_eps i) (H.bin_mass i)
  have hb0 : gamma bins w M ε ≤ ∏ i, E i :=
    Finset.prod_le_prod₀
      (fun i _ => (pow_pos (shrink_mem w (bins i) M (H.eps_nonneg i) (H.bin_mass i)).1 _).le)
      (fun i _ => (hE i).1)
  have hb1 : ∏ i, E i ≤ 1 := Finset.prod_le_one₀
    (fun i _ => (pow_pos (shrink_mem w (bins i) M (H.eps_nonneg i) (H.bin_mass i)).1 _).le.trans (hE i).1)
    (fun i _ => (hE i).2)
  have h0 : 0 ≤ markedWeight A w := Finset.prod_nonneg fun i _ =>
    Finset.prod_nonneg fun p _ => H.atom_nonneg p
  constructor
  · refine le_trans ?_ h.1
    change markedWeight A w * (gamma bins w M ε)^2 ≤ gamma bins w M ε * (markedWeight A w * ∏ i, E i)
    rw [pow_two, ← mul_assoc, mul_comm (markedWeight A w), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb0 h0) H.gamma_pos.le
  · refine le_trans h.2 ?_
    change (markedWeight A w * ∏ i, E i) / gamma bins w M ε ≤ _
    exact div_le_div_of_nonneg_right (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb1 h0)
      H.gamma_pos.le

#print axioms resampled_hit_vs_leading
#print axioms leading_expectation_eq
#print axioms resampled_short_moment

end System

end GreavesResampling
