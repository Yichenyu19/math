import CP20.QuadraticFiber

/-!
# Möbius coefficients prime to a modulus

Removing a new prime from the allowable divisors divides the generating
function by 1-z^deg(P).  Here only the coefficient recurrence is used.
Repeated primes do not change the restriction.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Divisor
variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
theorem sqfree_of_mu_ne_zero {M : K[X]} (hm : mobius M ≠ 0) : Squarefree M :=
  by_contra fun h => hm (mobius_of_not_squarefree h)

theorem restriction_step {P S : K[X]} (hp : Irreducible P) (hm : P.Monic)
    (hc : IsCoprime P S) {j : ℕ} (hj : P.natDegree ≤ j) :
    muRestricted (P*S) j =
      muRestricted S j + muRestricted (P*S) (j-P.natDegree) := by
  let A := (monics K j).filter (fun M => IsCoprime S M)
  have he : A.filter (fun M => ¬ P ∣ M) =
      (monics K j).filter (fun M => IsCoprime (P*S) M) := by
    ext M
    simp only [A,Finset.mem_filter,IsCoprime.mul_left_iff,hp.coprime_iff_not_dvd]
    tauto
  have hf : -muRestricted (P*S) (j-P.natDegree) =
      ∑ M ∈ A with P ∣ M, mobius M := by
    rw [muRestricted, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij_ne_zero (fun Q _ _ => P*Q) ?_ ?_ ?_ ?_
    · intro Q hQ _
      obtain ⟨hq,h⟩ := Finset.mem_filter.mp hQ
      obtain ⟨hqm,hqd⟩ := mem_monics.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_monics.mpr ⟨hm.mul hqm,by rw [hm.natDegree_mul hqm,hqd,Nat.add_sub_of_le hj]⟩,
          hc.symm.mul_right (IsCoprime.mul_left_iff.mp h).2⟩, dvd_mul_right _ _⟩
    · exact fun _ _ _ _ _ _ he => mul_left_cancel₀ hm.ne_zero he
    · intro M hM hμ
      obtain ⟨hM',Q,rfl⟩ := Finset.mem_filter.mp hM
      obtain ⟨hmq,h⟩ := Finset.mem_filter.mp hM'
      obtain ⟨hmon,hdeg⟩ := mem_monics.mp hmq
      have hq := hm.of_mul_monic_left hmon
      rw [hm.natDegree_mul hq] at hdeg
      have hsq := sqfree_of_mu_ne_zero hμ
      have hcop := (squarefree_mul_iff.mp hsq).1.isCoprime
      refine ⟨Q,Finset.mem_filter.mpr ⟨mem_monics.mpr ⟨hq,by omega⟩,
        hcop.mul_left (IsCoprime.mul_right_iff.mp h).2⟩,?_,rfl⟩
      simpa only [mobius_mul hsq,mobius_irreducible hp,neg_one_mul] using hμ
    · intro Q hQ hμ
      have hsq := sqfree_of_mu_ne_zero (neg_ne_zero.mp hμ)
      have h := (IsCoprime.mul_left_iff.mp (Finset.mem_filter.mp hQ).2).1
      rw [mobius_mul (squarefree_mul_iff.mpr ⟨h.isRelPrime,hp.squarefree,hsq⟩),
        mobius_irreducible hp,neg_one_mul]
  have heq := Finset.sum_filter_add_sum_filter_not A (fun M => P ∣ M) mobius
  rw [← hf,he] at heq
  change -muRestricted (P*S) (j-P.natDegree) + muRestricted (P*S) j =
    muRestricted S j at heq
  omega

theorem restriction_stable {P S : K[X]} (hp : Irreducible P) {j : ℕ}
    (h : P ∣ S ∨ j < P.natDegree) :
    muRestricted (P*S) j = muRestricted S j := by
  have he : (monics K j).filter (fun M => IsCoprime (P*S) M) =
      (monics K j).filter (fun M => IsCoprime S M) := by
    ext M
    rw [Finset.mem_filter,Finset.mem_filter,IsCoprime.mul_left_iff]
    refine ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,?_,a.2⟩⟩
    rcases h with hd|hl
    · exact a.2.of_isCoprime_of_dvd_left hd
    · obtain ⟨hm,hd⟩ := mem_monics.mp a.1
      exact hp.coprime_iff_not_dvd.mpr fun hh =>
        hl.not_ge (hd ▸ natDegree_le_of_dvd hh hm.ne_zero)
  rw [muRestricted,muRestricted,he]

theorem muSum_bound (K : Type) [Field K] [Fintype K] (j : ℕ) :
    |muSum K j| ≤ (Fintype.card K:ℤ) := by
  match j with
  | 0 =>
    rw [muSum_zero,abs_one]
    exact_mod_cast (Fintype.card_pos (α:=K))
  | 1 => rw [muSum_one,abs_neg,abs_of_nonneg (Int.natCast_nonneg _)]
  | k+2 => rw [complete_cancellation K (by omega),abs_zero]; exact Int.natCast_nonneg _

theorem restricted_bound {S : K[X]} (hs : S.Monic) (j : ℕ) :
    |muRestricted S j| ≤ (Fintype.card K:ℤ)*2^(j+S.natDegree) := by
  by_cases hz : S.natDegree = 0
  · rw [hs.natDegree_eq_zero.mp hz,muRestricted_one]
    exact (muSum_bound K j).trans (le_mul_of_one_le_right (Int.natCast_nonneg _)
      (one_le_pow₀ (by decide : (1:ℤ) ≤ 2)))
  obtain ⟨P,hP⟩ := primes_nonempty hs (Nat.pos_of_ne_zero hz)
  obtain ⟨hp,hm,S',hS⟩ := (mem_primes hs.ne_zero).mp hP
  rw [hS] at hs ⊢
  have hs' := hm.of_mul_monic_left hs
  have hd := hp.natDegree_pos
  have he := hm.natDegree_mul hs'
  have hn := restricted_bound hs' j
  have hi : ∀ m, m < j+(P*S').natDegree →
      (Fintype.card K:ℤ)*2^m ≤ (Fintype.card K:ℤ)*2^(j+(P*S').natDegree-1) := by
    intro m h
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) (by omega))
      (Int.natCast_nonneg _)
  have ht := hn.trans (hi _ (by omega))
  by_cases h : P ∣ S' ∨ j < P.natDegree
  · rw [restriction_stable hp h]
    exact hn.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by decide) (by omega))
      (Int.natCast_nonneg _))
  push Not at h
  have hu := restricted_bound hs (j-P.natDegree)
  rw [restriction_step hp hm (hp.coprime_iff_not_dvd.mpr h.1) h.2]
  refine (abs_add_le _ _).trans ((add_le_add ht (hu.trans (hi _ (by omega)))).trans ?_)
  rw [← mul_two,mul_assoc,← pow_succ, Nat.sub_add_cancel (by omega)]
termination_by j + S.natDegree
decreasing_by all_goals rw [hS]; omega

end CP20.Divisor
