import GreavesRawBridge
import Mathlib.Data.Nat.Factorization.Basic

/-!
R37. A row with two sufficiently small primary components already
has a strict positive margin after capping, irrespective of repetitions
of other primes or of primes above the cutoff.  More generally we may
add the guaranteed savings on *any* chosen set of prime labels.
-/

open GreavesFinite

namespace GreavesBridge

theorem rowHeight_le_of_le_rpow {X n : ℕ} {b : ℝ}
    (hX : 1 < X) (hn : 0 < n) (hu : (n : ℝ) ≤ (X : ℝ)^b) :
    rowHeight X n ≤ b := by
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  rw [← rowHeight_cast_power hX hn] at hu
  exact le_of_not_gt (fun hh => (not_lt_of_ge hu) (Real.rpow_lt_rpow_of_exponent_lt hx hh))

theorem height_surplus_eq_sum (X n : ℕ) :
    (omega n : ℝ) - rowHeight X n =
    ∑ p ∈ n.primeFactors, (1 - rowHeight X (p ^ n.factorization p)) := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  unfold omega
  congr 1
  unfold rowHeight
  rw [Real.log_nat_eq_sum_factorization, ← Finset.sum_div]
  simp only [Nat.cast_pow, Real.log_pow]
  rfl

theorem capped_margin_of_savings {X n : ℕ} {δ b : ℝ} (S : Finset ℕ)
    (hX : 1 < X) (hn : 0 < n)
    (hmem : ∀ p ∈ S, p.Prime ∧ p ≤ X ∧ p ∣ n)
    (hsmall : ∀ p ∈ S, ∀ k : ℕ, p ^ k ∣ n → ((p ^ k : ℕ) : ℝ) ≤ (X : ℝ)^b)
    (hsave : 1 + 2 * δ ≤ (S.card : ℝ) * (1 - b)) :
    lacksMargin X δ n = false := by
  let m := capRow X n
  have hX0 : 0 < X := by omega
  have hm : 0 < m := capRow_pos hn
  have hsub : S ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hpr, hpx, hdiv⟩ := hmem p hp
    exact hpr.mem_primeFactors ((dvd_capRow_iff hpr.pos hpx).mpr hdiv) hm.ne'
  have hc : ∀ p ∈ m.primeFactors, 0 ≤ 1 - rowHeight X (p ^ m.factorization p) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdiv : p ^ m.factorization p ∣ m := Nat.ordProj_dvd _ _
    have hbound := ((prime_pow_dvd_capRow_iff ((prime_iff_R03 _).mp hpr) hX0).mp hdiv).2
    apply sub_nonneg.mpr
    apply rowHeight_le_of_le_rpow hX (pow_pos hpr.pos _)
    rw [Real.rpow_one]
    exact_mod_cast hbound
  have hs : 1 + 2 * δ ≤ (omega m : ℝ) - rowHeight X m := by
    rw [height_surplus_eq_sum]
    calc
      _ ≤ (S.card : ℝ) * (1 - b) := hsave
      _ = ∑ _p ∈ S, (1 - b) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ S, (1 - rowHeight X (p ^ m.factorization p)) := by
        apply Finset.sum_le_sum
        intro p hp
        apply sub_le_sub_left
        exact rowHeight_le_of_le_rpow hX (pow_pos (hmem p hp).1.pos _)
          (hsmall p hp _ (dvd_trans (Nat.ordProj_dvd m p) (capRow_dvd X n)))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hc p hp)
  simp only [lacksMargin, decide_eq_false_iff_not, not_lt]
  change rowHeight X m + 1 + 2 * δ ≤ (omega m : ℝ)
  linarith

/-- Two original small primary parts suffice. All badness tests are on n,
and not on the potentially much smaller cap. -/
theorem retained_margin_of_two_primary_parts {X n T p q : ℕ} {δ t : ℝ}
    (hX : 1 < X) (hn : 0 < n) (hTX : T ≤ X)
    (hT : (T : ℝ) ≤ (X : ℝ)^t) (hgap : t + δ ≤ 1/2)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hpd : p ∣ n) (hqd : q ∣ n)
    (hpb : ∀ k : ℕ, p^k ∣ n → p^k ≤ T)
    (hqb : ∀ k : ℕ, q^k ∣ n → q^k ≤ T) :
    lacksMargin X δ n = false := by
  apply capped_margin_of_savings (b := t) {p, q} hX hn
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact ⟨hp, (by simpa using (hpb 1 (by simpa using hpd)).trans hTX), hpd⟩
    · exact ⟨hq, (by simpa using (hqb 1 (by simpa using hqd)).trans hTX), hqd⟩
  · intro r hr k hd
    apply le_trans _ hT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact_mod_cast hpb k hd
    · exact_mod_cast hqb k hd
  · rw [Finset.card_pair hne]
    push_cast
    linarith

theorem margin_of_free_labels {X n : ℕ} {δ t : ℝ} (S : Finset ℕ)
    (hX : 1 < X) (hn : 0 < n)
    (hmem : ∀ p ∈ S, p.Prime ∧ p ≤ X ∧ p ∣ n ∧ ¬p^2 ∣ n ∧
      (p : ℝ) ≤ (X : ℝ)^(1-t/3))
    (hsave : 1 + 2 * δ ≤ (S.card : ℝ) * (t/3)) :
    lacksMargin X δ n = false := by
  apply capped_margin_of_savings (b := 1-t/3) S hX hn
    (fun p hp => ⟨(hmem p hp).1, (hmem p hp).2.1, (hmem p hp).2.2.1⟩)
  · intro p hp k hd
    obtain ⟨hpr, _, _, hsq, hbound⟩ := hmem p hp
    have hk : k ≤ 1 := by
      by_contra! h
      exact hsq (dvd_trans (pow_dvd_pow p h) hd)
    exact (Nat.cast_le.mpr (show p^k ≤ p by
      simpa using (pow_le_pow_right₀ hpr.one_lt.le hk))).trans hbound
  · convert hsave using 2
    ring

#print axioms rowHeight_le_of_le_rpow
#print axioms height_surplus_eq_sum
#print axioms capped_margin_of_savings
#print axioms retained_margin_of_two_primary_parts
#print axioms margin_of_free_labels
end GreavesBridge

