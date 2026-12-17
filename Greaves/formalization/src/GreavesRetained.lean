import GreavesClassPartition
import GreavesCap

namespace GreavesFinite

def R05SmallPowerBound (beta U n : Nat) : Prop :=
  ∀ p, IsPrime p → p ≤ beta → ∀ k, p^k ∣ n → p^k ≤ U

/-- If a positive integer has only p as a possible prime divisor, it is
a power of p, including 1 = p^0. -/
theorem r05_power_of_single_prime (p n : Nat) (hn : 0 < n) (hp : IsPrime p)
    (hOnly : ∀ q, IsPrime q → q ∣ n → q = p) :
    ∃ e : Nat, n = p^e := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 1
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨q, hq, hqn⟩ := interval_has_prime_divisor n (by omega)
      have hqp := hOnly q hq hqn
      subst q
      obtain ⟨m, hm⟩ := hqn
      have hm0 : 0 < m := by
        by_cases he : m = 0
        · simp [he] at hm; omega
        · omega
      have hp1 := hp.1
      have hmul := Nat.mul_le_mul_right m (by omega : 2 ≤ p)
      rw [Nat.two_mul, ← hm] at hmul
      have hml : m < n := by omega
      obtain ⟨e, he⟩ := ih m hml hm0
        (fun q hq hqm => hOnly q hq (hm.symm ▸ Nat.dvd_trans hqm (Nat.dvd_mul_left m p)))
      refine ⟨e+1, ?_⟩
      rw [hm, he, Nat.pow_succ, Nat.mul_comm]

theorem r05_nonexceptional_prime_power_bound {beta tau U X n q : Nat}
    (hUT : U ≤ tau) (hTX : tau ≤ X)
    (hSmall : R05SmallPowerBound beta U n) (hSquare : R05NoSquares beta X n)
    (hq : IsPrime q) (hqt : q ≤ tau) :
    ∀ k : Nat, q^k ∣ n → q^k ≤ tau := by
  intro k hdiv
  by_cases hqb : q ≤ beta
  · exact Nat.le_trans (hSmall q hq hqb k hdiv) hUT
  · by_cases hk : 2 ≤ k
    · exact False.elim (hSquare q hq (by omega) (Nat.le_trans hqt hTX)
        (by simpa [Nat.pow_two] using Nat.pow_dvd_of_le_of_pow_dvd hk hdiv))
    · have h01 : k = 0 ∨ k = 1 := by omega
      rcases h01 with rfl | rfl
      · have hh := hq.1
        simp
        omega
      · simpa using hqt

/-- A retained nonexceptional original row has a small prime and a second
different prime at most tau; all powers of both primes that divide the
original row are at most tau. No cutoff is applied before this test. -/
theorem r05_retained_good_two_primes {beta tau U X n : Nat}
    (hn : 0 < n) (hbt : beta ≤ tau) (hUT : U ≤ tau) (hTX : tau ≤ X)
    (hRet : r05Classify beta tau U X n = none)
    (hSquare : R05NoSquares beta X n) (hSmall : R05SmallPowerBound beta U n) :
    ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n ∧ p ≤ beta ∧ q ≤ tau ∧
      (∀ k, p^k ∣ n → p^k ≤ tau) ∧ (∀ k, q^k ∣ n → q^k ≤ tau) := by
  classical
  have hR := r05_classify_spec beta tau U X n
  rw [hRet] at hR
  have hP : ∃ p, IsPrime p ∧ p ∣ n ∧ p ≤ beta := by
    by_cases h : ∃ p, IsPrime p ∧ p ∣ n ∧ p ≤ beta
    · exact h
    · refine False.elim (hR.1 ⟨?_, hSquare⟩)
      intro p hp hpd
      exact Nat.lt_of_not_ge (fun hpb => h ⟨p,hp,hpd,hpb⟩)
  obtain ⟨p, hp, hpn, hpb⟩ := hP
  have hpt : p ≤ tau := Nat.le_trans hpb hbt
  by_cases hQ : ∃ q, IsPrime q ∧ q ∣ n ∧ q ≤ tau ∧ q ≠ p
  · obtain ⟨q, hq, hqn, hqt, hneq⟩ := hQ
    exact ⟨p, q, hp, hq, Ne.symm hneq, hpn, hqn, hpb, hqt,
      r05_nonexceptional_prime_power_bound hUT hTX hSmall hSquare hp hpt,
      r05_nonexceptional_prime_power_bound hUT hTX hSmall hSquare hq hqt⟩
  · obtain ⟨u, m, he, hu, _, huS, hmR⟩ := interval_small_rough_factorization tau n hn
    have hpu : p ∣ u := by
      have hd : p ∣ u*m := he ▸ hpn
      rcases prime_dvd_mul hp hd with h | h
      · exact h
      · have hg := hmR p hp h
        omega
    have huOnly : ∀ q, IsPrime q → q ∣ u → q = p := by
      intro q hq hqu
      by_cases hqp : q = p
      · exact hqp
      · exact False.elim (hQ ⟨q, hq, he.symm ▸ Nat.dvd_trans hqu (Nat.dvd_mul_right u m),
          huS q hq hqu, hqp⟩)
    obtain ⟨e, heu⟩ := r05_power_of_single_prime p u hu hp huOnly
    have he0 : 0 < e := by
      by_cases hz : e = 0
      · simp [hz] at heu
        rw [heu] at hpu
        have h1 := Nat.dvd_one.mp hpu
        have hh := hp.1
        omega
      · omega
    have huU : u ≤ U := by
      have hpE : p^e ∣ n := by
        rw [← heu, he]
        exact Nat.dvd_mul_right u m
      rw [heu]
      exact hSmall p hp hpb e hpE
    have hmSq : R05NoSquares tau X m := by
      intro q hq hqt hqX hqm
      exact hSquare q hq (Nat.lt_of_le_of_lt hbt hqt) hqX
        (he.symm ▸ Nat.dvd_trans hqm (Nat.dvd_mul_left m u))
    exact False.elim (hR.2 u ⟨⟨p,e,hp,hpb,he0,heu,huU⟩, m, he, hmR, hmSq⟩)

/-- Even if n was originally divisible by such a square, truncation
removes every square strictly beyond X. Exception classification must
therefore use n rather than this capped value. -/
theorem r05_cap_no_square_beyond_X {X p n : Nat} (hX : 0 < X)
    (hp : IsPrime p) (h : X < p^2) : ¬ p^2 ∣ capRow X n := by
  intro hpD
  have hh := ((prime_pow_dvd_capRow_iff hp hX).mp hpD).2
  omega

#print axioms r05_power_of_single_prime
#print axioms r05_nonexceptional_prime_power_bound
#print axioms r05_retained_good_two_primes
#print axioms r05_cap_no_square_beyond_X

end GreavesFinite
