import GreavesClassCounts
import GreavesRetained
import GreavesRetainedExceptional

namespace GreavesFinite

/-- Translate the executable bad-row test on the original interval value
straight to the two good prime powers needed in the multiplicative bound. -/
theorem r05_retained_two_primes_of_test {beta tau U X Y n : Nat}
    (hU : 0 < U) (hbt : beta ≤ tau) (hUT : U ≤ tau) (hTX : tau ≤ X)
    (hRet : n ∈ r05Retained beta tau U X Y) (hGood : retainedExceptional X beta U n = false) :
    ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n ∧ p ≤ beta ∧ q ≤ tau ∧
      (∀ k, p^k ∣ n → p^k ≤ tau) ∧ (∀ k, q^k ∣ n → q^k ≤ tau) := by
  have h := r05_retained_original hRet
  have hNo (hc : (∃ p, IsPrime p ∧ beta < p ∧ p ≤ X ∧ p^2 ∣ n) ∨
      (∃ p, IsPrime p ∧ p ≤ beta ∧ ∃ k, U < p^k ∧ p^k ∣ n)) : False := by
    rw [(retainedExceptional_iff hU).mpr hc] at hGood
    contradiction
  apply r05_retained_good_two_primes (by omega : 0 < n) hbt hUT hTX h.2.2
  · intro p hp hpb hpx hdiv
    exact hNo (Or.inl ⟨p,hp,hpb,hpx,by simpa [Nat.pow_two] using hdiv⟩)
  · intro p hp hpb k hdiv
    by_cases h : p^k ≤ U
    · exact h
    · exact False.elim (hNo (Or.inr ⟨p,hp,hpb,k,by omega,hdiv⟩))

/-- Native Mathlib-prime version for the subsequent factorization API. -/
theorem r05_retained_two_natPrimes_of_test {beta tau U X Y n : Nat}
    (hU : 0 < U) (hbt : beta ≤ tau) (hUT : U ≤ tau) (hTX : tau ≤ X)
    (hRet : n ∈ r05Retained beta tau U X Y) (hGood : retainedExceptional X beta U n = false) :
    ∃ p q : Nat, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ n ∧ q ∣ n ∧ p ≤ beta ∧ q ≤ tau ∧
      (∀ k, p^k ∣ n → p^k ≤ tau) ∧ (∀ k, q^k ∣ n → q^k ≤ tau) := by
  obtain ⟨p,q,hp,hq,hne,hpd,hqd,hpb,hqt,hpp,hqq⟩ :=
    r05_retained_two_primes_of_test hU hbt hUT hTX hRet hGood
  have hNative (r : Nat) : r.Prime ↔ IsPrime r := by
    rw [Nat.prime_def]
    rfl
  exact ⟨p,q,(hNative p).mpr hp,(hNative q).mpr hq,hne,hpd,hqd,hpb,hqt,hpp,hqq⟩

#print axioms r05_retained_two_primes_of_test
#print axioms r05_retained_two_natPrimes_of_test

end GreavesFinite
