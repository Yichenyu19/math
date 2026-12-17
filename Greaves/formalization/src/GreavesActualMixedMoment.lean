import GreavesMixedConditionalPacket

/-! Every integer d ≤ D is hit with probability exactly 1/d by
the actual joint law of a repaired squarefull state and a
conditionally squarefree prime packet. The state law here is
arbitrary, and is not identified with the original geometric law. -/

open Finset Finsupp
open scoped BigOperators Nat.Prime

namespace GreavesPowerState

def TruncatedStateMoments (D : ℕ) (F : ℕ → ℝ) : Prop :=
  ∀ u, u ∣ Q D → h u ≤ D^2 →
    (∑ t ∈ (Q D).divisors.filter (fun t => u ∣ t), F t) = 1/(h u:ℝ)

def ConditionalPacketMoments (D : ℕ) (F : ℕ → ℝ) (law : ℕ → Finset ℕ → ℝ) : Prop :=
  ∀ t ∈ (Q D).divisors, F t ≠ 0 → ∀ T ⊆ available D t, simpleProduct T ≤ D →
    (∑ B ∈ (available D t).powerset.filter (fun B => T ⊆ B), law t B) =
      ∏ p ∈ T, conditionalTheta D p

noncomputable def jointDivisibilityProbability (D : ℕ) (F : ℕ → ℝ) (law : ℕ → Finset ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ t ∈ (Q D).divisors, F t *
    ∑ B ∈ (available D t).powerset.filter (fun B => d ∣ packetInteger t B), law t B

theorem repaired_mixed_test_moment {D d : ℕ} (hd : d ≠ 0) (hdD : d ≤ D)
    (F : ℕ → ℝ) (hF : TruncatedStateMoments D F)
    (T : Finset ℕ) (hT : T ⊆ (simplePrimes d).filter (fun p => p ≤ Nat.sqrt D)) :
    (∑ t ∈ (Q D).divisors, if higherPart d ∣ h t ∧ ∀ p ∈ T, p^2 ∣ h t then F t else 0) =
      1/((higherPart d:ℝ)*∏ p ∈ T, (p:ℝ)^2) := by
  have hD : D ≠ 0 := by omega
  have hsub : T ⊆ simplePrimes d := hT.trans (Finset.filter_subset _ _)
  have hpower := mixedTest_prime_powers_cap (Nat.pos_of_ne_zero hD) hd hdD hT
  obtain ⟨u,⟨hu,hud⟩,_⟩ := squarefull_cap_state_exists hD (mixedTest_squarefull hsub) hpower
  have htest : h u ≤ D^2 := by
    rw [hud]
    exact (Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hd) 2) (mixedTest_dvd_d_sq hd hsub)).trans
      (Nat.pow_le_pow_left hdD _)
  have hM := hF u hu htest
  rw [← Finset.sum_filter]
  have hsets : (Q D).divisors.filter (fun t => higherPart d ∣ h t ∧ ∀ p ∈ T, p^2 ∣ h t) =
      (Q D).divisors.filter (fun t => u ∣ t) := by
    ext t
    rw [Finset.mem_filter,Finset.mem_filter]
    constructor
    · rintro ⟨ht,he⟩
      have ht₀ := ne_zero_of_dvd_ne_zero (Q_ne_zero D) (Nat.dvd_of_mem_divisors ht)
      have hu₀ := ne_zero_of_dvd_ne_zero (Q_ne_zero D) hu
      have h' := (mixedTest_dvd_iff (h_ne_zero ht₀) hsub).mpr he
      rw [← hud] at h'
      exact ⟨ht,(h_dvd_h_iff hu₀ ht₀).mp h'⟩
    · rintro ⟨ht,hut⟩
      have ht₀ := ne_zero_of_dvd_ne_zero (Q_ne_zero D) (Nat.dvd_of_mem_divisors ht)
      have hu₀ := ne_zero_of_dvd_ne_zero (Q_ne_zero D) hu
      have h' := (h_dvd_h_iff hu₀ ht₀).mpr hut
      rw [hud] at h'
      exact ⟨ht,(mixedTest_dvd_iff (h_ne_zero ht₀) hsub).mp h'⟩
  rw [hsets,hM,hud,mixedTest]
  push_cast
  rfl

theorem actual_repaired_mixed_divisibility {D d : ℕ} (hd : d ≠ 0) (hdD : d ≤ D)
    (F : ℕ → ℝ) (law : ℕ → Finset ℕ → ℝ)
    (hF : TruncatedStateMoments D F) (hLaw : ConditionalPacketMoments D F law) :
    jointDivisibilityProbability D F law d = 1/(d:ℝ) := by
  classical
  have hD : D ≠ 0 := by omega
  unfold jointDivisibilityProbability
  have hterms (t : ℕ) (ht : t ∈ (Q D).divisors) :
      F t * (∑ B ∈ (available D t).powerset.filter (fun B => d ∣ packetInteger t B), law t B) =
        if higherPart d ∣ h t then
          (∏ p ∈ simplePrimes d, conditionalTheta D p) *
            (F t * ∏ p ∈ (simplePrimes d).filter (fun p => p ≤ Nat.sqrt D),
              (1 + if p^2 ∣ h t then (p:ℝ) else 0)) else 0 := by
    have ht' := Nat.dvd_of_mem_divisors ht
    have ht₀ := ne_zero_of_dvd_ne_zero (Q_ne_zero D) ht'
    by_cases hF0 : F t = 0
    · simp [hF0]
    · by_cases htest : higherPart d ∣ h t
      · rw [if_pos htest]
        have he : (available D t).powerset.filter (fun B => d ∣ packetInteger t B) =
            (available D t).powerset.filter (fun B => simpleNeeded d t ⊆ B) := by
          apply Finset.filter_congr
          intro B hB
          rw [packet_integer_dvd_iff hd ht₀ (Finset.mem_powerset.mp hB),and_iff_right htest]
        rw [he,hLaw t ht hF0 _ (simpleNeeded_available hdD) (simpleNeeded_product_le hd hdD)]
        rw [conditionalTheta_needed_product hD ht']
        ring
      · rw [if_neg htest]
        have he : (available D t).powerset.filter (fun B => d ∣ packetInteger t B) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro B hB hbd
          exact htest ((packet_integer_dvd_iff hd ht₀ (Finset.mem_powerset.mp hB)).mp hbd).1
        simp [he]
  rw [Finset.sum_congr rfl hterms]
  have hh (t : ℕ) :
      (if higherPart d ∣ h t then
          (∏ p ∈ simplePrimes d, conditionalTheta D p) *
            (F t * ∏ p ∈ (simplePrimes d).filter (fun p => p ≤ Nat.sqrt D),
              (1 + if p^2 ∣ h t then (p:ℝ) else 0)) else 0) =
      (∏ p ∈ simplePrimes d, conditionalTheta D p) *
        (if higherPart d ∣ h t then F t * ∏ p ∈ (simplePrimes d).filter
          (fun p => p ≤ Nat.sqrt D), (1 + if p^2 ∣ h t then (p:ℝ) else 0) else 0) := by
    split_ifs <;> simp
  simp_rw [hh]
  rw [← Finset.mul_sum]
  have hmix := mixed_squarefull_squarefree_moment D (higherPart d) (higherPart_ne_zero d)
    (Q D).divisors F (fun t => higherPart d ∣ h t) (fun t p => p^2 ∣ h t) (simplePrimes d)
    (fun _ h => simple_primes_prime h) (repaired_mixed_test_moment hd hdD F hF)
  rw [hmix]
  conv_rhs => rw [d_eq_higher_mul_simple hd]
  unfold simpleProduct
  push_cast
  rfl

#print axioms repaired_mixed_test_moment
#print axioms actual_repaired_mixed_divisibility
end GreavesPowerState
