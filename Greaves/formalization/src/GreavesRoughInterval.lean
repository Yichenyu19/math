import GreavesInterval

/-!
Obtain R37's full integer divisor counts from the rough-packet count
tables. The old rough part may have primes greater than X. The new one
is squarefree and only uses primes between the cutoff and X.
-/
namespace GreavesFinite

def IntervalSmallPrimes (cut n : Nat) : Prop :=
  ∀ p, IsPrime p → p ∣ n → p ≤ cut

def IntervalRoughPrimes (cut n : Nat) : Prop :=
  ∀ p, IsPrime p → p ∣ n → cut < p

/-- A squarefree product of primes in (cut,X]. There is no size bound
on the whole product, so this also applies to post-rounding rows. -/
def IntervalRoughPacket (cut X n : Nat) : Prop :=
  (∀ p, IsPrime p → p ∣ n → cut < p ∧ p ≤ X) ∧
  (∀ p, IsPrime p → ¬ p*p ∣ n)

theorem interval_has_prime_divisor (n : Nat) (hn : 1 < n) :
    ∃ p, IsPrime p ∧ p ∣ n := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl _⟩
    · by_cases he : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n
      · obtain ⟨d, hdn, hd1, hdne⟩ := he
        have hdle := Nat.le_of_dvd (by omega : 0 < n) hdn
        have hdz : d ≠ 0 := by
          intro e
          subst d
          simp at hdn
          omega
        obtain ⟨p, hpp, hpd⟩ := ih d (by omega) (by omega)
        exact ⟨p, hpp, Nat.dvd_trans hpd hdn⟩
      · exact False.elim (hp ⟨hn, fun d hd => by
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases h2 : d = n
            · exact Or.inr h2
            · exact False.elim (he ⟨d, hd, h1, h2⟩)⟩)

/-- Extract the full small-prime part without truncating any exponent. -/
theorem interval_small_rough_factorization (cut d : Nat) (hd : 0 < d) :
    ∃ d₀ d₁ : Nat, d = d₀*d₁ ∧ 0 < d₀ ∧ 0 < d₁ ∧
      IntervalSmallPrimes cut d₀ ∧ IntervalRoughPrimes cut d₁ := by
  classical
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases he : ∃ p, IsPrime p ∧ p ∣ d ∧ p ≤ cut
    · obtain ⟨p, hp, ⟨q, heq⟩, hpc⟩ := he
      have hq : 0 < q := by
        by_cases hz : q = 0
        · simp [hz] at heq
          omega
        · omega
      have hp1 := hp.1
      have hqle := Nat.mul_le_mul_right q (by omega : 2 ≤ p)
      have hqLt : q < d := by
        rw [Nat.two_mul, ← heq] at hqle
        omega
      obtain ⟨u, v, hqeq, hu, hv, hsmall, hrough⟩ := ih q hqLt hq
      refine ⟨p*u, v, by rw [heq, hqeq, Nat.mul_assoc], Nat.mul_pos (by omega) hu, hv, ?_, hrough⟩
      intro p' hp' hp'd
      rcases prime_dvd_mul hp' hp'd with h | h
      · rw [prime_dvd_prime hp' hp h]
        exact hpc
      · exact hsmall p' hp' h
    · refine ⟨1, d, by simp, by decide, hd, ?_, ?_⟩
      · intro p hp h
        have hp1 := hp.1
        have heq := Nat.dvd_one.mp h
        omega
      · intro p hp hpd
        by_cases hcut : p ≤ cut
        · exact False.elim (he ⟨p, hp, hpd, hcut⟩)
        · omega

theorem interval_supports_coprime {cut a b : Nat} (hpos : 0 < a ∨ 0 < b)
    (ha : IntervalSmallPrimes cut a) (hb : IntervalRoughPrimes cut b) :
    Nat.Coprime a b := by
  change Nat.gcd a b = 1
  by_cases he : Nat.gcd a b = 1
  · exact he
  · have hh : 0 < Nat.gcd a b := by
      rcases hpos with h | h
      · exact Nat.gcd_pos_of_pos_left b h
      · rw [Nat.gcd_comm]
        exact Nat.gcd_pos_of_pos_left a h
    obtain ⟨p, hp, hd⟩ := interval_has_prime_divisor (Nat.gcd a b) (by omega)
    have hle := ha p hp (Nat.dvd_trans hd (Nat.gcd_dvd_left _ _))
    have hlt := hb p hp (Nat.dvd_trans hd (Nat.gcd_dvd_right _ _))
    omega

theorem interval_rough_packet_dvd {cut X d n : Nat} (hn : IntervalRoughPacket cut X n)
    (hd : d ∣ n) : IntervalRoughPacket cut X d := by
  refine ⟨?_, ?_⟩
  · intro p hp hpd
    exact hn.1 p hp (Nat.dvd_trans hpd hd)
  · intro p hp hd2
    exact hn.2 p hp (Nat.dvd_trans hd2 hd)

theorem interval_old_short_packet_dvd {cut X d n : Nat}
    (hn : ∀ p, IsPrime p → cut < p → p ≤ X → ¬ p*p ∣ n)
    (hd0 : 0 < d) (hdX : d ≤ X) (hdr : IntervalRoughPrimes cut d)
    (hd : d ∣ n) : IntervalRoughPacket cut X d := by
  have hPr : ∀ p, IsPrime p → p ∣ d → cut < p ∧ p ≤ X := by
    intro p hp hpd
    exact ⟨hdr p hp hpd, Nat.le_trans (Nat.le_of_dvd hd0 hpd) hdX⟩
  refine ⟨hPr, ?_⟩
  intro p hp hpd
  have h := hPr p hp (Nat.dvd_trans (Nat.dvd_mul_right p p) hpd)
  exact hn p hp h.1 h.2 (Nat.dvd_trans hpd hd)

theorem interval_divisorCount_zero (xs : List Nat) (d : Nat)
    (h : ∀ m ∈ xs, ¬ d ∣ m) : divisorCount xs id d = 0 := by
  unfold divisorCount
  apply tally_zero
  intro i hi
  exact decide_eq_false (h i hi)

/-- Lift exactly the R37 local packet data to the short and long
all-integer count bounds. No joint old bound is used below X, and above
X the old interval contributes at most one, independently of how many
thresholds match it exactly. -/
theorem interval_reconstruct_from_packet_counts
    (Y X : Nat) (retained : List Nat) (ts : List τ)
    (classes : τ → List υ) (cut : τ → Nat) (labels : τ → υ → Nat)
    (before after : τ → υ → List Nat) (K : τ → Nat)
    (hOriginal : (intervalCombined retained ts classes
      (fun t u => (before t u).map (fun m => labels t u*m))).Perm (translatedInterval Y X))
    (hLabel : ∀ t ∈ ts, ∀ u ∈ classes t, IntervalSmallPrimes (cut t) (labels t u))
    (hBefore : ∀ t ∈ ts, ∀ u ∈ classes t, ∀ m ∈ before t u,
      IntervalRoughPrimes (cut t) m ∧
      ∀ p, IsPrime p → cut t < p → p ≤ X → ¬ p*p ∣ m)
    (hAfter : ∀ t ∈ ts, ∀ u ∈ classes t, ∀ m ∈ after t u, IntervalRoughPacket (cut t) X m)
    (hShort : ∀ t ∈ ts, ∀ u ∈ classes t, ∀ d : Nat, 0 < d → d ≤ X →
      IntervalRoughPacket (cut t) X d →
        divisorCount (after t u) id d = divisorCount (before t u) id d)
    (hLong : ∀ t ∈ ts, ∀ d : Nat, X < d → IntervalRoughPacket (cut t) X d →
      divisorCount ((classes t).flatMap (after t)) id d ≤ K t) :
    (∀ d : Nat, 0 < d → d ≤ X → divisorCount
      (intervalCombined retained ts classes (fun t u => (after t u).map (fun m => labels t u*m)))
      id d = (Y+X)/d - Y/d) ∧
    (∀ d : Nat, X < d → divisorCount
      (intervalCombined retained ts classes (fun t u => (after t u).map (fun m => labels t u*m)))
      id d ≤ 1 + (ts.map K).sum) := by
  classical
  have hClassMatch : ∀ t ∈ ts, ∀ u ∈ classes t, ∀ d₀ d₁ : Nat,
      0 < d₀ → 0 < d₁ → d₁ ≤ X → IntervalSmallPrimes (cut t) d₀ →
      IntervalRoughPrimes (cut t) d₁ →
      divisorCount ((after t u).map (fun m => labels t u*m)) id (d₀*d₁) =
        divisorCount ((before t u).map (fun m => labels t u*m)) id (d₀*d₁) := by
    intro t ht u hu d₀ d₁ hd₀ hd₁ hd₁X hs hr
    apply interval_class_matched
    · intro m hm
      exact interval_supports_coprime (Or.inl hd₀) hs (hBefore t ht u hu m hm).1
    · intro m hm
      exact interval_supports_coprime (Or.inl hd₀) hs (fun p hp hpd => (hAfter t ht u hu m hm).1 p hp hpd |>.1)
    · exact coprime_symm (interval_supports_coprime (Or.inr hd₁) (hLabel t ht u hu) hr)
    · by_cases hp : IntervalRoughPacket (cut t) X d₁
      · exact hShort t ht u hu d₁ hd₁ hd₁X hp
      · have hNewZero := interval_divisorCount_zero (after t u) d₁
          (fun m hm hdm => hp (interval_rough_packet_dvd (hAfter t ht u hu m hm) hdm))
        have hOldZero := interval_divisorCount_zero (before t u) d₁
          (fun m hm hdm => hp (interval_old_short_packet_dvd
            (hBefore t ht u hu m hm).2 hd₁ hd₁X hr hdm))
        rw [hNewZero, hOldZero]
  apply interval_reconstruct_grouped Y X retained ts classes _ _ K hOriginal
  · intro d hd hdX t ht u hu
    obtain ⟨d₀, d₁, he, hd₀, hd₁, hs, hr⟩ := interval_small_rough_factorization (cut t) d hd
    have hd₁X := Nat.le_trans (Nat.le_of_dvd hd (he ▸ Nat.dvd_mul_left d₁ d₀)) hdX
    rw [he]
    exact hClassMatch t ht u hu d₀ d₁ hd₀ hd₁ hd₁X hs hr
  · intro d hdX t ht
    obtain ⟨d₀, d₁, he, hd₀, hd₁, hs, hr⟩ :=
      interval_small_rough_factorization (cut t) d (by omega)
    rw [he]
    by_cases hd₁X : d₁ ≤ X
    · exact Or.inl (fun u hu => hClassMatch t ht u hu d₀ d₁ hd₀ hd₁ hd₁X hs hr)
    · refine Or.inr (Nat.le_trans (interval_threshold_full_count_le_rough (classes t)
        (labels t) (after t) d₀ d₁
        (fun u hu m hm => interval_supports_coprime (Or.inl hd₀) hs
          (fun p hp hpd => (hAfter t ht u hu m hm).1 p hp hpd |>.1))
        (fun u hu => coprime_symm (interval_supports_coprime (Or.inr hd₁)
          (hLabel t ht u hu) hr))) ?_)
      by_cases hp : IntervalRoughPacket (cut t) X d₁
      · exact hLong t ht d₁ (by omega) hp
      · rw [interval_divisorCount_zero ((classes t).flatMap (after t)) d₁ ?_]
        · exact Nat.zero_le _
        · intro m hm hdm
          obtain ⟨u, hu, hm'⟩ := List.mem_flatMap.mp hm
          exact hp (interval_rough_packet_dvd (hAfter t ht u hu m hm') hdm)

#print axioms interval_has_prime_divisor
#print axioms interval_small_rough_factorization
#print axioms interval_supports_coprime
#print axioms interval_rough_packet_dvd
#print axioms interval_old_short_packet_dvd
#print axioms interval_divisorCount_zero
#print axioms interval_reconstruct_from_packet_counts

end GreavesFinite
