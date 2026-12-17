import GreavesFinite

namespace GreavesFinite

/-- Least common multiple of the positive integers at most the cutoff. -/
def rangeLcm : Nat → Nat
  | 0 => 1
  | x + 1 => (rangeLcm x).lcm (x + 1)

/-- A row with each prime exponent truncated at the largest admissible power. -/
def capRow (X n : Nat) : Nat := n.gcd (rangeLcm X)

theorem rangeLcm_pos (X : Nat) : 0 < rangeLcm X := by
  induction X with
  | zero => decide
  | succ X ih =>
    exact Nat.lcm_pos ih (Nat.succ_pos X)

theorem dvd_rangeLcm {X d : Nat} (hd : 0 < d) (hdX : d ≤ X) :
    d ∣ rangeLcm X := by
  induction X with
  | zero => omega
  | succ X ih =>
    change d ∣ (rangeLcm X).lcm (X + 1)
    by_cases h : d ≤ X
    · exact Nat.dvd_trans (ih h) (Nat.dvd_lcm_left ..)
    · have hEq : d = X + 1 := by omega
      rw [hEq]
      exact Nat.dvd_lcm_right ..

theorem capRow_dvd (X n : Nat) : capRow X n ∣ n :=
  Nat.gcd_dvd_left .. 

theorem capRow_pos {X n : Nat} (hn : 0 < n) : 0 < capRow X n :=
  Nat.gcd_pos_of_pos_left (rangeLcm X) hn

theorem dvd_capRow_iff {X n d : Nat} (hd : 0 < d) (hX : d ≤ X) :
    d ∣ capRow X n ↔ d ∣ n :=
  ⟨fun h => Nat.dvd_trans h (capRow_dvd X n),
    fun h => Nat.dvd_gcd h (dvd_rangeLcm hd hX)⟩

/-- A prime power dividing an LCM divides one of the arguments. -/
theorem prime_pow_dvd_lcm_iff {p : Nat} (hp : IsPrime p) (k a b : Nat) :
    p^k ∣ Nat.lcm a b ↔ p^k ∣ a ∨ p^k ∣ b := by
  constructor
  · induction k generalizing a b with
    | zero => simp
    | succ k ih =>
      intro h
      by_cases ha : p ∣ a
      · by_cases hb : p ∣ b
        · obtain ⟨a', rfl⟩ := ha
          obtain ⟨b', rfl⟩ := hb
          rw [Nat.lcm_mul_left, Nat.pow_succ, Nat.mul_comm (p^k) p] at h
          have h' : p^k ∣ Nat.lcm a' b' := Nat.dvd_of_mul_dvd_mul_left (by have := hp.1; omega) h
          rcases ih a' b' h' with h' | h'
          · exact Or.inl (by rw [Nat.pow_succ, Nat.mul_comm (p^k) p]; exact Nat.mul_dvd_mul_left p h')
          · exact Or.inr (by rw [Nat.pow_succ, Nat.mul_comm (p^k) p]; exact Nat.mul_dvd_mul_left p h')
        · have hcop : Nat.Coprime (p^(k+1)) b :=
            (prime_coprime_of_not_dvd hp hb).pow_left (k + 1)
          have hm := Nat.dvd_trans h (Nat.lcm_dvd_mul a b)
          exact Or.inl (hcop.dvd_of_dvd_mul_right hm)
      · have hcop : Nat.Coprime (p^(k+1)) a :=
          (prime_coprime_of_not_dvd hp ha).pow_left (k + 1)
        have hm := Nat.dvd_trans h (Nat.lcm_dvd_mul a b)
        exact Or.inr (hcop.dvd_of_dvd_mul_left hm)
  · rintro (h | h)
    · exact Nat.dvd_trans h (Nat.dvd_lcm_left ..)
    · exact Nat.dvd_trans h (Nat.dvd_lcm_right ..)

theorem prime_pow_dvd_rangeLcm_iff {p X k : Nat} (hp : IsPrime p)
    (hX : 0 < X) : p^k ∣ rangeLcm X ↔ p^k ≤ X := by
  have hpPos : 0 < p := by have := hp.1; omega
  have hpPow : 0 < p^k := Nat.pow_pos hpPos
  refine ⟨?_, dvd_rangeLcm hpPow⟩
  intro h
  induction X with
  | zero => omega
  | succ X ih =>
    change p^k ∣ Nat.lcm (rangeLcm X) (X + 1) at h
    rcases (prime_pow_dvd_lcm_iff hp k _ _).mp h with h | h
    · cases X with
      | zero =>
        change p^k ∣ 1 at h
        exact Nat.le_of_dvd (by decide) h
      | succ X =>
        have hle := ih (Nat.succ_pos X) h
        omega
    · exact Nat.le_of_dvd (Nat.succ_pos X) h

/-- Exact profile of every prime and every exponent, not just the squareful ones. -/
theorem prime_pow_dvd_capRow_iff {p X n k : Nat} (hp : IsPrime p)
    (hX : 0 < X) : p^k ∣ capRow X n ↔ p^k ∣ n ∧ p^k ≤ X := by
  refine ⟨fun h => ⟨Nat.dvd_trans h (capRow_dvd X n), ?_⟩,
    fun h => Nat.dvd_gcd h.1 ((prime_pow_dvd_rangeLcm_iff hp hX).2 h.2)⟩
  exact (prime_pow_dvd_rangeLcm_iff hp hX).1 (Nat.dvd_trans h (Nat.gcd_dvd_right ..))

theorem capRow_short_counts (xs : List α) (a : α → Nat) {X d : Nat}
    (hd : 0 < d) (hX : d ≤ X) :
    divisorCount xs (fun i => capRow X (a i)) d = divisorCount xs a d := by
  simp only [divisorCount]
  apply tally_congr_on_list
  intro i hi
  simp only [decide_eq_decide]
  exact dvd_capRow_iff hd hX

theorem capRow_all_counts (xs : List α) (a : α → Nat) (X d : Nat) :
    divisorCount xs (fun i => capRow X (a i)) d ≤ divisorCount xs a d := by
  simp only [divisorCount]
  have h := tally_split (xs := xs)
    (p := fun i => decide (d ∣ capRow X (a i))) (q := fun i => decide (d ∣ a i))
    (fun i _ h => decide_eq_true (Nat.dvd_trans (of_decide_eq_true h) (capRow_dvd X (a i))))
  omega

#print axioms rangeLcm_pos
#print axioms capRow_pos
#print axioms dvd_capRow_iff
#print axioms prime_pow_dvd_lcm_iff
#print axioms prime_pow_dvd_rangeLcm_iff
#print axioms prime_pow_dvd_capRow_iff
#print axioms capRow_short_counts
#print axioms capRow_all_counts

end GreavesFinite
