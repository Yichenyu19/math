import Std

/-!
Partial formalization of the finite counting step in Integer R37, end.tex.
This module does NOT establish the finite-packet law or construct the rows.
The hypotheses about fresh prime labels and size are explicit.
-/
namespace GreavesFinite

def tally (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + tally p xs

theorem tally_zero {p : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = false) : tally p xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, p y = false := by
      intro y hy
      exact h y (by simp [hy])
    simp [tally, hx, ih ht]

theorem tally_le_one {p : α → Bool} {xs : List α}
    (hn : xs.Nodup)
    (hu : ∀ x ∈ xs, ∀ y ∈ xs, p x = true → p y = true → x = y) :
    tally p xs ≤ 1 := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have hnx : x ∉ xs := (List.nodup_cons.mp hn).1
    have hnt : xs.Nodup := (List.nodup_cons.mp hn).2
    have hut : ∀ a ∈ xs, ∀ b ∈ xs, p a = true → p b = true → a = b := by
      intro a ha b hb hap hbp
      exact hu a (by simp [ha]) b (by simp [hb]) hap hbp
    cases hx : p x with
    | false => simpa [tally, hx] using ih hnt hut
    | true =>
      have ht : ∀ y ∈ xs, p y = false := by
        intro y hy
        cases hy' : p y with
        | false => rfl
        | true =>
          have he : x = y := hu x (by simp) y (by simp [hy]) hx hy'
          exact False.elim (hnx (he ▸ hy))
      simp [tally, hx, tally_zero ht]

theorem tally_split {p q : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = true → q x = true) :
    tally q xs = tally p xs + tally (fun x => q x && !p x) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht : ∀ y ∈ xs, p y = true → q y = true := by
      intro y hy hp
      exact h y (by simp [hy]) hp
    have hrec := ih ht
    cases hp : p x <;> cases hq : q x
    · simp [tally, hp, hq, hrec]
    · simp [tally, hp, hq, hrec]; omega
    · have hf := h x (by simp) hp
      rw [hq] at hf
      contradiction
    · simp [tally, hp, hq, hrec, Nat.add_assoc]

theorem tally_padding_bound {p q : α → Bool} {xs : List α}
    (hn : xs.Nodup)
    (h : ∀ x ∈ xs, p x = true → q x = true)
    (hu : ∀ x ∈ xs, ∀ y ∈ xs,
      (q x && !p x) = true → (q y && !p y) = true → x = y) :
    tally p xs ≤ tally q xs ∧ tally q xs ≤ tally p xs + 1 := by
  have hs := tally_split h
  have hle := tally_le_one hn hu
  omega

def divisorCount (xs : List α) (a : α → Nat) (d : Nat) : Nat :=
  tally (fun i => decide (d ∣ a i)) xs

/-- No old divisor is lost and a given divisor newly occurs on at most one row.
    This is a conditional finite step, not the main existence theorem. -/
theorem padding_all_moduli (xs : List α) (a b : α → Nat)
    (hn : xs.Nodup)
    (hm : ∀ i ∈ xs, a i ∣ b i)
    (hu : ∀ d : Nat, ∀ i ∈ xs, ∀ j ∈ xs,
      d ∣ b i → ¬ d ∣ a i → d ∣ b j → ¬ d ∣ a j → i = j) :
    ∀ d : Nat, divisorCount xs a d ≤ divisorCount xs b d ∧
      divisorCount xs b d ≤ divisorCount xs a d + 1 := by
  intro d
  unfold divisorCount
  apply tally_padding_bound hn
  · intro i hi hp
    have hdi : d ∣ a i := of_decide_eq_true hp
    exact decide_eq_true (Nat.dvd_trans hdi (hm i hi))
  · intro i hi j hj hp hq
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hp hq
    exact hu d i hi j hj hp.1 hp.2 hq.1 hq.2

/-- Cross-multiplied exact rational numerator at epsilon = 1/10000.
    The common denominator is 324 * 10000^3. -/
theorem one_mark_numerator :
    (4999 : Nat) * 4999 - 162 * 10000 = 23370001 := by decide

theorem one_mark_strict : (162 : Nat) * 10000 < 4999 * 4999 := by decide

#print axioms padding_all_moduli
#print axioms one_mark_numerator
#print axioms one_mark_strict
end GreavesFinite


namespace GreavesFinite

/-- A divisor of a number coprime to c is itself coprime to c. -/
theorem coprime_of_right_multiple {d c b : Nat}
    (hd : d ∣ b) (hc : Nat.Coprime c b) : Nat.Coprime d c := by
  change Nat.gcd d c = 1
  apply Nat.gcd_eq_one_iff.mpr
  intro e hed hec
  exact Nat.gcd_eq_one_iff.mp hc e hec (Nat.dvd_trans hed hd)

/-- Fresh padding factors on different rows are coprime to the other
    padded rows. This proves the previous uniqueness hypothesis. -/
theorem fresh_padding_unique (xs : List α) (a c : α → Nat)
    (hf : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → Nat.Coprime (c i) (a j * c j)) :
    ∀ d : Nat, ∀ i ∈ xs, ∀ j ∈ xs,
      d ∣ a i * c i → ¬ d ∣ a i →
      d ∣ a j * c j → ¬ d ∣ a j → i = j := by
  intro d i hi j hj hdi hni hdj _
  classical
  by_cases he : i = j
  · exact he
  · exact False.elim (hni (Nat.Coprime.dvd_of_dvd_mul_right
      (coprime_of_right_multiple hdj (hf i hi j hj he)) hdi))

/-- The final padding adds at most one to every divisor count,
    including nonsquarefree and arbitrarily large moduli. -/
theorem fresh_padding_all_moduli (xs : List α) (a c : α → Nat)
    (hn : xs.Nodup)
    (hf : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → Nat.Coprime (c i) (a j * c j)) :
    ∀ d : Nat, divisorCount xs a d ≤ divisorCount xs (fun i => a i * c i) d ∧
      divisorCount xs (fun i => a i * c i) d ≤ divisorCount xs a d + 1 := by
  exact padding_all_moduli xs a (fun i => a i * c i) hn
    (fun i _ => Nat.dvd_mul_right (a i) (c i))
    (fresh_padding_unique xs a c hf)

/-- Fresh padding with a nontrivial factor on each row yields
    pairwise distinct output values, even for repeated old values. -/
theorem fresh_padding_injective (xs : List α) (a c : α → Nat)
    (hc : ∀ i ∈ xs, 1 < c i)
    (hf : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → Nat.Coprime (c i) (a j * c j)) :
    ∀ i ∈ xs, ∀ j ∈ xs, a i * c i = a j * c j → i = j := by
  intro i hi j hj he
  classical
  by_cases hne : i = j
  · exact hne
  · have hd : c i ∣ a j * c j := he ▸ Nat.dvd_mul_left (c i) (a i)
    have h1 : c i = 1 :=
      Nat.gcd_eq_one_iff.mp (hf i hi j hj hne) (c i) (Nat.dvd_refl _) hd
    have hgt := hc i hi
    omega

/-- If every nontrivial divisor of the padding factor exceeds X,
    a modulus at most X has the same divisibility before and after. -/
theorem short_divisor_iff (X a c d : Nat) (hd : 0 < d) (hdX : d ≤ X)
    (hc : ∀ e : Nat, e ∣ c → 1 < e → X < e) :
    d ∣ a * c ↔ d ∣ a := by
  constructor
  · intro h
    have hcop : Nat.Coprime d c := by
      change Nat.gcd d c = 1
      apply Nat.gcd_eq_one_iff.mpr
      intro e hed hec
      have he : e ≤ d := Nat.le_of_dvd hd hed
      have hep : 0 < e := by
        rcases hed with ⟨k, hk⟩
        by_cases hz : e = 0
        · simp [hz] at hk
          omega
        · omega
      by_cases hne : e = 1
      · exact hne
      · have hgt : 1 < e := by omega
        have hlt := hc e hec hgt
        omega
    exact Nat.Coprime.dvd_of_dvd_mul_right hcop h
  · intro h
    exact Nat.dvd_trans h (Nat.dvd_mul_right a c)

theorem tally_congr_on_list {p q : α → Bool} {xs : List α}
    (h : ∀ i ∈ xs, p i = q i) : tally p xs = tally q xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have hi := h i (by simp)
    have ht : ∀ j ∈ xs, p j = q j := by
      intro j hj
      exact h j (by simp [hj])
    simp [tally, hi, ih ht]

theorem fresh_padding_short_counts (xs : List α) (a c : α → Nat)
    (X d : Nat) (hd : 0 < d) (hdX : d ≤ X)
    (hc : ∀ i ∈ xs, ∀ e : Nat, e ∣ c i → 1 < e → X < e) :
    divisorCount xs (fun i => a i * c i) d = divisorCount xs a d := by
  unfold divisorCount
  apply tally_congr_on_list
  intro i hi
  exact Bool.eq_iff_iff.mpr (by simpa using short_divisor_iff X (a i) (c i) d hd hdX (hc i hi))

/-- Cross-multiplied version of |C_d-X/d| ≤ C, for positive d. -/
def discrepancy (X d n C : Nat) : Prop :=
  d * n ≤ X + d * C ∧ X ≤ d * n + d * C

/-- A translated interval has discrepancy at most one. -/
theorem interval_discrepancy (Y X d : Nat) (hd : 0 < d) :
    discrepancy X d ((Y + X) / d - Y / d) 1 := by
  unfold discrepancy
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have h1 := Nat.div_add_mod (Y + X) d
  have h2 := Nat.div_add_mod Y d
  have h3 := Nat.mod_lt (Y + X) hd
  have h4 := Nat.mod_lt Y hd
  omega

/-- Increasing a count by at most one increases discrepancy by at most one. -/
theorem discrepancy_add_one {X d n m C : Nat}
    (h : discrepancy X d n C) (hlo : n ≤ m) (hhi : m ≤ n + 1) :
    discrepancy X d m (C + 1) := by
  unfold discrepancy at *
  rcases h with ⟨h1,h2⟩
  have h3 := Nat.mul_le_mul_left d hlo
  have h4 := Nat.mul_le_mul_left d hhi
  rw [Nat.mul_add, Nat.mul_one] at h4
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- Final discrepancy bound for all positive d, from the pre-padding
    row bound and the proven fresh-factor counting lemma. -/
theorem fresh_padding_discrepancy (xs : List α) (a c : α → Nat)
    (X C : Nat) (hn : xs.Nodup)
    (hf : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → Nat.Coprime (c i) (a j * c j))
    (hbase : ∀ d : Nat, 0 < d → discrepancy X d (divisorCount xs a d) C) :
    ∀ d : Nat, 0 < d → discrepancy X d (divisorCount xs (fun i => a i * c i) d) (C + 1) := by
  intro d hd
  have hb := fresh_padding_all_moduli xs a c hn hf d
  exact discrepancy_add_one (hbase d hd) hb.1 hb.2

#print axioms fresh_padding_unique
#print axioms fresh_padding_all_moduli
#print axioms fresh_padding_injective
#print axioms fresh_padding_short_counts
#print axioms interval_discrepancy
#print axioms fresh_padding_discrepancy
end GreavesFinite


namespace GreavesFinite

theorem discrepancy_weaken {X d n C K : Nat}
    (h : discrepancy X d n C) (hCK : C ≤ K) : discrepancy X d n K := by
  unfold discrepancy at *
  have hm := Nat.mul_le_mul_left d hCK
  omega

/-- For d>X, a count bounded by C gives discrepancy bounded by max(C,1). -/
theorem large_modulus_discrepancy {X d n C : Nat}
    (hd : X < d) (hn : n ≤ C) :
    discrepancy X d n (max C 1) := by
  unfold discrepancy
  have hm := Nat.mul_le_mul_left d (Nat.le_trans hn (Nat.le_max_left C 1))
  have h1 := Nat.mul_le_mul_left d (Nat.le_max_right C 1)
  rw [Nat.mul_one] at h1
  omega

/-- A translated interval count with an additive error e in {0,1}
    has discrepancy at most two. -/
theorem interval_modified_discrepancy (Y X d e : Nat)
    (hd : 0 < d) (he : e ≤ 1) :
    discrepancy X d (((Y + X) / d - Y / d) + e) 2 := by
  have h := interval_discrepancy Y X d hd
  exact discrepancy_add_one h (by omega) (by omega)

/-- R37 final deterministic assembly. The short-count reconstruction,
    large-modulus bound, and fresh-factor existence remain hypotheses.
    No assumption of the desired final discrepancy or injectivity is made. -/
theorem final_assembly (xs : List α) (a c : α → Nat) (Y X C : Nat)
    (hn : xs.Nodup)
    (hf : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → Nat.Coprime (c i) (a j * c j))
    (hc : ∀ i ∈ xs, 1 < c i)
    (hlarge : ∀ i ∈ xs, ∀ e : Nat, e ∣ c i → 1 < e → X < e)
    (hshort : ∀ d : Nat, 0 < d → d ≤ X →
      ∃ e : Nat, e ≤ 1 ∧ divisorCount xs a d = (Y + X) / d - Y / d + e)
    (hlong : ∀ d : Nat, X < d → divisorCount xs a d ≤ C) :
    (∀ i ∈ xs, ∀ j ∈ xs, a i * c i = a j * c j → i = j) ∧
    (∀ d : Nat, 0 < d → d ≤ X →
      ∃ e : Nat, e ≤ 1 ∧
        divisorCount xs (fun i => a i * c i) d = (Y + X) / d - Y / d + e) ∧
    (∀ d : Nat, 0 < d →
      discrepancy X d (divisorCount xs (fun i => a i * c i) d)
        (max 2 (C + 1))) := by
  refine ⟨fresh_padding_injective xs a c hc hf, ?_, ?_⟩
  · intro d hd hdX
    rw [fresh_padding_short_counts xs a c X d hd hdX hlarge]
    exact hshort d hd hdX
  · intro d hd
    by_cases hdX : d ≤ X
    · rw [fresh_padding_short_counts xs a c X d hd hdX hlarge]
      obtain ⟨e, he, heq⟩ := hshort d hd hdX
      rw [heq]
      exact discrepancy_weaken (interval_modified_discrepancy Y X d e hd he)
        (Nat.le_max_left 2 (C + 1))
    · have hXd : X < d := by omega
      have hcount := (fresh_padding_all_moduli xs a c hn hf d).2
      have hbound := hlong d hXd
      have hb : divisorCount xs (fun i => a i * c i) d ≤ C + 1 := by omega
      have h := large_modulus_discrepancy hXd hb
      have hm : max (C + 1) 1 ≤ max 2 (C + 1) := by omega
      exact discrepancy_weaken h hm

#print axioms final_assembly
end GreavesFinite


namespace GreavesFinite

/-- Elementary natural-number primality (no mathlib dependency). -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def natProduct : List Nat → Nat
  | [] => 1
  | p :: ps => p * natProduct ps

theorem coprime_symm {a b : Nat} (h : Nat.Coprime a b) :
    Nat.Coprime b a := by
  change Nat.gcd b a = 1
  rw [Nat.gcd_comm]
  exact h

theorem prime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p)
    (h : ¬ p ∣ a) : Nat.Coprime p a := by
  apply Nat.gcd_eq_one_iff.mpr
  intro d hdp hda
  rcases hp.2 d hdp with he | he
  · exact he
  · exact False.elim (h (he ▸ hda))

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p)
    (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr (Nat.Coprime.dvd_of_dvd_mul_left
      (prime_coprime_of_not_dvd hp ha) h)

theorem prime_dvd_prime {p q : Nat} (hp : IsPrime p) (hq : IsPrime q)
    (h : p ∣ q) : p = q := by
  rcases hq.2 p h with he | he
  · have hgt := hp.1
    omega
  · exact he

theorem mem_dvd_product {p : Nat} {ps : List Nat} (h : p ∈ ps) :
    p ∣ natProduct ps := by
  induction ps with
  | nil => simp at h
  | cons q qs ih =>
    simp only [List.mem_cons] at h
    rcases h with he | hm
    · subst q
      exact Nat.dvd_mul_right p (natProduct qs)
    · exact Nat.dvd_trans (ih hm) (Nat.dvd_mul_left (natProduct qs) q)

theorem prime_dvd_product_iff {p : Nat} {ps : List Nat}
    (hp : IsPrime p) (hps : ∀ q ∈ ps, IsPrime q) :
    p ∣ natProduct ps ↔ p ∈ ps := by
  constructor
  · induction ps with
    | nil =>
      intro hd
      have hle := Nat.le_of_dvd (by decide : 0 < 1) hd
      have hgt := hp.1
      omega
    | cons q qs ih =>
      intro hd
      have hq := hps q (by simp)
      have ht : ∀ x ∈ qs, IsPrime x := by
        intro x hx
        exact hps x (by simp [hx])
      rcases prime_dvd_mul hp hd with hq' | ht'
      · exact List.mem_cons.mpr (Or.inl (prime_dvd_prime hp hq hq'))
      · exact List.mem_cons.mpr (Or.inr (ih ht ht'))
  · exact mem_dvd_product

theorem coprime_product {a : Nat} {ps : List Nat}
    (h : ∀ p ∈ ps, Nat.Coprime a p) : Nat.Coprime a (natProduct ps) := by
  induction ps with
  | nil => simp [natProduct, Nat.Coprime]
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht : ∀ q ∈ ps, Nat.Coprime a q := by
      intro q hq
      exact h q (by simp [hq])
    exact hp.mul_right (ih ht)

theorem product_gt_one {ps : List Nat}
    (hn : ps ≠ []) (hp : ∀ p ∈ ps, 1 < p) : 1 < natProduct ps := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    have h1 := hp p (by simp)
    have htail : 1 ≤ natProduct ps := by
      by_cases he : ps = []
      · simp [he, natProduct]
      · have hh : ∀ q ∈ ps, 1 < q := by
          intro q hq
          exact hp q (by simp [hq])
        have h2 := ih he hh
        omega
    have hm := Nat.mul_le_mul_left p htail
    simp only [Nat.mul_one] at hm
    change 1 < p * natProduct ps
    omega

/-- Every nontrivial divisor of a product of primes > X exceeds X. -/
theorem product_large_divisors (X : Nat) (ps : List Nat)
    (hp : ∀ p ∈ ps, IsPrime p ∧ X < p) :
    ∀ e : Nat, e ∣ natProduct ps → 1 < e → X < e := by
  intro e he he1
  by_cases hX : X < e
  · exact hX
  · have hcop : Nat.Coprime e (natProduct ps) := by
      apply coprime_product
      intro p hm
      apply coprime_symm
      apply prime_coprime_of_not_dvd (hp p hm).1
      intro hpe
      have hle := Nat.le_of_dvd (by omega : 0 < e) hpe
      have hgt := (hp p hm).2
      omega
    have heq := Nat.gcd_eq_one_iff.mp hcop e (Nat.dvd_refl e) he
    omega

/-- Cross-row coprimality follows from actual disjoint prime lists
    and absence of those primes from every old row. -/
theorem prime_lists_cross_coprime (xs : List α) (a : α → Nat)
    (ps : α → List Nat)
    (hp : ∀ i ∈ xs, ∀ p ∈ ps i, IsPrime p)
    (ha : ∀ i ∈ xs, ∀ j ∈ xs, ∀ p ∈ ps i, ¬ p ∣ a j)
    (hdis : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ ps i, p ∉ ps j) :
    ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j →
      Nat.Coprime (natProduct (ps i)) (a j * natProduct (ps j)) := by
  intro i hi j hj hij
  apply coprime_symm
  apply coprime_product
  intro p hm
  apply coprime_symm
  apply prime_coprime_of_not_dvd (hp i hi p hm)
  intro hd
  rcases prime_dvd_mul (hp i hi p hm) hd with hd' | hd'
  · exact ha i hi j hj p hm hd'
  · exact hdis i hi j hj hij p hm
      ((prime_dvd_product_iff (hp i hi p hm) (hp j hj)).mp hd')

theorem nodup_append_disjoint {xs ys : List Nat}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hdis : ∀ p ∈ xs, p ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => simpa using hy
  | cons p ps ih =>
    have h1 := (List.nodup_cons.mp hx).1
    have h2 := (List.nodup_cons.mp hx).2
    have ht : ∀ q ∈ ps, q ∉ ys := by
      intro q hq
      exact hdis q (by simp [hq])
    apply List.nodup_cons.mpr
    refine ⟨?_, ih h2 ht⟩
    intro hm
    rcases List.mem_append.mp hm with hm | hm
    · exact h1 hm
    · exact hdis p (by simp) hm

/-- A list of R+1 distinct prime divisors witnesses more than R factors. -/
def ManyPrimeFactors (R n : Nat) : Prop :=
  ∃ ps : List Nat, ps.Nodup ∧ R < ps.length ∧
    ∀ p ∈ ps, IsPrime p ∧ p ∣ n

theorem padding_factor_count (R a : Nat) (old fresh : List Nat)
    (ho : old.Nodup) (hf : fresh.Nodup)
    (hop : ∀ p ∈ old, IsPrime p ∧ p ∣ a)
    (hfp : ∀ p ∈ fresh, IsPrime p ∧ ¬ p ∣ a)
    (hlen : R < old.length + fresh.length) :
    ManyPrimeFactors R (a * natProduct fresh) := by
  have hdis : ∀ p ∈ old, p ∉ fresh := by
    intro p hp hm
    exact (hfp p hm).2 (hop p hp).2
  refine ⟨old ++ fresh, nodup_append_disjoint ho hf hdis, ?_, ?_⟩
  · simpa using hlen
  · intro p hm
    rcases List.mem_append.mp hm with hm | hm
    · exact ⟨(hop p hm).1, Nat.dvd_trans (hop p hm).2
        (Nat.dvd_mul_right a (natProduct fresh))⟩
    · exact ⟨(hfp p hm).1, Nat.dvd_trans (mem_dvd_product hm)
        (Nat.dvd_mul_left (natProduct fresh) a)⟩

/-- R37 chooses j=max(2,R+1-omega). This guarantees enough new factors. -/
theorem padding_length_budget (R w : Nat) :
    R < w + max 2 (R + 1 - w) := by omega

#print axioms prime_lists_cross_coprime
#print axioms product_large_divisors
#print axioms padding_factor_count
#print axioms padding_length_budget
end GreavesFinite


namespace GreavesFinite

/-- End-stage R37 assembly from actual lists of distinct fresh primes,
    rather than from the abstract coprimality and divisor-count hypotheses.
    The analytic supply of primes in the desired intervals is not proved here. -/
theorem final_assembly_prime_lists
    (xs : List α) (a : α → Nat) (old fresh : α → List Nat)
    (Y X C R U : Nat)
    (hn : xs.Nodup)
    (hcard : xs.length = X)
    (hOld : ∀ i ∈ xs, (old i).Nodup ∧
      ∀ p ∈ old i, IsPrime p ∧ p ∣ a i)
    (hSupport : ∀ i ∈ xs, ∀ p : Nat, IsPrime p → p ∣ a i → p ≤ X)
    (hFresh : ∀ i ∈ xs, (fresh i).Nodup ∧
      (fresh i).length = max 2 (R + 1 - (old i).length) ∧
      ∀ p ∈ fresh i, IsPrime p ∧ X < p)
    (hDis : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ fresh i, p ∉ fresh j)
    (hSize : ∀ i ∈ xs, U < 2 * (a i * natProduct (fresh i)) ∧
      a i * natProduct (fresh i) ≤ U)
    (hShort : ∀ d : Nat, 0 < d → d ≤ X →
      ∃ e : Nat, e ≤ 1 ∧ divisorCount xs a d = (Y + X) / d - Y / d + e)
    (hLong : ∀ d : Nat, X < d → divisorCount xs a d ≤ C) :
    ∃ b : α → Nat, xs.length = X ∧
      (∀ i ∈ xs, ∀ j ∈ xs, b i = b j → i = j) ∧
      (∀ i ∈ xs, U < 2 * b i ∧ b i ≤ U ∧ ManyPrimeFactors R (b i)) ∧
      (∀ d : Nat, 0 < d → d ≤ X →
        ∃ e : Nat, e ≤ 1 ∧ divisorCount xs b d = (Y + X) / d - Y / d + e) ∧
      (∀ d : Nat, 0 < d → discrepancy X d (divisorCount xs b d) (max 2 (C + 1))) := by
  have hp : ∀ i ∈ xs, ∀ p ∈ fresh i, IsPrime p := by
    intro i hi p hp
    exact ((hFresh i hi).2.2 p hp).1
  have ha : ∀ i ∈ xs, ∀ j ∈ xs, ∀ p ∈ fresh i, ¬ p ∣ a j := by
    intro i hi j hj p hm hd
    have hle := hSupport j hj p (hp i hi p hm) hd
    have hgt := ((hFresh i hi).2.2 p hm).2
    omega
  have hf := prime_lists_cross_coprime xs a fresh hp ha hDis
  have hc : ∀ i ∈ xs, 1 < natProduct (fresh i) := by
    intro i hi
    apply product_gt_one
    · intro he
      have hlen := (hFresh i hi).2.1
      rw [he] at hlen
      simp only [List.length_nil] at hlen
      have h2 := Nat.le_max_left 2 (R + 1 - (old i).length)
      omega
    · intro p hm
      exact (hp i hi p hm).1
  have hlarge : ∀ i ∈ xs, ∀ e : Nat,
      e ∣ natProduct (fresh i) → 1 < e → X < e := by
    intro i hi
    exact product_large_divisors X (fresh i) (hFresh i hi).2.2
  obtain ⟨hinj, hshort, hall⟩ :=
    final_assembly xs a (fun i => natProduct (fresh i)) Y X C hn hf hc hlarge hShort hLong
  refine ⟨fun i => a i * natProduct (fresh i), hcard, hinj, ?_, hshort, hall⟩
  intro i hi
  refine ⟨(hSize i hi).1, (hSize i hi).2, ?_⟩
  apply padding_factor_count R (a i) (old i) (fresh i)
    (hOld i hi).1 (hFresh i hi).1 (hOld i hi).2
  · intro p hm
    exact ⟨hp i hi p hm, ha i hi i hi p hm⟩
  · rw [(hFresh i hi).2.1]
    exact padding_length_budget R (old i).length

#print axioms final_assembly_prime_lists
end GreavesFinite
