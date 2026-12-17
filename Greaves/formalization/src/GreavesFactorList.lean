import GreavesFinite

namespace GreavesFinite

/-- Brute-force boolean test used solely for a finite enumeration. -/
def primeTest (n : Nat) : Bool :=
  decide (1 < n) && (List.range (n + 1)).all
    (fun d => !decide (d ∣ n) || decide (d = 1 ∨ d = n))

theorem primeTest_eq_true_iff (n : Nat) : primeTest n = true ↔ IsPrime n := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, IsPrime]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    intro d hd
    have hd' := Nat.le_of_dvd (by omega : 0 < n) hd
    rcases h d (by omega) with hbad | hgood
    · exact False.elim (hbad hd)
    · exact hgood
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    intro d _
    by_cases hd : d ∣ n
    · exact Or.inr (h d hd)
    · exact Or.inl hd

/-- Exact finite prime support for a positive row. -/
def primeDivisorList (n : Nat) : List Nat :=
  (List.range (n + 1)).filter (fun p => primeTest p && decide (p ∣ n))

theorem primeDivisorList_nodup (n : Nat) : (primeDivisorList n).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

theorem mem_primeDivisorList_iff {n p : Nat} (hn : 0 < n) :
    p ∈ primeDivisorList n ↔ IsPrime p ∧ p ∣ n := by
  simp only [primeDivisorList, List.mem_filter, List.mem_range, Bool.and_eq_true,
    primeTest_eq_true_iff, decide_eq_true_eq]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hp := Nat.le_of_dvd hn h.2
  omega

/-- The cardinality of the distinct prime support, `ω(n)` for positive `n`. -/
def distinctPrimeCount (n : Nat) : Nat := (primeDivisorList n).length

theorem distinctPrimeCount_eq_of_list {n : Nat} (hn : 0 < n) {ps : List Nat}
    (hnd : ps.Nodup) (hs : ∀ p, p ∈ ps ↔ IsPrime p ∧ p ∣ n) :
    ps.length = distinctPrimeCount n := by
  have hf : ps ⊆ primeDivisorList n := by
    intro p hp
    exact (mem_primeDivisorList_iff hn).2 ((hs p).1 hp)
  have hb : primeDivisorList n ⊆ ps := by
    intro p hp
    exact (hs p).2 ((mem_primeDivisorList_iff hn).1 hp)
  exact Nat.le_antisymm (hnd.length_le_of_subset hf)
    ((primeDivisorList_nodup n).length_le_of_subset hb)

theorem manyPrimeFactors_iff_distinctPrimeCount {n R : Nat} (hn : 0 < n) :
    ManyPrimeFactors R n ↔ R < distinctPrimeCount n := by
  constructor
  · rintro ⟨ps, hnd, hlen, hps⟩
    have hs : ps ⊆ primeDivisorList n := by
      intro p hp
      exact (mem_primeDivisorList_iff hn).2 (hps p hp)
    exact Nat.lt_of_lt_of_le hlen (hnd.length_le_of_subset hs)
  · intro h
    exact ⟨primeDivisorList n, primeDivisorList_nodup n, h,
      fun p hp => (mem_primeDivisorList_iff hn).1 hp⟩

#print axioms primeTest_eq_true_iff
#print axioms primeDivisorList_nodup
#print axioms mem_primeDivisorList_iff
#print axioms distinctPrimeCount_eq_of_list
#print axioms manyPrimeFactors_iff_distinctPrimeCount

end GreavesFinite
