import GreavesFinite
import GreavesBridge

/-!
# Interface between Std-only R03 and the Mathlib statement of R37

None of the R03 assembly hypotheses is discharged by this interface.
It transfers only the meanings of positive natural primality, distinct
prime count, row divisibility count, and discrepancy to finite sets.
-/

namespace GreavesBridge

theorem prime_iff_R03 (p : ℕ) : p.Prime ↔ GreavesFinite.IsPrime p := by
  change p.Prime ↔ 1 < p ∧ _
  rw [Nat.prime_def]
  rfl

theorem manyPrimeFactors_R03_iff {R n : ℕ} (hn : n ≠ 0) :
    GreavesFinite.ManyPrimeFactors R n ↔ R < omega n := by
  constructor
  · rintro ⟨ps, hp, hR, hd⟩
    have hsubset : ps.toFinset ⊆ n.primeFactors := by
      intro p hp'
      have hm := hd p (List.mem_toFinset.mp hp')
      exact (prime_iff_R03 p).mpr hm.1 |>.mem_primeFactors hm.2 hn
    exact hR.trans_le <| (ps.toFinset_card_of_nodup hp).symm.le.trans <|
      Finset.card_le_card hsubset
  · intro h
    refine ⟨n.primeFactors.toList, n.primeFactors.nodup_toList, ?_, ?_⟩
    · simpa [omega] using h
    · intro p hp
      obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_toList.mp hp)
      exact ⟨(prime_iff_R03 p).mp hprime, hd⟩

theorem tally_eq_countP {α : Type*} (p : α → Bool) (xs : List α) :
    GreavesFinite.tally p xs = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    rw [GreavesFinite.tally, List.countP_cons, ih, Nat.add_comm]

theorem R03_divisorCount_eq_multiples {α : Type*}
    (xs : List α) (b : α → ℕ) (d : ℕ) (h : (xs.map b).Nodup) :
    GreavesFinite.divisorCount xs b d = multiples (xs.map b).toFinset d := by
  rw [multiples, h.card_eq_countP, List.countP_map, GreavesFinite.divisorCount,
    tally_eq_countP]
  rfl

theorem R03_discrepancy_iff {X d n C : ℕ} (hd : 0 < d) :
    GreavesFinite.discrepancy X d n C ↔
      |(n : ℝ) - (X : ℝ) / (d : ℝ)| ≤ (C : ℝ) := by
  have hdp : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  unfold GreavesFinite.discrepancy
  rw [abs_le]
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₁' : (d : ℝ) * (n : ℝ) ≤ (X : ℝ) + (d : ℝ) * (C : ℝ) :=
      by exact_mod_cast h₁
    have h₂' : (X : ℝ) ≤ (d : ℝ) * (n : ℝ) + (d : ℝ) * (C : ℝ) :=
      by exact_mod_cast h₂
    have h₁'' : (n : ℝ) - (C : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
      apply (le_div_iff₀ hdp).mpr
      linarith only [h₁']
    have h₂'' : (X : ℝ) / (d : ℝ) ≤ (n : ℝ) + (C : ℝ) := by
      apply (div_le_iff₀ hdp).mpr
      linarith only [h₂']
    constructor <;> linarith
  · rintro ⟨h₂, h₁⟩
    have h₁' := (le_div_iff₀ hdp).mp (show (n : ℝ) - C ≤ (X : ℝ) / d by linarith)
    have h₂' := (div_le_iff₀ hdp).mp (show (X : ℝ) / d ≤ (n : ℝ) + C by linarith)
    constructor
    · exact_mod_cast (show (d : ℝ) * n ≤ (X : ℝ) + (d : ℝ) * C by linarith only [h₁'])
    · exact_mod_cast (show (X : ℝ) ≤ (d : ℝ) * n + (d : ℝ) * C by linarith only [h₂'])

/-- Neither edge of the real half-interval is weakened on taking its
nonnegative integral upper endpoint: the lower comparison remains strict. -/
theorem floor_half_interval_iff {L : ℝ} {b : ℕ} (hL : 0 ≤ L) :
    Nat.floor L < 2 * b ∧ b ≤ Nat.floor L ↔ L / 2 < (b : ℝ) ∧ (b : ℝ) ≤ L := by
  rw [Nat.floor_lt hL, Nat.le_floor_iff hL, Nat.cast_mul]
  push_cast
  rw [mul_comm]
  exact and_congr_left' ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).symm)

/-- Direct consequence of R03, interpreting its output as an actual finite
set with real size bound. This is still a deterministic conditional lemma. -/
theorem R03_assembly_as_finset {α : Type*}
    (xs : List α) (a : α → ℕ) (old fresh : α → List ℕ)
    (Y X C R : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hn : xs.Nodup)
    (hcard : xs.length = X)
    (hOld : ∀ i ∈ xs, (old i).Nodup ∧
      ∀ p ∈ old i, GreavesFinite.IsPrime p ∧ p ∣ a i)
    (hSupport : ∀ i ∈ xs, ∀ p : ℕ, GreavesFinite.IsPrime p → p ∣ a i → p ≤ X)
    (hFresh : ∀ i ∈ xs, (fresh i).Nodup ∧
      (fresh i).length = max 2 (R + 1 - (old i).length) ∧
      ∀ p ∈ fresh i, GreavesFinite.IsPrime p ∧ X < p)
    (hDis : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ p ∈ fresh i, p ∉ fresh j)
    (hSize : ∀ i ∈ xs, L / 2 < ((a i * GreavesFinite.natProduct (fresh i) : ℕ) : ℝ) ∧
      ((a i * GreavesFinite.natProduct (fresh i) : ℕ) : ℝ) ≤ L)
    (hShort : ∀ d : ℕ, 0 < d → d ≤ X →
      ∃ e : ℕ, e ≤ 1 ∧ GreavesFinite.divisorCount xs a d = (Y + X) / d - Y / d + e)
    (hLong : ∀ d : ℕ, X < d → GreavesFinite.divisorCount xs a d ≤ C) :
    ∃ A : Finset ℕ, A.card = X ∧ UniformDiscrepancy (max 2 (C + 1) : ℕ) X A ∧
      (∀ a ∈ A, 0 < a ∧ L / 2 < (a : ℝ) ∧ (a : ℝ) ≤ L ∧ R < omega a) ∧
      (∀ d : ℕ, 0 < d → d ≤ X →
        ∃ e : ℕ, e ≤ 1 ∧ multiples A d = (Y + X) / d - Y / d + e) := by
  have hSizeNat := fun i hi => (floor_half_interval_iff hL).mpr (hSize i hi)
  obtain ⟨b, hlen, hinj, hb, hs, ha⟩ :=
    GreavesFinite.final_assembly_prime_lists xs a old fresh
      Y X C R (Nat.floor L) hn hcard hOld hSupport hFresh hDis hSizeNat hShort hLong
  have hnodup : (xs.map b).Nodup := hn.map_on hinj
  refine ⟨(xs.map b).toFinset, by rw [List.toFinset_card_of_nodup hnodup, List.length_map, hlen],
    ?_, ?_, ?_⟩
  · intro d hd
    rw [← R03_divisorCount_eq_multiples xs b d hnodup]
    exact (R03_discrepancy_iff hd).mp (ha d hd)
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    rcases hb i hi with ⟨hlo, hhi, hpf⟩
    have hpos : 0 < b i := by omega
    have hinter := (floor_half_interval_iff hL).mp ⟨hlo, hhi⟩
    exact ⟨hpos, hinter.1, hinter.2, (manyPrimeFactors_R03_iff hpos.ne').mp hpf⟩
  · intro d hd hdX
    rw [← R03_divisorCount_eq_multiples xs b d hnodup]
    exact hs d hd hdX

#print axioms prime_iff_R03
#print axioms manyPrimeFactors_R03_iff
#print axioms R03_divisorCount_eq_multiples
#print axioms R03_discrepancy_iff
#print axioms floor_half_interval_iff
#print axioms R03_assembly_as_finset

/-- Adapter for assembly results supplied directly as a list of distinct
positive integers, with an explicit list of affected short moduli. -/
theorem R03_list_data_as_finset
    (ys ms : List ℕ) (Y X T U R C N : ℕ) (e : ℕ → ℕ)
    (hys : ys.Nodup) (hcard : ys.length = X)
    (hrows : ∀ n ∈ ys, U < 2 * n ∧ n ≤ U ∧ GreavesFinite.ManyPrimeFactors R n ∧
      ∀ p k : ℕ, GreavesFinite.IsPrime p → 2 ≤ k → p^k ∣ n → p^k ≤ X)
    (hdiscrepancy : ∀ d : ℕ, 0 < d → GreavesFinite.discrepancy X d (GreavesFinite.divisorCount ys id d) C)
    (hshort : ∀ d : ℕ, 0 < d → d ≤ X → e d ≤ 1 ∧ (d ≤ T → e d = 0) ∧
        GreavesFinite.divisorCount ys id d = (Y+X)/d - Y/d + e d)
    (hms : ms.Nodup) (hmscard : ms.length ≤ N * (X/(T+1)))
    (hmsmem : ∀ d : ℕ, d ∈ ms ↔ 0 < d ∧ d ≤ X ∧ e d ≠ 0) :
    ∃ A : Finset ℕ, A.card = X ∧ UniformDiscrepancy (C : ℝ) (X : ℝ) A ∧
      (∀ a ∈ A, 0 < a ∧ U < 2 * a ∧ a ≤ U ∧ R < omega a ∧
        ∀ p j : ℕ, p.Prime → 2 ≤ j → p^j ∣ a → p^j ≤ X) ∧
      (∀ d : ℕ, 0 < d → d ≤ X → e d ≤ 1 ∧ (d ≤ T → e d = 0) ∧
          multiples A d = (Y + X) / d - Y / d + e d) ∧
      ((Finset.Icc 1 X).filter (fun d => e d ≠ 0)).card ≤ N * (X/(T+1)) := by
  have hcount (d : ℕ) : GreavesFinite.divisorCount ys id d = multiples ys.toFinset d := by
    simpa using R03_divisorCount_eq_multiples ys id d (by simpa using hys)
  refine ⟨ys.toFinset, (ys.toFinset_card_of_nodup hys).trans hcard, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [← hcount]
    exact (R03_discrepancy_iff hd).mp (hdiscrepancy d hd)
  · intro a ha
    obtain ⟨hlo, hhi, hmany, hpows⟩ := hrows a (List.mem_toFinset.mp ha)
    have hpos : 0 < a := by omega
    exact ⟨hpos, hlo, hhi, (manyPrimeFactors_R03_iff hpos.ne').mp hmany,
      fun p j hp hj hd => hpows p j ((prime_iff_R03 p).mp hp) hj hd⟩
  · intro d hd hdX
    rw [← hcount]
    exact hshort d hd hdX
  · have heq : (Finset.Icc 1 X).filter (fun d => e d ≠ 0) = ms.toFinset := by
      ext d
      rw [List.mem_toFinset, hmsmem, Finset.mem_filter, Finset.mem_Icc]
      omega
    rwa [heq, List.toFinset_card_of_nodup hms]

/-- Taking T = floor(X^(1−κ)), the explicit divisor union bound
N * floor(X/(T+1)) produces the claimed X^(1−4κ) sparse support
as soon as N ≤ K * X^(1−5κ). No divisor-asymptotic estimate is used. -/
theorem sparse_from_repair_label_bound {κ K : ℝ} {X N Q : ℕ} (hX : 0 < X)
    (hN : (N : ℝ) ≤ K * (X : ℝ)^(1 - 5 * κ))
    (hQ : Q ≤ N * (X / (Nat.floor ((X : ℝ)^(1 - κ)) + 1))) :
    (Q : ℝ) ≤ K * (X : ℝ)^(1 - 4 * κ) := by
  let T : ℕ := Nat.floor ((X : ℝ)^(1 - κ))
  have hx : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr hX
  have hdiv : (↑(X / (T+1)) : ℝ) ≤ (X : ℝ)^κ := by
    have hT : (X : ℝ)^(1 - κ) < ((T+1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    calc
      (↑(X / (T+1)) : ℝ) ≤ (X : ℝ) / ((T+1 : ℕ) : ℝ) := Nat.cast_div_le
      _ ≤ (X : ℝ) / (X : ℝ)^(1-κ) := by
        exact div_le_div_of_nonneg_left hx.le (Real.rpow_pos_of_pos hx _) hT.le
      _ = (X : ℝ)^κ := by
        have h := (Real.rpow_sub hx (1 : ℝ) (1 - κ)).symm
        simp only [Real.rpow_one] at h
        rw [h, show 1 - (1 - κ) = κ by ring]
  have hQcast : (Q : ℝ) ≤ (N : ℝ) * (↑(X / (T+1)) : ℝ) := by
    exact_mod_cast hQ
  calc
    (Q : ℝ) ≤ (N : ℝ) * (↑(X / (T+1)) : ℝ) := hQcast
    _ ≤ (N : ℝ) * (X : ℝ)^κ := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
    _ ≤ K * (X : ℝ)^(1-5*κ) * (X : ℝ)^κ :=
      mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hx.le _)
    _ = K * (X : ℝ)^(1-4*κ) := by
      rw [mul_assoc, ← Real.rpow_add hx]
      congr 2; ring

#print axioms R03_list_data_as_finset
#print axioms sparse_from_repair_label_bound

end GreavesBridge
