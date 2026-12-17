import GreavesMargin
import GreavesClassRaw
import GreavesRetainedExceptional

/-!
The original partition, the two original tests for exceptional rows,
and the numerical margin after capping. Nothing here assumes a numerical
margin or a cardinality bound for the retained subset.
-/

open GreavesFinite
namespace GreavesBridge

theorem good_cap_of_supported {X n : ℕ} {δ : ℝ} (hX : 1 < X) (hn : 0 < n)
    (hP : ∀ p : ℕ, IsPrime p → p ∣ n → p ≤ X)
    (hM : rowHeight X n + 1 + 2 * δ ≤ (omega n : ℝ)) :
    lacksMargin X δ n = false := by
  have hc := capRow_pos (X := X) hn
  have hf : (capRow X n).primeFactors = n.primeFactors := by
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
    constructor
    · exact fun h => ⟨h.1, dvd_trans h.2.1 (capRow_dvd X n), hn.ne'⟩
    · rintro ⟨hp, hd, _⟩
      exact ⟨hp, (dvd_capRow_iff hp.pos (hP p ((prime_iff_R03 _).mp hp) hd)).mpr hd, hc.ne'⟩
  have hb : rowHeight X (capRow X n) ≤ rowHeight X n := by
    apply rowHeight_le_of_le_rpow hX hc
    rw [rowHeight_cast_power hX hn]
    exact Nat.cast_le.mpr (Nat.le_of_dvd hn (capRow_dvd X n))
  simp only [lacksMargin, decide_eq_false_iff_not, not_lt, omega, hf]
  unfold omega at hM
  linarith

theorem small_label_nonnegative {u X : ℕ} (hu : 0 < u) (huX : u ≤ X) (hX : 1 < X) :
    rowHeight X u ≤ (omega u : ℝ) := by
  by_cases h : u = 1
  · subst u
    simp [rowHeight]
  have hhh : 1 < u := by omega
  obtain ⟨p, hp, hpd⟩ := interval_has_prime_divisor u hhh
  have hp'' := ((prime_iff_R03 p).mpr hp).mem_primeFactors hpd hu.ne'
  have ho : 1 ≤ omega u := Finset.card_pos.mpr ⟨p, hp''⟩
  have hh := (rowHeight_bounds (A := 1) hX hu (by simpa using huX)).2
  exact hh.trans (Nat.cast_le.mpr ho)

theorem rough_packet_with_label_margin {u m X t : ℕ} {δ : ℝ}
    (hX : 1 < X) (hu : 0 < u) (huX : u ≤ X)
    (hS : IntervalSmallPrimes t u) (hm : 0 < m)
    (hp : IntervalRoughPacket t X m)
    (hM : rowHeight X m + 1 + 2 * δ ≤ (omega m : ℝ)) :
    lacksMargin X δ (u*m) = false := by
  apply good_cap_of_supported hX (Nat.mul_pos hu hm)
  · intro p hpr hd
    rcases prime_dvd_mul hpr hd with hd | hd
    · exact (Nat.le_of_dvd hu hd).trans huX
    · exact (hp.1 p hpr hd).2
  have he : omega (u*m) = omega u + omega m := by
    rw [omega_eq_count (Nat.mul_pos hu hm), omega_eq_count hu, omega_eq_count hm]
    exact r05_cut_distinct_count hu hm hS (fun p hpr hd => (hp.1 p hpr hd).1)
  have hh : rowHeight X (u*m) = rowHeight X u + rowHeight X m := by
    simp only [rowHeight, Nat.cast_mul, Real.log_mul
      (Nat.cast_ne_zero.mpr hu.ne') (Nat.cast_ne_zero.mpr hm.ne'), add_div]
  rw [hh, he, Nat.cast_add]
  linarith [small_label_nonnegative hu huX hX]

theorem retained_lacksMargin_imp_exceptional {B T U X Y n : ℕ} {t δ : ℝ}
    (hX : 1 < X) (hU : 0 < U) (hBT : B ≤ T) (hUT : U ≤ T)
    (hTX : T ≤ X) (hT : (T : ℝ) ≤ (X : ℝ)^t) (hgap : t + δ ≤ 1/2)
    (hret : n ∈ r05Retained B T U X Y) (hbad : lacksMargin X δ n = true) :
    retainedExceptional X B U n = true := by
  obtain ⟨hi, hclass⟩ := r05_mem_bucket.mp hret
  have hn : 0 < n := Nat.zero_le Y |>.trans_lt ((translatedInterval_mem Y X n).mp hi).1
  rw [retainedExceptional_iff hU]
  by_contra h
  have hsq : R05NoSquares B X n := by
    intro p hp hB hX hp2
    exact h (.inl ⟨p, hp, hB, hX, by simpa [pow_two] using hp2⟩)
  have hsmall : R05SmallPowerBound B U n := by
    intro p hp hpB k hk
    exact le_of_not_gt (fun hg => h (.inr ⟨p, hp, hpB, k, hg, hk⟩))
  obtain ⟨p, q, hp, hq, hne, hpd, hqd, _, _, hpb, hqb⟩ :=
    r05_retained_good_two_primes hn hBT hUT hTX hclass hsq hsmall
  have hgood := retained_margin_of_two_primary_parts hX hn hTX hT hgap
    ((prime_iff_R03 _).mpr hp) ((prime_iff_R03 _).mpr hq) hne hpd hqd hpb hqb
  simp [hgood] at hbad

/-- Only the *interval* rough-square count remains in the result. -/
theorem retained_low_margin_count (X Y : ℕ) (α β τ δ : ℝ) (hX : 1 < X)
    (hβ : 0 < β) (hβα : 3 * β / 2 ≤ α) (hατ : α ≤ τ)
    (hδ : 0 < δ) (hgap : τ + δ ≤ 1/2)
    (hRough : (((translatedInterval Y X).filter
      (roughSquareExceptional ⌊(X : ℝ) ^ β⌋₊ X)).length : ℝ) ≤ (X : ℝ) ^ (1 - β / 2)) :
    let B := ⌊(X : ℝ)^β⌋₊
    let T := ⌊(X : ℝ)^τ⌋₊
    let U := ⌊(X : ℝ)^α⌋₊
    (((r05Retained B T U X Y).filter (lacksMargin X δ)).length : ℝ) ≤
      3 * (X : ℝ)^(1-β/2) := by
  intro B T U
  let retained := r05Retained B T U X Y
  have hx : (1:ℝ) ≤ X := by exact_mod_cast hX.le
  have hbt : B ≤ T := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx (by linarith : β ≤ τ))
  have hut : U ≤ T := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx hατ)
  have hu : 0 < U := Nat.floor_pos.mpr (Real.one_le_rpow hx (by linarith : 0 ≤ α))
  have ht : (T : ℝ) ≤ (X : ℝ)^τ := Nat.floor_le (by positivity)
  have htX : T ≤ X := Nat.cast_le (α := ℝ) |>.mp (ht.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hx (by linarith : τ ≤ 1)))
  have hnd : retained.Nodup := List.filter_sublist.nodup (translatedInterval_nodup Y X)
  have hsub : retained ⊆ translatedInterval Y X := List.filter_sublist.subset
  have hlow : retained.filter (lacksMargin X δ) ⊆ retained.filter (retainedExceptional X B U) := by
    intro n hn
    obtain ⟨hret, hbad⟩ := List.mem_filter.mp hn
    exact List.mem_filter.mpr ⟨hret, retained_lacksMargin_imp_exceptional
      hX hu hbt hut htX ht hgap hret hbad⟩
  have hh := (List.filter_sublist.nodup hnd).length_le_of_subset hlow
  exact (Nat.cast_le.mpr hh).trans (retained_exceptional_power_bound Y X α β
    (by omega) hβα (by linarith) retained hnd hsub hRough)

#print axioms good_cap_of_supported
#print axioms small_label_nonnegative
#print axioms rough_packet_with_label_margin
#print axioms retained_lacksMargin_imp_exceptional
#print axioms retained_low_margin_count
end GreavesBridge

