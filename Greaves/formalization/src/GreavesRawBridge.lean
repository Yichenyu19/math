import GreavesRawFromPackets
import GreavesRawToFinite
import GreavesR37Consequences

/-!
R37: fixing quantifiers at the *unrepaired* raw-table boundary.
Neither existence of such a table nor final integer sets is postulated.
-/

open Filter GreavesFinite

namespace GreavesBridge

/-- The mathematical logarithmic height; totalized on exceptional inputs. -/
noncomputable def rowHeight (X n : ℕ) : ℝ :=
  Real.log (n : ℝ) / Real.log (X : ℝ)

/-- Measure missing margin on the exact cap of the unrepaired original row. -/
noncomputable def lacksMargin (X : ℕ) (δ : ℝ) (n : ℕ) : Bool :=
  decide ((omega (capRow X n) : ℝ) < rowHeight X (capRow X n) + 1 + 2 * δ)

theorem omega_eq_count {n : ℕ} (hn : 0 < n) :
    omega n = distinctPrimeCount n := by
  have h (k : ℕ) : k < omega n ↔ k < distinctPrimeCount n :=
    (manyPrimeFactors_R03_iff hn.ne').symm.trans
      (manyPrimeFactors_iff_distinctPrimeCount hn)
  exact Nat.le_antisymm
    (le_of_not_gt (fun h' => (Nat.lt_irrefl _) ((h _).mp h')))
    (le_of_not_gt (fun h' => (Nat.lt_irrefl _) ((h _).mpr h')))

theorem rowHeight_cast_power {X n : ℕ} (hX : 1 < X) (hn : 0 < n) :
    (X : ℝ) ^ rowHeight X n = (n : ℝ) := by
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [rowHeight, Real.rpow_def_of_pos (by linarith : (0 : ℝ) < X),
    mul_div_cancel₀ _ (Real.log_pos hx).ne', Real.exp_log hn']

theorem rowHeight_bounds {X A n : ℕ} (hX : 1 < X) (hn : 0 < n)
    (hu : n ≤ X ^ A) :
    0 ≤ rowHeight X n ∧ rowHeight X n ≤ (A : ℝ) := by
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have logpos := Real.log_pos hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hi : (n : ℝ) ≤ (X : ℝ) ^ A := by exact_mod_cast hu
  refine ⟨div_nonneg (Real.log_natCast_nonneg _) logpos.le, ?_⟩
  rw [rowHeight, div_le_iff₀ logpos, ← Real.log_pow]
  exact Real.log_le_log hn' hi

theorem raw_height_certificate {X A n : ℕ} {δ : ℝ} (hX : 1 < X) (hn : 0 < n)
    (hu : n ≤ X ^ A) (hg : lacksMargin X δ n = false) :
    let m := capRow X n
    0 ≤ rowHeight X m ∧ rowHeight X m ≤ (A : ℝ) ∧
      (m : ℝ) ≤ (X : ℝ) ^ rowHeight X m ∧
      rowHeight X m + 1 + 2 * δ ≤ (distinctPrimeCount m : ℝ) := by
  have hp := capRow_pos (X := X) hn
  have hb := rowHeight_bounds hX hp ((Nat.le_of_dvd hn (capRow_dvd X n)).trans hu)
  refine ⟨hb.1, hb.2, (rowHeight_cast_power hX hp).symm.le, ?_⟩
  simp only [lacksMargin, decide_eq_false_iff_not, not_lt, omega_eq_count hp] at hg
  exact hg

/-- Upstream construction target, independent of R. Rows need not be
distinct, have no terminal primes supplied, and may be exceptional. -/
def R37RawClaim : Prop :=
  ∃ δ κ K : ℝ, ∃ A H C : ℕ, 0 < δ ∧ δ ≤ 1 ∧ 0 < κ ∧ κ < 1/10 ∧ 0 ≤ K ∧
    ∀ᶠ X : ℕ in atTop, ∃ Y : ℕ, ∃ rows : List ℕ,
      Y ≤ X^H ∧
      (∀ n ∈ rows, 0 < n ∧ n ≤ X^A) ∧
      (∀ d : ℕ, 0 < d → d ≤ X → divisorCount rows id d = (Y+X)/d - Y/d) ∧
      (∀ d : ℕ, X < d → divisorCount rows id d ≤ C) ∧
      ((rows.filter (lacksMargin X δ)).length : ℝ) ≤ K * (X : ℝ)^(1 - 5 * κ)

theorem indexed_filter_length (rows : List ℕ) (test : ℕ → Bool) :
    ((List.range rows.length).filter (fun i => test (intervalIndexValue rows i))).length
      = (rows.filter test).length := by
  have he := congrArg (fun xs => (xs.filter test).length) (interval_range_index_values rows)
  simpa only [List.filter_map, List.length_map, Function.comp_def] using he

/-- No choice of the good-row witnesses, repair budget J or R₀ is required
from the construction. All constants are fixed before R and X. -/
theorem R37RawClaim.finite (h : R37RawClaim) : R37FiniteClaim := by
  obtain ⟨δ, κ, K, A, H, C, hδ, hδ1, hκ, hκ1, hK, hRaw⟩ := h
  obtain ⟨J, hJ⟩ := exists_nat_gt (2 * ((A : ℝ) + 1 + 2 * δ) / κ)
  have hMargin : (J : ℝ) * κ / 2 ≥ (A : ℝ) + 1 + 2 * δ := by
    linarith only [(div_lt_iff₀ hκ).mp hJ]
  refine ⟨δ, κ, K * (J : ℝ), A+J+4, H, max 2 (C+2*(A+J)+1),
    hδ, hκ, by positivity, ?_⟩
  intro R hR
  obtain ⟨X₀, hFinish⟩ := finiteR37_from_raw (α := ℕ) R A J κ δ K hκ hκ1
    hδ hδ1 hK hR hMargin
  filter_upwards [hRaw, eventually_gt_atTop (1 : ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop X₀)] with X hw hX hX₀
  obtain ⟨Y, rows, hY, hsize, hshort, hlong, hBad⟩ := hw
  have hXpos : 0 < X := by omega
  have hlen := interval_cardinality_from_short rows Y X hXpos hshort
  have htable := rawTable_of_interval_counts rows Y X A C hXpos hsize hshort hlong
  let bad : ℕ → Bool := fun i => lacksMargin X δ (intervalIndexValue rows i)
  have he : (((List.range X).filter bad).length : ℝ) ≤ K * (X : ℝ)^(1 - 5 * κ) := by
    have hi := indexed_filter_length rows (lacksMargin X δ)
    rw [hlen] at hi
    change (((List.range X).filter bad).length) = _ at hi
    rwa [hi]
  obtain ⟨ys, hys⟩ := hFinish X hX₀ (List.range X) (intervalIndexValue rows) bad
    (fun i => rowHeight X (capRow X (intervalIndexValue rows i))) Y C htable
    (fun i hi hg => raw_height_certificate hX (htable.positive i hi)
      (htable.size i hi) hg) he
  refine ⟨ys, Y, ((List.range X).filter bad).length * J, hY, ?_, hys⟩
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg J : (0:ℝ) ≤ J)).trans_eq
    (by ring)

theorem R37RawClaim.main (h : R37RawClaim) : R37MainClaim := h.finite.main

theorem not_zeroDefect_of_raw (h : R37RawClaim) : ¬ ZeroDefect :=
  not_zeroDefect_of_R37MainClaim h.main

theorem not_zeroDefectShort_of_raw (h : R37RawClaim) : ¬ ZeroDefectShort :=
  not_zeroDefectShort_of_R37MainClaim h.main

#print axioms omega_eq_count
#print axioms rowHeight_cast_power
#print axioms rowHeight_bounds
#print axioms raw_height_certificate
#print axioms indexed_filter_length
#print axioms R37RawClaim.finite
#print axioms R37RawClaim.main
#print axioms not_zeroDefect_of_raw
#print axioms not_zeroDefectShort_of_raw

end GreavesBridge

