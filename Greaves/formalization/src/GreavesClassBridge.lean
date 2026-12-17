import GreavesRetainedMargin
import GreavesClassCounts
import GreavesRoughSquareTail

/-!
A single analytic-combinatorial target at the two thresholds.  Input
rows are the replacement *rough parts* alone.  We do not assume the
existence of any distinguished integer translate or raw table, nor any
conclusion about the retained rows.  A positive proportion (here 1/2)
of translations with suitable replacements suffices.
-/

open Filter GreavesFinite

namespace GreavesBridge

/-- Local obligations on the output of rounding and labeling.
No conditioning on the square test is required in this definition. -/
structure ClassReplacements (X Y B T U A C : ℕ) (δ : ℝ)
    (after : Bool → ℕ → List ℕ) : Prop where
  support : ∀ t, ∀ u ∈ r05Classes B U t, ∀ m ∈ after t u,
    IntervalRoughPacket (r05Cut B T t) X m ∧
    0 < m ∧ m ≤ X^A ∧ rowHeight X m + 1 + 2 * δ ≤ (omega m : ℝ)
  short : ∀ t, ∀ u ∈ r05Classes B U t, ∀ d : ℕ, 0 < d → d ≤ X →
    IntervalRoughPacket (r05Cut B T t) X d →
    divisorCount (after t u) id d = divisorCount (r05Before B T U X Y t u) id d
  long : ∀ t, ∀ d : ℕ, X < d → IntervalRoughPacket (r05Cut B T t) X d →
    divisorCount ((r05Classes B U t).flatMap (after t)) id d ≤ C

theorem ClassReplacements.new_row {X Y B T U A C : ℕ} {δ : ℝ}
    {after : Bool → ℕ → List ℕ} (hc : ClassReplacements X Y B T U A C δ after)
    (hX : 1 < X) (hBT : B ≤ T) (hUX : U ≤ X)
    (t : Bool) (u : ℕ) (hu : u ∈ r05Classes B U t) (m : ℕ) (hm : m ∈ after t u) :
    0 < u*m ∧ u*m ≤ X^(A+1) ∧ lacksMargin X δ (u*m) = false := by
  obtain ⟨hup, huX⟩ := r05_class_label_range (by omega : 0 < X) hUX hu
  obtain ⟨hp, hmp, hl, hmargin⟩ := hc.support t u hu m hm
  refine ⟨Nat.mul_pos hup hmp, ?_, rough_packet_with_label_margin hX hup huX
    (r05_class_label_small B T U hBT t u hu) hmp hp hmargin⟩
  rw [pow_succ']
  exact Nat.mul_le_mul huX hl

theorem ClassReplacements.combined {X Y B T U A C : ℕ} {δ : ℝ}
    {after : Bool → ℕ → List ℕ} (hc : ClassReplacements X Y B T U A C δ after)
    (hX : 1 < X) (hBT : B ≤ T) (hUX : U ≤ X) (hY : Y+X ≤ X^(A+1)) :
    let rows := r05CombinedRows B T U X Y after
    (∀ n ∈ rows, 0 < n ∧ n ≤ X^(A+1)) ∧
    (∀ d : ℕ, 0 < d → d ≤ X → divisorCount rows id d = (Y+X)/d - Y/d) ∧
    (∀ d : ℕ, X < d → divisorCount rows id d ≤ 1+C+C) ∧
    rows.filter (lacksMargin X δ) =
      (r05Retained B T U X Y).filter (lacksMargin X δ) := by
  let rebuilt := [false,true].flatMap (fun t => (r05Classes B U t).flatMap
    (fun u => (after t u).map (fun m => u*m)))
  have hnew (n : ℕ) (hn : n ∈ rebuilt) :
      0 < n ∧ n ≤ X^(A+1) ∧ lacksMargin X δ n = false := by
    obtain ⟨t, _, hu⟩ := List.mem_flatMap.mp hn
    obtain ⟨u, hu', hm⟩ := List.mem_flatMap.mp hu
    obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
    exact hc.new_row hX hBT hUX t u hu' m hm'
  obtain ⟨hshort, hlong⟩ := r05_combined_counts B T U X Y after (fun _ => C) hBT
    (fun t u hu m hm => (hc.support t u hu m hm).1) hc.short hc.long
  refine ⟨?_, hshort, hlong, ?_⟩
  · intro n hn
    rcases List.mem_append.mp hn with h | h
    · obtain ⟨ha, hb, _⟩ := r05_retained_original h
      exact ⟨by omega, hb.trans hY⟩
    · exact ⟨(hnew n h).1, (hnew n h).2.1⟩
  · have hnil : rebuilt.filter (lacksMargin X δ) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro n hn
      simp [(hnew n hn).2.2]
    change ((r05Retained B T U X Y) ++ rebuilt).filter _ = _
    rw [List.filter_append, hnil, List.append_nil]

/-- One common exponent A can be taken large enough for the location
of the translated interval and for the height of every rough output. -/
def R37ReplacementClaim : Prop :=
  ∃ δ α β τ : ℝ, ∃ A C : ℕ, 0 < δ ∧ 0 < β ∧ 3*β/2 ≤ α ∧
    α ≤ τ ∧ τ+δ ≤ 1/2 ∧ 2 ≤ A ∧
    ∀ᶠ X : ℕ in atTop, ∃ good : Finset ℕ,
      good ⊆ (translatedInterval (X^A) (X^A)).toFinset ∧
      X^A ≤ 2 * good.card ∧
      ∀ Y ∈ good, ∃ after : Bool → ℕ → List ℕ,
        ClassReplacements X Y ⌊(X : ℝ)^β⌋₊ ⌊(X : ℝ)^τ⌋₊ ⌊(X : ℝ)^α⌋₊ A C δ after

theorem interval_window_height {X Y A : ℕ} (hX : 3 ≤ X) (hA : 2 ≤ A)
    (hY : Y ∈ (translatedInterval (X^A) (X^A)).toFinset) : Y+X ≤ X^(A+1) := by
  have hy := ((translatedInterval_mem _ _ _).mp (List.mem_toFinset.mp hY)).2
  have hx : X ≤ X^A := by
    simpa using pow_le_pow_right₀ (by omega : 1 ≤ X) (by omega : 1 ≤ A)
  calc
    Y+X ≤ X^A+X^A+X^A := by omega
    _ = 3*X^A := by ring
    _ ≤ X * X^A := Nat.mul_le_mul_right _ hX
    _ = X^(A+1) := (pow_succ' _ _).symm

/-- In particular the list of exceptional retained rows, the count of all
their missing margins, and a square-clean translate are *outputs* not
inputs to the reduction. -/
theorem R37ReplacementClaim.raw (h : R37ReplacementClaim) : R37RawClaim := by
  obtain ⟨δ, α, β, τ, A, C, hδ, hβ, hβα, hατ, hgap, hA, hgood⟩ := h
  refine ⟨δ, β/10, 3, A+1, A+1, 1+C+C, hδ, by linarith, by linarith,
    by linarith, by norm_num, ?_⟩
  have hpow : ∀ᶠ X : ℕ in atTop, 2 ≤ (X : ℝ)^β :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop hβ).eventually_ge_atTop 2)
  have hwide : ∀ᶠ X : ℕ in atTop, 6 < (X : ℝ)^(β/2) :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop
      (by linarith : 0 < β/2)).eventually (eventually_gt_atTop 6))
  filter_upwards [hgood, hpow, hwide, eventually_ge_atTop (3 : ℕ)] with X hg hp hw hX
  obtain ⟨good, hs, hn, hrepl⟩ := hg
  have hwid : X^2 ≤ X^A := pow_le_pow_right₀ (by omega) hA
  have hpos : 0 < good.card := by have := Nat.pow_pos (n := A) (by omega : 0 < X); omega
  have ht : 3 * ((X^A : ℕ) : ℝ) < (good.card : ℝ) * (X : ℝ)^(β/2) := by
    have hnr : ((X^A : ℕ) : ℝ) ≤ 2 * (good.card : ℝ) := by exact_mod_cast hn
    linarith only [hnr, mul_lt_mul_of_pos_left hw (Nat.cast_pos.mpr hpos)]
  obtain ⟨Y, hY, hclean⟩ := exists_square_clean_translate_of_good_count (X^A) (X^A) X β
    (by omega) (by linarith) hp hwid good hs ht
  obtain ⟨after, ha⟩ := hrepl Y hY
  have hwindow := interval_window_height hX hA (hs hY)
  let B := ⌊(X : ℝ)^β⌋₊
  let T := ⌊(X : ℝ)^τ⌋₊
  let U := ⌊(X : ℝ)^α⌋₊
  have hx : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hbt : B ≤ T := Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith : β ≤ τ))
  have hux : U ≤ X := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply (Nat.floor_le (show 0 ≤ (X : ℝ)^α by positivity)).trans
    simpa using Real.rpow_le_rpow_of_exponent_le hx (by linarith : α ≤ 1)
  obtain ⟨hsz, hshort, hlong, he⟩ := ha.combined (by omega) hbt hux hwindow
  refine ⟨Y, r05CombinedRows B T U X Y after, by omega, hsz, hshort, hlong, ?_⟩
  rw [he, show (1:ℝ)-5*(β/10) = 1-β/2 by ring]
  exact retained_low_margin_count X Y α β τ δ (by omega) hβ hβα hατ hδ hgap hclean

theorem R37ReplacementClaim.main (h : R37ReplacementClaim) : R37MainClaim := h.raw.main

theorem not_zeroDefect_of_replacements (h : R37ReplacementClaim) : ¬ ZeroDefect :=
  not_zeroDefect_of_raw h.raw

theorem not_zeroDefectShort_of_replacements (h : R37ReplacementClaim) : ¬ ZeroDefectShort :=
  not_zeroDefectShort_of_raw h.raw

#print axioms ClassReplacements.new_row
#print axioms ClassReplacements.combined
#print axioms interval_window_height
#print axioms R37ReplacementClaim.raw
#print axioms R37ReplacementClaim.main
#print axioms not_zeroDefect_of_replacements
#print axioms not_zeroDefectShort_of_replacements
end GreavesBridge

