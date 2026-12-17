import GreavesV2PaddingScale
import GreavesReservoirBridge
import GreavesAssembly

open Filter GreavesFinite

namespace GreavesV2

/-- Final padding preserves every modulus at most D and produces genuinely
    distinct positive integers, with the strict final size saving in D. -/
theorem eventually_padding (α : Type*) (R : ℕ) (hR : 2 ≤ R) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (B : ℝ) (hB : B + 4 ≤ R) :
    ∀ᶠ D : ℕ in atTop,
      ∀ (xs : List α) (m : α → ℕ), xs.Nodup → xs.length = roundingX D →
      (∀ i ∈ xs, 0 < m i ∧ (m i : ℝ) ≤ (D : ℝ) ^ B ∧
        1 + δ < (distinctPrimeCount (m i) : ℝ) - baseHeight D (m i)) →
      (∀ i ∈ xs, ∀ p, IsPrime p → p ∣ m i → p ≤ roundingX D) →
      ∃ ys : List ℕ, ys.Nodup ∧ ys.length = roundingX D ∧
        (∀ n ∈ ys, 0 < n ∧ ManyPrimeFactors R n ∧
          (n : ℝ) < (D : ℝ) ^ ((R : ℝ) - δ / 8)) ∧
        ∀ d : ℕ, 0 < d → d ≤ D → divisorCount ys id d = divisorCount xs m d := by
  classical
  obtain ⟨T, hT⟩ := terminalSupply_of_polynomial_height (α := α) R hR (δ / 4)
    (by positivity) (by linarith)
  have hbigD : ∀ᶠ D : ℕ in atTop, T ≤ (D : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T)
  filter_upwards [eventually_roundingX_strict R hR δ hδ hδ1, hbigD] with D hScale hD
  intro xs m hND hLen hRows hOld
  let X := roundingX D
  let s : α → ℝ := fun i => baseHeight X (m i)
  have hDX : D ≤ X := hScale.2.1
  have hD1 : 1 < D := by omega
  have hX1 : 1 < X := by omega
  have hXT : T ≤ (X : ℝ) := hD.trans (by exact_mod_cast hDX)
  have hPoly : ∀ i ∈ xs, 0 < m i ∧ (m i : ℝ) ≤ (X : ℝ) ^ s i ∧
      s i + 4 ≤ R ∧ s i + 1 + 2 * (δ / 4) ≤ distinctPrimeCount (m i) := by
    intro i hi
    obtain ⟨hm, hmi, hmargin⟩ := hRows i hi
    have hmono : s i ≤ baseHeight D (m i) := baseHeight_mono_base hD1 hDX
    have hupper := baseHeight_le_of_le_rpow hD1 hm hmi
    refine ⟨hm, (rpow_baseHeight hX1 hm).symm.le, ?_, ?_⟩ <;> linarith
  let U : ℕ := ⌊(X : ℝ) ^ ((R : ℝ) - δ / 4)⌋₊
  let old : α → List ℕ := fun i => primeDivisorList (m i)
  obtain ⟨pool, cand, hPN, hPA, hPD, hCand⟩ := hT X hXT xs m s hLen hPoly
  obtain ⟨fresh, hFresh, hDis, hSize⟩ := padding_labels_from_supply xs m old X R U
    pool cand hND hPN hPA ((paddingLabelDemand_le xs old R).trans hPD) hCand
  let f : α → ℕ := fun i => natProduct (fresh i)
  let b : α → ℕ := fun i => m i * f i
  have hFP : ∀ i ∈ xs, ∀ p ∈ fresh i, IsPrime p :=
    fun i hi p hp => ((hFresh i hi).2.2 p hp).1
  have hFA : ∀ i ∈ xs, ∀ j ∈ xs, ∀ p ∈ fresh i, ¬p ∣ m j := by
    intro i hi j hj p hp hDiv
    exact (not_lt_of_ge (hOld j hj p (hFP i hi p hp) hDiv)) ((hFresh i hi).2.2 p hp).2
  have hFgt : ∀ i ∈ xs, 1 < f i := by
    intro i hi
    apply product_gt_one
    · intro hNil
      have hh := (hFresh i hi).2.1
      rw [hNil, List.length_nil] at hh
      omega
    · exact fun p hp => (hFP i hi p hp).1
  have hBig : ∀ i ∈ xs, ∀ e, e ∣ f i → 1 < e → X < e :=
    fun i hi => product_large_divisors X (fresh i) (hFresh i hi).2.2
  have hInj := fresh_padding_injective xs m f hFgt
    (prime_lists_cross_coprime xs m fresh hFP hFA hDis)
  refine ⟨xs.map b, nodup_map_of_inj_on_list hND hInj, ?_, ?_, ?_⟩
  · simpa only [List.length_map] using hLen
  · intro n hn
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
    have hm := (hRows i hi).1
    have hb : 0 < b i := Nat.mul_pos hm (Nat.lt_trans Nat.zero_lt_one (hFgt i hi))
    refine ⟨hb, ?_, ?_⟩
    · apply (manyPrimeFactors_iff_distinctPrimeCount hb).2
      change R < distinctPrimeCount (m i * natProduct (fresh i))
      rw [distinctPrimeCount_append hm (hFresh i hi).1
        (fun p hp => ⟨hFP i hi p hp, hFA i hi i hi p hp⟩), (hFresh i hi).2.1]
      exact padding_length_budget R (distinctPrimeCount (m i))
    · have hUi : (b i : ℝ) ≤ (U : ℝ) := by exact_mod_cast (hSize i hi).2
      have hU : (U : ℝ) ≤ (X : ℝ) ^ ((R : ℝ) - δ / 4) :=
        Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact (hUi.trans hU).trans_lt hScale.2.2
  · intro d hd hdD
    exact (divisorCount_map xs b d).trans
      (fresh_padding_short_counts xs m f X d hd (hdD.trans hDX) hBig)

/-- The exact floor law survives the padding, without any information on long moduli. -/
theorem eventually_padding_exact_floor (α : Type*) (R : ℕ) (hR : 2 ≤ R) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (B : ℝ) (hB : B + 4 ≤ R) :
    ∀ᶠ D : ℕ in atTop,
      ∀ (xs : List α) (m : α → ℕ), xs.Nodup → xs.length = roundingX D →
      (∀ i ∈ xs, 0 < m i ∧ (m i : ℝ) ≤ (D : ℝ) ^ B ∧
        1 + δ < (distinctPrimeCount (m i) : ℝ) - baseHeight D (m i)) →
      (∀ i ∈ xs, ∀ p, IsPrime p → p ∣ m i → p ≤ roundingX D) →
      (∀ d : ℕ, 0 < d → d ≤ D → divisorCount xs m d = roundingX D / d) →
      ∃ ys : List ℕ, ys.Nodup ∧ ys.length = roundingX D ∧
        (∀ n ∈ ys, 0 < n ∧ ManyPrimeFactors R n ∧
          (n : ℝ) < (D : ℝ) ^ ((R : ℝ) - δ / 8)) ∧
        ∀ d : ℕ, 0 < d → d ≤ D → divisorCount ys id d = roundingX D / d := by
  filter_upwards [eventually_padding α R hR δ hδ hδ1 B hB] with D hD
  intro xs m hND hLen hRows hOld hFloor
  obtain ⟨ys, hys, hLen', hRows', hCount⟩ := hD xs m hND hLen hRows hOld
  exact ⟨ys, hys, hLen', hRows', fun d hd hdD => (hCount d hd hdD).trans (hFloor d hd hdD)⟩

#print axioms eventually_padding
#print axioms eventually_padding_exact_floor

end GreavesV2
