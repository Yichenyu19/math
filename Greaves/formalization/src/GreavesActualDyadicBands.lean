import GreavesDiagonalMomentBound

namespace GreavesFinite

open Finset
open scoped BigOperators

/-- Integral-sum rational tuples drawn from a finite frequency alphabet. -/
noncomputable def rationalMomentTuples (n : ℕ) (S : Finset ℚ) : Finset (Fin n → ℚ) := by
  classical
  exact (Fintype.piFinset (fun _ : Fin n => S)).filter
    (fun a => ∃ z : ℤ, (∑ i : Fin n, a i) = (z : ℚ))

theorem mem_rationalMomentTuples {n : ℕ} {S : Finset ℚ} {a : Fin n → ℚ} :
    a ∈ rationalMomentTuples n S ↔
      (∀ i, a i ∈ S) ∧ ∃ z : ℤ, (∑ i : Fin n, a i) = (z : ℚ) := by
  classical
  simp [rationalMomentTuples, Fintype.mem_piFinset]

noncomputable def rationalMomentDyadicBand {n : ℕ} (S : Finset ℚ) (U : Fin n → ℕ) :
    Finset (Fin n → ℚ) := by
  classical
  exact (rationalMomentTuples n S).filter
    (fun a => ∀ i, U i ≤ (a i).num.natAbs ∧ (a i).num.natAbs ≤ 2 * U i)

theorem mem_rationalMomentDyadicBand {n : ℕ} {S : Finset ℚ} {U : Fin n → ℕ} {a : Fin n → ℚ} :
    a ∈ rationalMomentDyadicBand S U ↔
      a ∈ rationalMomentTuples n S ∧
      ∀ i, U i ≤ (a i).num.natAbs ∧ (a i).num.natAbs ≤ 2 * U i := by
  classical
  exact Finset.mem_filter

private def denominatorBox (n M : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 M)

private def canonNumeratorAndDenominator {n : ℕ} (a : Fin n → ℚ) :
    Sigma (fun _ : (Fin n → ℕ) => (Fin n → ℤ)) :=
  ⟨fun i => (a i).den, fun i => (a i).num⟩

private theorem canonNumeratorAndDenominator_injective (n : ℕ) :
    Function.Injective (@canonNumeratorAndDenominator n) := by
  intro a b h
  have hd := congrArg Sigma.fst h
  have hn := congrArg (fun p : Sigma (fun _ : (Fin n → ℕ) => (Fin n → ℤ)) => p.snd) h
  funext i
  rw [← Rat.num_div_den (a i), ← Rat.num_div_den (b i)]
  rw [show (a i).den = (b i).den from congrFun hd i, show (a i).num = (b i).num from congrFun hn i]

private theorem mem_dyadic_of_rational_band {n M : ℕ} {S : Finset ℚ}
    {U : Fin n → ℕ} {a : Fin n → ℚ}
    (hDen : ∀ x ∈ S, x.den ≤ M) (ha : a ∈ rationalMomentDyadicBand S U) :
    canonNumeratorAndDenominator a ∈ (denominatorBox n M).sigma (fun v => dyadicDiagonal v U) := by
  obtain ⟨hTuple, hBand⟩ := mem_rationalMomentDyadicBand.mp ha
  obtain ⟨hMem, z, hInt⟩ := mem_rationalMomentTuples.mp hTuple
  apply Finset.mem_sigma.mpr
  refine ⟨Fintype.mem_piFinset.mpr (fun i => Finset.mem_Icc.mpr ⟨(a i).den_pos,
    hDen (a i) (hMem i)⟩), ?_⟩
  apply mem_dyadicDiagonal.mpr
  refine ⟨fun i => ?_, fun i => ⟨(hBand i).1, (a i).reduced⟩, z, ?_⟩
  · have hh : (↑((a i).num.natAbs) : ℤ) ≤ 2 * (U i : ℤ) := by exact_mod_cast (hBand i).2
    rw [Int.natCast_natAbs] at hh
    exact abs_le.mp hh
  · simpa only [canonNumeratorAndDenominator, Rat.num_div_den] using hInt

/-- Lift actual rationals of one signed dyadic band to the exact
    denominator/numerator Finsets and use the proven diagonal estimate. -/
theorem rational_frequency_one_band_even_moment (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T C : ℝ, 0 < C ∧ ∀ M : ℕ, 0 < M → T ≤ (↑(M^(2*k) : ℕ) : ℝ) →
      ∀ (S : Finset ℚ) (U : Fin (2*k) → ℕ) (H D : ℝ),
      0 ≤ H → 0 ≤ D → (∀ i, 0 < U i) →
      (∀ x ∈ S, x.num.natAbs ≤ x.den ∧ x.den ≤ M) →
      ∀ (coef : Fin (2*k) → ℚ → ℂ),
      (∀ i, ∀ x ∈ S, ∀ u : ℕ, 0 < u → u ≤ x.num.natAbs →
        ‖coef i x‖ ≤ D * dyadicFourierMajorant H x.den u) →
      (∑ a ∈ rationalMomentDyadicBand S U, ∏ i : Fin (2*k), ‖coef i (a i)‖) ≤
        C * (M : ℝ)^ε * D^(2*k) * H^k := by
  obtain ⟨T,C,hC,hDiagonal⟩ := dyadic_even_moment_diagonal_subpower k hε
  refine ⟨T,C,hC,?_⟩
  intro M hM hMT S U H D hH hD hU hDen coef hc
  classical
  let n := 2*k
  let V := (denominatorBox n M).filter (fun v => ∀ i, U i ≤ v i)
  let coeff (v : Fin n → ℕ) (i : Fin n) (a : ℤ) : ℝ :=
    let q := (a : ℚ)/(v i : ℚ)
    if q ∈ S then ‖coef i q‖ else 0
  -- The needed comparison U ≤ v holds on the signed centered alphabet.
  -- Include it as part of the diagonal box test when transferring tuples.
  have hLift : ∀ a ∈ rationalMomentDyadicBand S U,
      canonNumeratorAndDenominator a ∈ (denominatorBox n M).sigma (fun v => dyadicDiagonal v U) :=
    fun a ha => mem_dyadic_of_rational_band (fun x hx => (hDen x hx).2) ha
  have hCoeffBound : ∀ v ∈ denominatorBox n M, ∀ a ∈ dyadicDiagonal v U, ∀ i,
      |coeff v i (a i)| ≤ D * dyadicFourierMajorant H (v i) (U i) := by
    intro v hv a ha i
    have hv1 : 0 < v i := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hv i)).1
    have hRed := (mem_dyadicDiagonal.mp ha).2.1 i
    let q := (a i : ℚ)/(v i : ℚ)
    have hd : q.den = v i := by
      have h := Rat.den_div_eq_of_coprime (a := a i) (b := (v i : ℤ))
        (by exact_mod_cast hv1) (by simpa using hRed.2)
      have h' : (q.den : ℤ) = (v i : ℤ) := by simpa only [q, Int.cast_natCast] using h
      exact_mod_cast h'
    have hn : q.num = a i :=
      Rat.num_div_eq_of_coprime (by exact_mod_cast hv1) (by simpa using hRed.2)
    by_cases hq : q ∈ S
    · change |if q ∈ S then ‖coef i q‖ else 0| ≤ _
      rw [ite_eq_left hq, abs_of_nonneg (norm_nonneg _)]
      have hh := hc i q hq (U i) (hU i) (by simpa [hn] using hRed.1)
      simpa only [hd] using hh
    · change |if q ∈ S then ‖coef i q‖ else 0| ≤ _
      rw [ite_eq_right hq, abs_zero]
      apply mul_nonneg hD
      exact div_nonneg (le_min hH (by positivity)) (by positivity)
  have hCount : ∀ a ∈ rationalMomentDyadicBand S U,
      ((canonNumeratorAndDenominator a).fst : Fin n → ℕ) ∈ V := by
    intro a ha
    have hBox := (Finset.mem_sigma.mp (hLift a ha)).1
    have hBand := (mem_rationalMomentDyadicBand.mp ha).2
    refine Finset.mem_filter.mpr ⟨hBox, ?_⟩
    intro i
    have hm := (mem_rationalMomentTuples.mp (mem_rationalMomentDyadicBand.mp ha).1).1 i
    exact (hBand i).1.trans (hDen (a i) hm).1
  have hSome := hDiagonal M hM hMT V U H D hH hD hU
    (fun v hv i => ⟨(Finset.mem_filter.mp hv).2 i,
      (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hv).1 i)).2⟩)
    coeff (fun v hv => hCoeffBound v (Finset.mem_filter.mp hv).1)
  apply le_trans _ hSome
  rw [Finset.sum_sigma']
  apply Finset.sum_le_sum_of_injOn canonNumeratorAndDenominator
  · exact (canonNumeratorAndDenominator_injective n).injOn
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_sigma.mpr ⟨hCount a ha, (Finset.mem_sigma.mp (hLift a ha)).2⟩
  · intro a ha
    apply le_of_eq
    apply Finset.prod_congr rfl
    intro i hi
    have hMem := (mem_rationalMomentTuples.mp (mem_rationalMomentDyadicBand.mp ha).1).1 i
    change ‖coef i (a i)‖ = |if (↑(a i).num / ↑(a i).den : ℚ) ∈ S then
      ‖coef i (↑(a i).num / ↑(a i).den)‖ else 0|
    rw [Rat.num_div_den, ite_eq_left hMem, abs_of_nonneg (norm_nonneg _)]
  · intro p hp hn
    exact Finset.prod_nonneg (fun _ _ => abs_nonneg _)

#print axioms rational_frequency_one_band_even_moment

/-- Collect all dyadic bands of a fixed finite alphabet. There are at
    most (1 + log₂ M)^(2k) band profiles, and every rational tuple falls
    into its exact profile; no disjointness across rough size estimates
    is required. -/
theorem rational_frequency_all_bands_even_moment (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T C : ℝ, 0 < C ∧ ∀ M : ℕ, 0 < M → T ≤ (↑(M^(2*k) : ℕ) : ℝ) →
      ∀ (S : Finset ℚ) (H D : ℝ),
      0 ≤ H → 0 ≤ D →
      (∀ x ∈ S, 0 < x.num.natAbs ∧ x.num.natAbs ≤ x.den ∧ x.den ≤ M) →
      ∀ (coef : Fin (2*k) → ℚ → ℂ),
      (∀ i, ∀ x ∈ S, ∀ u : ℕ, 0 < u → u ≤ x.num.natAbs →
        ‖coef i x‖ ≤ D * dyadicFourierMajorant H x.den u) →
      (∑ a ∈ rationalMomentTuples (2*k) S, ∏ i : Fin (2*k), ‖coef i (a i)‖) ≤
        ((Nat.log 2 M : ℝ) + 1)^(2*k) * (C * (M : ℝ)^ε * D^(2*k) * H^k) := by
  obtain ⟨T,C,hC,hBand⟩ := rational_frequency_one_band_even_moment k hε
  refine ⟨T,C,hC,?_⟩
  intro M hM hMT S H D hH hD hDen coef hc
  classical
  let n := 2*k
  let lev := Fintype.piFinset (fun _ : Fin n => Finset.Icc 0 (Nat.log 2 M))
  let profile (a : Fin n → ℚ) (i : Fin n) := Nat.log 2 (a i).num.natAbs
  let w (a : Fin n → ℚ) := ∏ i : Fin n, ‖coef i (a i)‖
  have hMaps : ∀ a ∈ rationalMomentTuples n S, profile a ∈ lev := by
    intro a ha
    apply Fintype.mem_piFinset.mpr
    intro i
    have hh := hDen _ ((mem_rationalMomentTuples.mp ha).1 i)
    exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.log_mono_right (hh.2.1.trans hh.2.2)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hMaps w]
  calc
    _ ≤ ∑ p ∈ lev, C * (M : ℝ)^ε * D^n * H^k := by
      apply Finset.sum_le_sum
      intro p hp
      let U : Fin n → ℕ := fun i => 2^(p i)
      have hSub : ((rationalMomentTuples n S).filter (fun a => profile a = p)) ⊆
          rationalMomentDyadicBand S U := by
        intro a ha
        obtain ⟨hA, hP⟩ := Finset.mem_filter.mp ha
        apply mem_rationalMomentDyadicBand.mpr
        refine ⟨hA, ?_⟩
        intro i
        have hp := congrFun hP i
        have hh := hDen _ ((mem_rationalMomentTuples.mp hA).1 i)
        dsimp [profile] at hp
        rw [show U i = 2 ^ (p i) by rfl, ← hp]
        refine ⟨Nat.pow_log_le_self 2 hh.1.ne', ?_⟩
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a i).num.natAbs
        rw [pow_succ'] at hlt
        exact hlt.le
      exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by dsimp [w]; positivity)).trans
        (hBand M hM hMT S U H D hH hD (fun _ => by dsimp [U]; positivity)
          (fun x hx => (hDen x hx).2) coef hc)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      congr 1
      dsimp [lev]
      rw [Fintype.card_piFinset]
      simp [Nat.card_Icc, n]

#print axioms rational_frequency_all_bands_even_moment

end GreavesFinite

#print axioms GreavesFinite.canonNumeratorAndDenominator_injective

#print axioms GreavesFinite.mem_dyadic_of_rational_band
