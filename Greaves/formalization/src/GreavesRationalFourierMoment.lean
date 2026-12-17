import GreavesActualDyadicBands
import GreavesFourierMomentSplit
import GreavesFourierGrouping

namespace GreavesFinite

open Finset
open scoped BigOperators

private def rationalSign {k : ℕ} (j : Fin k ⊕ Fin k) (x : ℚ) : ℚ :=
  match j with
  | .inl _ => x
  | .inr _ => -x

private theorem rationalSign_involutive {k : ℕ} (j : Fin k ⊕ Fin k) (x : ℚ) :
    rationalSign j (rationalSign j x) = x := by cases j <;> simp [rationalSign]

private theorem rationalSign_den {k : ℕ} (j : Fin k ⊕ Fin k) (x : ℚ) :
    (rationalSign j x).den = x.den := by cases j <;> simp [rationalSign, Rat.neg_den]

private theorem rationalSign_abs_num {k : ℕ} (j : Fin k ⊕ Fin k) (x : ℚ) :
    (rationalSign j x).num.natAbs = x.num.natAbs := by
  cases j <;> simp [rationalSign, Rat.neg_num]

private theorem rationalFourierPhase_neg (x : ℚ) :
    rationalFourierPhase (-x) = (starRingEnd ℂ) (rationalFourierPhase x) := by
  rw [rationalFourierPhase, rationalFourierPhase, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_I, Rat.cast_neg]
  rw [← Complex.ofReal_ratCast]
  simp [Complex.conj_ofReal]

private theorem rationalSign_phase {k : ℕ} (j : Fin k ⊕ Fin k) (x : ℚ) :
    rationalFourierPhase (rationalSign j x) = signedFourierValue j (rationalFourierPhase x) := by
  cases j <;> simp [rationalSign, signedFourierValue, rationalFourierPhase_neg]

private theorem rational_phase_sum {s : Finset τ} (x : τ → ℚ) :
    rationalFourierPhase (∑ j ∈ s, x j) = ∏ j ∈ s, rationalFourierPhase (x j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [rationalFourierPhase]
  | @insert j s h ih =>
    rw [Finset.sum_insert h, rationalFourierPhase_add, ih, Finset.prod_insert h]

private def slotEquiv (k : ℕ) : (Fin k ⊕ Fin k) ≃ Fin (2*k) :=
  finSumFinEquiv.trans (Equiv.cast (congrArg Fin (by omega : k+k = 2*k)))

private def signedRatTuple {k : ℕ} {S : Finset ℚ} (f : Fin k ⊕ Fin k → ↥S) :
    Fin (2*k) → ℚ := fun i => rationalSign ((slotEquiv k).symm i) (f ((slotEquiv k).symm i) : ℚ)

private theorem signedRatTuple_injective (k : ℕ) (S : Finset ℚ) :
    Function.Injective (@signedRatTuple k S) := by
  intro f g h
  funext j
  apply Subtype.ext
  have hh := congrFun h ((slotEquiv k) j)
  simp only [signedRatTuple, Equiv.symm_apply_apply] at hh
  simpa only [rationalSign_involutive] using congrArg (rationalSign j) hh

private theorem tuple_phase_is_rational {k : ℕ} {S : Finset ℚ} (f : Fin k ⊕ Fin k → ↥S) :
    tupleFourierPhase (fun x : ↥S => rationalFourierPhase (x : ℚ)) f =
      rationalFourierPhase (∑ i : Fin (2*k), signedRatTuple f i) := by
  rw [rational_phase_sum]
  exact Finset.prod_equiv (slotEquiv k) (by simp) (fun j hj => by
    simp only [signedRatTuple, Equiv.symm_apply_apply, rationalSign_phase])

/-- Multiplying a rational sum by any common denominator makes it integral. -/
private theorem rational_sum_integer_of_den_dvd {n : ℕ} (a : Fin n → ℚ)
    {Q : ℕ} (_hQ : 0 < Q) (hDiv : ∀ i, (a i).den ∣ Q) :
    ∃ z : ℤ, (Q : ℚ) * ∑ i : Fin n, a i = (z : ℚ) := by
  refine ⟨∑ i : Fin n, (a i).num * (↑(Q/(a i).den : ℕ) : ℤ), ?_⟩
  rw [Finset.mul_sum, Int.cast_sum]
  simp only [Int.cast_mul, Int.cast_natCast]
  apply Finset.sum_congr rfl
  intro i hi
  have hd : ((a i).den : ℚ) ≠ 0 := by exact_mod_cast (a i).den_ne_zero
  have hh : ((Q : ℚ) / ((a i).den : ℚ)) = (↑(Q/(a i).den : ℕ) : ℚ) := by
    apply (div_eq_iff hd).2
    exact_mod_cast (Nat.div_mul_cancel (hDiv i)).symm
  rw [← hh]
  conv_lhs => rw [← Rat.num_div_den (a i)]
  ring

private theorem signedTuple_denominator_bound {k M : ℕ} {S : Finset ℚ}
    (hS : ∀ x ∈ S, x.den ≤ M) (f : Fin k ⊕ Fin k → ↥S) :
    ∃ q : ℕ, 0 < q ∧ q ≤ M^(2*k) ∧
      ∃ z : ℤ, (q : ℚ) * (∑ i : Fin (2*k), signedRatTuple f i) = (z : ℚ) := by
  let q := ∏ i : Fin (2*k), (signedRatTuple f i).den
  have hq : 0 < q := Finset.prod_pos (fun i _ => (signedRatTuple f i).den_pos)
  have hqM : q ≤ M^(2*k) := by
    have h : q ≤ ∏ _i : Fin (2*k), M := by
      apply Finset.prod_le_prod
      intro i hi
      dsimp [signedRatTuple]
      rw [rationalSign_den]
      exact hS _ (f ((slotEquiv k).symm i)).property
    simpa using h
  exact ⟨q, hq, hqM, rational_sum_integer_of_den_dvd _ hq (fun i =>
    Finset.dvd_prod_of_mem (fun i => (signedRatTuple f i).den) (Finset.mem_univ i))⟩

private def symmetricFrequencies (S : Finset ℚ) : Finset ℚ :=
  S ∪ S.image Neg.neg

private theorem mem_symmetricFrequencies_sign {k : ℕ} {S : Finset ℚ} {x : ℚ}
    (hx : x ∈ S) (j : Fin k ⊕ Fin k) : rationalSign j x ∈ symmetricFrequencies S := by
  cases j with
  | inl _ => exact Finset.mem_union_left _ hx
  | inr _ => exact Finset.mem_union_right _ (Finset.mem_image_of_mem Neg.neg hx)

/-- The 2k-th moment bound for an actual finite rational Fourier sum.
    The diagonal term uses all numerator bands and the off-diagonal
    term is the single-period error, before dividing by W. -/
theorem rational_fourier_even_moment_bound (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T C : ℝ, 0 < C ∧ ∀ M : ℕ, 0 < M → T ≤ (↑(M^(2*k) : ℕ) : ℝ) →
      ∀ (S : Finset ℚ) (c : ℚ → ℂ) (H D : ℝ) (b s W : ℕ),
      0 ≤ H → 0 ≤ D → 0 < b →
      (∀ x ∈ S, 0 < x.num.natAbs ∧ x.num.natAbs ≤ x.den ∧ x.den ≤ M) →
      (∀ x ∈ S, ∀ u : ℕ, 0 < u → u ≤ x.num.natAbs →
        ‖c x‖ ≤ D * dyadicFourierMajorant H x.den u) →
      (∑ y ∈ Finset.range W, ‖∑ x ∈ S, c x * rationalFourierPhase x^((s+y)/b)‖^(2*k)) ≤
        (W : ℝ) * (((Nat.log 2 M : ℝ) + 1)^(2*k) *
          (C * (M : ℝ)^ε * D^(2*k) * H^k))
        + (↑(b*M^(2*k) : ℕ) : ℝ) * (∑ x ∈ S, ‖c x‖)^(2*k) := by
  obtain ⟨T,C,hC,hAll⟩ := rational_frequency_all_bands_even_moment k hε
  refine ⟨T,C,hC,?_⟩
  intro M hM hMT S c H D b s W hH hD hb hDen hc
  classical
  let c' (x : ↥S) := c x
  let phase (x : ↥S) := rationalFourierPhase x
  let diag (f : Fin k ⊕ Fin k → ↥S) : Prop :=
    ∃ z : ℤ, (∑ i : Fin (2*k), signedRatTuple f i) = (z : ℚ)
  have hOff : ∀ f, ¬diag f → ∃ q : ℕ, 0 < q ∧ q ≤ M^(2*k) ∧
      (tupleFourierPhase phase f)^q = 1 ∧ tupleFourierPhase phase f ≠ 1 := by
    intro f hf
    obtain ⟨q,hq,hqM,z,hz⟩ := signedTuple_denominator_bound (fun x hx => (hDen x hx).2.2) f
    rw [tuple_phase_is_rational]
    exact ⟨q,hq,hqM,rationalFourierPhase_root _ q z hz,rationalFourierPhase_ne_one _ hf⟩
  have hSplit := Fourier_even_moment_split c' phase (fun x => rationalFourierPhase_unit x)
    b (M^(2*k)) s W k hb diag hOff
  have hLift : ∀ f ∈ Finset.univ.filter diag, signedRatTuple f ∈
      rationalMomentTuples (2*k) (symmetricFrequencies S) := by
    intro f hf
    exact mem_rationalMomentTuples.mpr ⟨fun i =>
      mem_symmetricFrequencies_sign (f ((slotEquiv k).symm i)).property _,
      (Finset.mem_filter.mp hf).2⟩
  let signedC (i : Fin (2*k)) (x : ℚ) : ℂ :=
    if rationalSign ((slotEquiv k).symm i) x ∈ S then c (rationalSign ((slotEquiv k).symm i) x) else 0
  have hSignedNorm : ∀ f : Fin k ⊕ Fin k → ↥S,
      ‖tupleFourierCoeff c' f‖ = ∏ i : Fin (2*k), ‖signedC i (signedRatTuple f i)‖ := by
    intro f
    rw [tupleFourierCoeff, norm_prod]
    apply Finset.prod_equiv (slotEquiv k) (by simp)
    intro j hj
    have hh := (f j).property
    simp only [signedC, signedRatTuple, Equiv.symm_apply_apply, rationalSign_involutive,
      ite_eq_left hh, c']
    cases j <;> simp [signedFourierValue]
  have hSymDen : ∀ x ∈ symmetricFrequencies S,
      0 < x.num.natAbs ∧ x.num.natAbs ≤ x.den ∧ x.den ≤ M := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hDen x hx
    · obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      simpa only [Rat.neg_den,Rat.neg_num,Int.natAbs_neg] using hDen y hy
  have hSignedC : ∀ i, ∀ x ∈ symmetricFrequencies S, ∀ u : ℕ, 0 < u → u ≤ x.num.natAbs →
      ‖signedC i x‖ ≤ D * dyadicFourierMajorant H x.den u := by
    intro i x hx u hu huX
    by_cases hh : rationalSign ((slotEquiv k).symm i) x ∈ S
    · simp only [signedC, ite_eq_left hh]
      have hu' : u ≤ (rationalSign ((slotEquiv k).symm i) x).num.natAbs := by
        simpa only [rationalSign_abs_num] using huX
      simpa only [rationalSign_den] using hc _ hh u hu hu'
    · change ‖if rationalSign ((slotEquiv k).symm i) x ∈ S then
          c (rationalSign ((slotEquiv k).symm i) x) else 0‖ ≤ _
      rw [ite_eq_right hh, norm_zero]
      exact mul_nonneg hD (div_nonneg (le_min hH (by positivity)) (by positivity))
  have hDiagBound : (∑ f ∈ Finset.univ.filter diag, ‖tupleFourierCoeff c' f‖) ≤
      ((Nat.log 2 M : ℝ) + 1)^(2*k) * (C * (M : ℝ)^ε * D^(2*k) * H^k) := by
    refine le_trans ?_ (hAll M hM hMT _ H D hH hD hSymDen signedC hSignedC)
    exact Finset.sum_le_sum_of_injOn signedRatTuple (signedRatTuple_injective k S).injOn
      (Finset.image_subset_iff.mpr hLift)
      (fun f _ => le_of_eq (hSignedNorm f))
      (fun _ _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  have hCoeff : (∑ x : ↥S, ‖c' x‖) = ∑ x ∈ S, ‖c x‖ := by
    exact Finset.sum_coe_sort S (fun x : ℚ => ‖c x‖)
  have hVal : ∀ y : ℕ, (∑ x : ↥S, c' x * phase x^((s+y)/b)) =
      ∑ x ∈ S, c x * rationalFourierPhase x^((s+y)/b) := by
    intro y
    exact Finset.sum_coe_sort S (fun x : ℚ => c x * rationalFourierPhase x ^ ((s+y)/b))
  simp_rw [hCoeff, hVal] at hSplit
  exact hSplit.trans (add_le_add (mul_le_mul_of_nonneg_left hDiagBound (by positivity)) (le_refl _))

#print axioms rational_fourier_even_moment_bound

end GreavesFinite

#print axioms GreavesFinite.rationalSign_involutive

#print axioms GreavesFinite.rationalSign_den

#print axioms GreavesFinite.rationalSign_abs_num

#print axioms GreavesFinite.rationalFourierPhase_neg

#print axioms GreavesFinite.rationalSign_phase

#print axioms GreavesFinite.rational_phase_sum

#print axioms GreavesFinite.signedRatTuple_injective

#print axioms GreavesFinite.tuple_phase_is_rational

#print axioms GreavesFinite.rational_sum_integer_of_den_dvd

#print axioms GreavesFinite.signedTuple_denominator_bound

#print axioms GreavesFinite.mem_symmetricFrequencies_sign
