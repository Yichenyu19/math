import GreavesDyadicDiagonalCount

namespace GreavesFinite

open Finset
open scoped BigOperators

private theorem reverse_numerator_sum {n : ℕ} (v : Fin n → ℕ) (a : Fin n → ℤ) :
    (∑ i : Fin n, (a i.rev : ℚ) / (v i.rev : ℚ)) =
      ∑ i : Fin n, (a i : ℚ) / (v i : ℚ) :=
  Finset.sum_equiv Fin.revPerm (by simp) (by intros; rfl)

/-- Reversing all coordinates is a bijection of the actual finite sets. -/
theorem dyadicDiagonal_card_reverse {n : ℕ} (v U : Fin n → ℕ) :
    (dyadicDiagonal (fun i => v i.rev) (fun i => U i.rev)).card =
      (dyadicDiagonal v U).card := by
  classical
  have hmem : ∀ a : Fin n → ℤ, a ∈ dyadicDiagonal (fun i => v i.rev) (fun i => U i.rev) ↔
      (fun i => a i.rev) ∈ dyadicDiagonal v U := by
    intro a
    rw [mem_dyadicDiagonal, mem_dyadicDiagonal]
    constructor
    · rintro ⟨hBox, hReduced, z, hz⟩
      refine ⟨fun j => ?_, fun j => ?_, z, ?_⟩
      · simpa using hBox j.rev
      · simpa using hReduced j.rev
      · have he := reverse_numerator_sum (fun i => v i.rev) a
        simp only [Fin.rev_rev] at he
        exact he.trans hz
    · rintro ⟨hBox, hReduced, z, hz⟩
      refine ⟨fun j => ?_, fun j => ?_, z, ?_⟩
      · simpa using hBox j.rev
      · simpa using hReduced j.rev
      · have he := reverse_numerator_sum (fun i => v i.rev) a
        simp only [Fin.rev_rev] at he
        exact he.symm.trans hz
  apply Finset.card_bij (fun a _ i => a i.rev)
  · intro a ha
    exact (hmem a).mp ha
  · intro a ha b hb he
    funext i
    simpa using congrFun he (i.rev)
  · intro a ha
    refine ⟨fun i => a i.rev, (hmem _).2 ?_, ?_⟩
    · simpa using ha
    · funext i
      simp

theorem earlierLCM_pos {n : ℕ} (v : Fin n → ℕ) (hv : ∀ j, 0 < v j) (k : ℕ) :
    0 < earlierLCM v k :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun j _ => (hv j).ne'))

theorem earlierGrowth_pos {n : ℕ} (v : Fin n → ℕ) (hv : ∀ j, 0 < v j) (k : ℕ) :
    0 < earlierGrowth v k := by
  unfold earlierGrowth
  split
  · unfold denominatorGrowth
    have hD := earlierLCM_pos v hv k
    exact Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos hD (hv _)) (Nat.dvd_lcm_left ..)) hD
  · decide

theorem laterLCM_reverse_eq_earlier {n : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    laterLCM (fun j => v j.rev) i.val = earlierLCM v i.rev.val := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j hj
    have hji : i < j := (Finset.mem_filter.mp hj).2
    apply Finset.dvd_lcm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr hji⟩
  · apply Finset.lcm_dvd
    intro j hj
    have hji : j < i.rev := (Finset.mem_filter.mp hj).2
    have hRev : i < j.rev := by
      simpa using (Fin.rev_lt_rev.mpr hji : i.rev.rev < j.rev)
    have h := Finset.dvd_lcm (s := laterPositions n i.val) (f := fun k : Fin n => v k.rev)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j.rev, hRev⟩ :
        j.rev ∈ laterPositions n i.val)
    simpa only [laterLCM, Fin.rev_rev] using h

theorem laterGrowth_reverse_eq_earlier {n : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    laterGrowth (fun j => v j.rev) i.val = earlierGrowth v i.rev.val := by
  simp only [laterGrowth, earlierGrowth, dite_eq_left i.isLt, dite_eq_left i.rev.isLt]
  exact congrArg (fun D => denominatorGrowth D (v i.rev)) (laterLCM_reverse_eq_earlier v i)

private theorem box_width {n : ℕ} (U : Fin n → ℕ) (i : Fin n) :
    boxHi U i.val - boxLo U i.val = (↑(4 * U i : ℕ) : ℤ) := by
  simp only [boxLo, boxHi, dite_eq_left i.isLt, Nat.cast_mul, Nat.cast_ofNat]
  ring

def dyadicBudget (u e : ℕ) : ℕ := 4 * u / e + 1

theorem dyadicDiagonal_card_forward_fin {n : ℕ} (v U : Fin n → ℕ) (hv : ∀ i, 0 < v i) :
    (dyadicDiagonal v U).card ≤ ∏ i : Fin n, dyadicBudget (U i) (laterGrowth v i.val) := by
  have h := dyadicDiagonal_card_forward v U hv
  rw [← Fin.prod_univ_eq_prod_range] at h
  refine h.trans_eq (Finset.prod_congr rfl (fun i _ => ?_))
  rw [box_width, ← Int.natCast_ediv, ← Int.natCast_succ, Int.toNat_natCast]
  rfl

/-- The backward product bound on the same finite diagonal. -/
theorem dyadicDiagonal_card_backward_fin {n : ℕ} (v U : Fin n → ℕ) (hv : ∀ i, 0 < v i) :
    (dyadicDiagonal v U).card ≤ ∏ i : Fin n, dyadicBudget (U i) (earlierGrowth v i.val) := by
  rw [← dyadicDiagonal_card_reverse v U]
  refine (dyadicDiagonal_card_forward_fin (fun i => v i.rev) (fun i => U i.rev)
    (fun i => hv i.rev)).trans_eq ?_
  exact Finset.prod_equiv Fin.revPerm (by simp) (fun i _ => by
    rw [laterGrowth_reverse_eq_earlier]
    rfl)

private def remainingPositions (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun j => k ≤ j.val)

private def remainingLCM {n : ℕ} (v : Fin n → ℕ) (k : ℕ) :=
  (remainingPositions n k).lcm v

private theorem remainingLCM_succ {n : ℕ} (v : Fin n → ℕ) (k : ℕ) :
    remainingLCM v (k+1) = laterLCM v k := rfl

private theorem laterGrowth_mul_remainingLCM {n : ℕ} (v : Fin n → ℕ) (k : ℕ) (hk : k < n) :
    laterGrowth v k * remainingLCM v (k+1) = remainingLCM v k := by
  have hs : remainingPositions n k = insert (⟨k, hk⟩ : Fin n) (remainingPositions n (k+1)) := by
    ext j
    simp only [remainingPositions, Finset.mem_filter, Finset.mem_insert, Finset.mem_univ,
      true_and, Fin.ext_iff]
    omega
  rw [remainingLCM_succ, laterGrowth, dite_eq_left hk, denominatorGrowth_mul, remainingLCM, hs,
    Finset.lcm_insert]
  exact Nat.lcm_comm ..

/-- The forward growth factors of the concrete finite positions telescope
    to the least common multiple of all denominators. -/
theorem laterGrowth_prod_eq_total_lcm {n : ℕ} (v : Fin n → ℕ) :
    (∏ i : Fin n, laterGrowth v i.val) = (Finset.univ : Finset (Fin n)).lcm v := by
  have hStep : ∀ k ≤ n, (∏ i ∈ Finset.range k, laterGrowth v i) *
      remainingLCM v k = remainingLCM v 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, mul_assoc, laterGrowth_mul_remainingLCM v k (by omega)]
      exact ih (by omega)
  have hStart : remainingPositions n 0 = Finset.univ := by simp [remainingPositions]
  have hEnd : remainingPositions n n = ∅ := by
    ext j
    simp [remainingPositions, Nat.not_le.mpr j.isLt]
  have h := hStep n (le_refl n)
  rw [← Fin.prod_univ_eq_prod_range] at h
  simpa [remainingLCM, hStart, hEnd] using h

theorem earlierGrowth_prod_eq_total_lcm {n : ℕ} (v : Fin n → ℕ) :
    (∏ i : Fin n, earlierGrowth v i.val) = (Finset.univ : Finset (Fin n)).lcm v := by
  have hrev : (∏ i : Fin n, laterGrowth (fun j => v j.rev) i.val) =
      ∏ i : Fin n, earlierGrowth v i.val :=
    Finset.prod_equiv Fin.revPerm (by simp) (fun i _ => laterGrowth_reverse_eq_earlier v i)
  rw [← hrev, laterGrowth_prod_eq_total_lcm]
  exact Nat.dvd_antisymm
    (Finset.lcm_dvd (fun j _ => Finset.dvd_lcm (Finset.mem_univ j.rev)))
    (Finset.lcm_dvd (fun j _ => by
      simpa using (Finset.dvd_lcm (f := fun k => v k.rev) (Finset.mem_univ j.rev))))

private theorem denominator_total_split {n : ℕ} (v : Fin n → ℕ) (i : Fin n) :
    (Finset.univ : Finset (Fin n)).lcm v =
      ((earlierLCM v i.val).lcm (laterLCM v i.val)).lcm (v i) := by
  apply Nat.dvd_antisymm
  · apply Finset.lcm_dvd
    intro j _
    rcases lt_trichotomy j i with h | h | h
    · have hp : j ∈ earlierPositions n i.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      exact (Finset.dvd_lcm hp).trans ((Nat.dvd_lcm_left ..).trans (Nat.dvd_lcm_left ..))
    · subst j
      exact Nat.dvd_lcm_right ..
    · have hp : j ∈ laterPositions n i.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      exact (Finset.dvd_lcm hp).trans ((Nat.dvd_lcm_right ..).trans (Nat.dvd_lcm_left ..))
  · apply Nat.lcm_dvd _ (Finset.dvd_lcm (Finset.mem_univ i))
    exact Nat.lcm_dvd (Finset.lcm_mono (Finset.subset_univ _)) (Finset.lcm_mono (Finset.subset_univ _))

/-- On a nonempty actual diagonal the two growth factors at every
    coordinate multiply to a divisor of the corresponding denominator. -/
theorem actual_diagonal_growth_pair_dvd {n : ℕ} (v U : Fin n → ℕ) (hv : ∀ i, 0 < v i)
    (hDiag : (dyadicDiagonal v U).Nonempty) (i : Fin n) :
    earlierGrowth v i.val * laterGrowth v i.val ∣ v i := by
  obtain ⟨a, ha⟩ := hDiag
  obtain ⟨_, hReduced, z, hz⟩ := mem_dyadicDiagonal.mp ha
  let Q := (Finset.univ : Finset (Fin n)).lcm v
  let L := earlierLCM v i.val
  let R := laterLCM v i.val
  have hQ : 0 < Q := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun j _ => (hv j).ne'))
  have hL := earlierLCM_pos v hv i.val
  have hR := laterLCM_pos v hv i.val
  have hSplit : Q = (L.lcm R).lcm (v i) := denominator_total_split v i
  simp only [earlierGrowth, laterGrowth, dite_eq_left i.isLt]
  apply denominatorGrowth_pair_dvd hL hR (hv i)
  intro p hp
  by_contra! h
  have hqfac : Q.factorization p =
      max (max (L.factorization p) (R.factorization p)) ((v i).factorization p) := by
    rw [hSplit, Nat.factorization_lcm (Nat.lcm_pos hL hR).ne' (hv i).ne',
      Finsupp.sup_apply, Nat.factorization_lcm hL.ne' hR.ne', Finsupp.sup_apply]
  have hqi : (v i).factorization p = Q.factorization p := by rw [hqfac, max_eq_right h.le]
  have hexp : 0 < Q.factorization p := by omega
  obtain ⟨j, _, hji, hfac⟩ := rational_diagonal_no_single_max v a (Finset.mem_univ i)
    hQ hp (fun j hj => Finset.dvd_lcm hj) (fun j _ => (hReduced j).2) z hz hexp hqi
  rcases lt_or_gt_of_ne hji with hj | hj
  · have hLj : v j ∣ L :=
      Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩ : j ∈ earlierPositions n i.val)
    have hLeak := (Nat.factorization_le_iff_dvd (hv j).ne' hL.ne').2 hLj p
    omega
  · have hRj : v j ∣ R :=
      Finset.dvd_lcm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩ : j ∈ laterPositions n i.val)
    have hLeak := (Nat.factorization_le_iff_dvd (hv j).ne' hR.ne').2 hRj p
    omega

#print axioms dyadicDiagonal_card_reverse
#print axioms dyadicDiagonal_card_forward_fin
#print axioms dyadicDiagonal_card_backward_fin
#print axioms laterGrowth_prod_eq_total_lcm
#print axioms earlierGrowth_prod_eq_total_lcm
#print axioms actual_diagonal_growth_pair_dvd

end GreavesFinite

#print axioms GreavesFinite.reverse_numerator_sum

#print axioms GreavesFinite.box_width

#print axioms GreavesFinite.remainingLCM_succ

#print axioms GreavesFinite.laterGrowth_mul_remainingLCM

#print axioms GreavesFinite.denominator_total_split
