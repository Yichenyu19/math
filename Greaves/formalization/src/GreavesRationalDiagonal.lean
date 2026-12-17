import GreavesRetainedExceptional

namespace GreavesFinite

open Finset
open scoped BigOperators

/-- Increase in the least common multiple when one denominator is added. -/
def denominatorGrowth (rest v : ℕ) : ℕ := rest.lcm v / rest

theorem denominatorGrowth_mul (rest v : ℕ) :
    denominatorGrowth rest v * rest = rest.lcm v :=
  Nat.div_mul_cancel (Nat.dvd_lcm_left ..)

/-- If two completions have the same initial numerators, cancelling the
    denominators of the later terms forces a congruence at the next slot. -/
theorem denominatorGrowth_dvd_int {rest v : ℕ} (hr : 0 < rest) (a : ℤ)
    (h : (v : ℤ) ∣ (rest : ℤ) * a) :
    (denominatorGrowth rest v : ℤ) ∣ a := by
  have hn := Int.natAbs_dvd_natAbs.2 h
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hn
  have hl := Nat.lcm_dvd (Nat.dvd_mul_right rest a.natAbs) hn
  rw [← denominatorGrowth_mul rest v, Nat.mul_comm rest a.natAbs] at hl
  exact Int.natAbs_dvd_natAbs.1 (by simpa using Nat.dvd_of_mul_dvd_mul_right hr hl)

/-- The p-exponent in the growth factor is exactly the positive part of
    the difference of the old and new p-exponents. -/
theorem denominatorGrowth_factorization {rest v : ℕ} (hr : 0 < rest) (hv : 0 < v)
    (p : ℕ) :
    (denominatorGrowth rest v).factorization p = v.factorization p - rest.factorization p := by
  unfold denominatorGrowth
  rw [Nat.factorization_div (Nat.dvd_lcm_left ..),
    Nat.factorization_lcm hr.ne' hv.ne', Finsupp.tsub_apply, Finsupp.sup_apply]
  change max (rest.factorization p) (v.factorization p) - rest.factorization p = _
  omega

/-- No denominator has a unique maximal exponent on a diagonal. Under
    exactly this premise, the forward and backward growth factors have
    disjoint prime support and their product divides the denominator. -/
theorem denominatorGrowth_pair_dvd {left right v : ℕ}
    (hl : 0 < left) (hr : 0 < right) (hv : 0 < v)
    (hMajor : ∀ p, p.Prime → v.factorization p ≤ max (left.factorization p) (right.factorization p)) :
    denominatorGrowth left v * denominatorGrowth right v ∣ v := by
  have hLp : 0 < denominatorGrowth left v := by
    rw [denominatorGrowth]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos hl hv) (Nat.dvd_lcm_left ..)) hl
  have hRp : 0 < denominatorGrowth right v := by
    rw [denominatorGrowth]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.lcm_pos hr hv) (Nat.dvd_lcm_left ..)) hr
  apply (Nat.factorization_le_iff_dvd (Nat.mul_pos hLp hRp).ne' hv.ne').1
  rw [Nat.factorization_mul hLp.ne' hRp.ne']
  intro p
  rw [Finsupp.add_apply, denominatorGrowth_factorization hl hv,
    denominatorGrowth_factorization hr hv]
  by_cases hp : p.Prime
  · have h := hMajor p hp
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The suffix LCM, with denominator 1 for the empty suffix. -/
def denominatorLCM : List ℕ → ℕ
  | [] => 1
  | v :: vs => (denominatorLCM vs).lcm v

def suffixGrowth : List ℕ → List ℕ
  | [] => []
  | v :: vs => denominatorGrowth (denominatorLCM vs) v :: suffixGrowth vs

theorem suffixGrowth_prod (vs : List ℕ) : (suffixGrowth vs).prod = denominatorLCM vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [suffixGrowth, List.prod_cons, denominatorLCM, ih, denominatorGrowth_mul]

theorem denominatorLCM_append (vs ws : List ℕ) :
    denominatorLCM (vs ++ ws) = (denominatorLCM vs).lcm (denominatorLCM ws) := by
  induction vs with
  | nil => simp [denominatorLCM]
  | cons v vs ih =>
    simp only [List.cons_append, denominatorLCM, ih]
    calc
      _ = (denominatorLCM vs).lcm ((denominatorLCM ws).lcm v) := Nat.lcm_assoc ..
      _ = (denominatorLCM vs).lcm (v.lcm (denominatorLCM ws)) := by
        rw [Nat.lcm_comm (denominatorLCM ws) v]
      _ = _ := (Nat.lcm_assoc ..).symm

theorem denominatorLCM_reverse (vs : List ℕ) :
    denominatorLCM vs.reverse = denominatorLCM vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.reverse_cons, denominatorLCM_append, ih]
    simp [denominatorLCM, Nat.lcm_comm]

/-- Both products of growth factors telescope to the same total LCM. -/
theorem forward_backward_growth_prod (vs : List ℕ) :
    (suffixGrowth vs).prod = denominatorLCM vs ∧
      (suffixGrowth vs.reverse).prod = denominatorLCM vs :=
  ⟨suffixGrowth_prod vs, (suffixGrowth_prod vs.reverse).trans (denominatorLCM_reverse vs)⟩

/-- A rational diagonal cannot have a single maximum prime-power
    denominator. This is the cleared-denominator form; cancelling the
    greatest common divisor of each numerator and denominator is essential. -/
theorem cleared_diagonal_no_single_max {s : Finset τ} (v : τ → ℕ) (a : τ → ℤ)
    {Q p : ℕ} {i : τ} (hi : i ∈ s) (hQ : 0 < Q) (hp : p.Prime)
    (hMul : ∀ j ∈ s, v j ∣ Q)
    (hReduced : ∀ j ∈ s, (a j).natAbs.Coprime (v j))
    (hDiag : (Q : ℤ) ∣ ∑ j ∈ s, a j * (↑(Q / v j : ℕ) : ℤ))
    (hExp : 0 < Q.factorization p) (hMax : (v i).factorization p = Q.factorization p) :
    ∃ j ∈ s, j ≠ i ∧ Q.factorization p ≤ (v j).factorization p := by
  classical
  by_contra hUnique
  have hNon : ∀ j ∈ s.erase i, (v j).factorization p < Q.factorization p := by
    intro j hj
    obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hj
    exact lt_of_not_ge (fun h => hUnique ⟨j, hs, hne, h⟩)
  have hdvdQ : p ∣ Q := (hp.dvd_iff_one_le_factorization hQ.ne').2 (by omega)
  have hv : ∀ j ∈ s, 0 < v j := by
    intro j hj
    by_contra! he
    have hz : v j = 0 := by omega
    have hm := hMul j hj
    rw [hz, zero_dvd_iff] at hm
    omega
  have hquot : ∀ j ∈ s, 0 < Q / v j := by
    intro j hj
    exact Nat.div_pos (Nat.le_of_dvd hQ (hMul j hj)) (hv j hj)
  have hF : ∀ j ∈ s, (Q / v j).factorization p =
      Q.factorization p - (v j).factorization p := by
    intro j hj
    rw [Nat.factorization_div (hMul j hj), Finsupp.tsub_apply]
  have hOther : ∀ j ∈ s.erase i, (p : ℤ) ∣ a j * (↑(Q / v j : ℕ) : ℤ) := by
    intro j hj
    have hjS := (Finset.mem_erase.mp hj).2
    have hf := hF j hjS
    have hd : p ∣ Q / v j := (hp.dvd_iff_one_le_factorization (hquot j hjS).ne').2
      (by have := hNon j hj; omega)
    have hd' : (p : ℤ) ∣ (↑(Q / v j : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 hd
    exact dvd_mul_of_dvd_right hd' _
  have hSum : (p : ℤ) ∣ ∑ j ∈ s, a j * (↑(Q / v j : ℕ) : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.2 hdvdQ) hDiag
  rw [← Finset.sum_erase_add s (fun j => a j * (↑(Q / v j : ℕ) : ℤ)) hi] at hSum
  have hPart := Finset.dvd_sum hOther
  have hI : (p : ℤ) ∣ a i * (↑(Q / v i : ℕ) : ℤ) := by
    have h := Int.dvd_sub hSum hPart
    simpa using h
  have hI' := Int.natAbs_dvd_natAbs.2 hI
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at hI'
  have hNoQ : ¬ p ∣ Q / v i := by
    rw [hp.dvd_iff_one_le_factorization (hquot i hi).ne', hF i hi, hMax]
    omega
  have hNum : p ∣ (a i).natAbs := (hp.dvd_mul.mp hI').resolve_right hNoQ
  have hDen : p ∣ v i := (hp.dvd_iff_one_le_factorization (hv i hi).ne').2 (by omega)
  have hG := Nat.dvd_gcd hNum hDen
  rw [hReduced i hi] at hG
  exact hp.not_dvd_one hG

#print axioms denominatorGrowth_dvd_int
#print axioms denominatorGrowth_pair_dvd
#print axioms forward_backward_growth_prod
#print axioms cleared_diagonal_no_single_max

private theorem rat_mul_div_nat_of_dvd {v Q : ℕ} (hv : 0 < v) (h : v ∣ Q) (a : ℤ) :
    (Q : ℚ) * ((a : ℚ) / (v : ℚ)) = (a : ℚ) * (↑(Q / v : ℕ) : ℚ) := by
  have hn : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
  have hquot : (Q : ℚ) / (v : ℚ) = (↑(Q / v : ℕ) : ℚ) := by
    apply (div_eq_iff hn).2
    exact_mod_cast (Nat.div_mul_cancel h).symm
  rw [← hquot]
  ring

/-- Clearing denominators for an actual rational diagonal with signed
    numerators. -/
theorem rational_diagonal_clears {s : Finset τ} (v : τ → ℕ) (a : τ → ℤ)
    {Q : ℕ} (hQ : 0 < Q) (hMul : ∀ j ∈ s, v j ∣ Q) (z : ℤ)
    (hDiag : (∑ j ∈ s, (a j : ℚ) / (v j : ℚ)) = (z : ℚ)) :
    (Q : ℤ) ∣ ∑ j ∈ s, a j * (↑(Q / v j : ℕ) : ℤ) := by
  have hcast : ∀ j ∈ s, (Q : ℚ) * ((a j : ℚ) / (v j : ℚ)) =
      (a j : ℚ) * (↑(Q / v j : ℕ) : ℚ) := by
    intro j hj
    have hm := hMul j hj
    by_cases hv : 0 < v j
    · exact rat_mul_div_nat_of_dvd hv hm _
    · have hn : v j = 0 := by omega
      rw [hn, zero_dvd_iff] at hm
      omega
  have hh : (Q : ℚ) * (z : ℚ) =
      ∑ j ∈ s, (a j : ℚ) * (↑(Q / v j : ℕ) : ℚ) := by
    rw [← hDiag, Finset.mul_sum]
    exact Finset.sum_congr rfl hcast
  refine ⟨z, ?_⟩
  have hh' : (↑(∑ j ∈ s, a j * (↑(Q / v j : ℕ) : ℤ)) : ℚ) =
      (↑((Q : ℤ) * z) : ℚ) := by
    push_cast
    exact hh.symm
  exact_mod_cast hh'

theorem rational_diagonal_no_single_max {s : Finset τ} (v : τ → ℕ) (a : τ → ℤ)
    {Q p : ℕ} {i : τ} (hi : i ∈ s) (hQ : 0 < Q) (hp : p.Prime)
    (hMul : ∀ j ∈ s, v j ∣ Q)
    (hReduced : ∀ j ∈ s, (a j).natAbs.Coprime (v j))
    (z : ℤ) (hDiag : (∑ j ∈ s, (a j : ℚ) / (v j : ℚ)) = (z : ℚ))
    (hExp : 0 < Q.factorization p) (hMax : (v i).factorization p = Q.factorization p) :
    ∃ j ∈ s, j ≠ i ∧ Q.factorization p ≤ (v j).factorization p :=
  cleared_diagonal_no_single_max v a hi hQ hp hMul hReduced
    (rational_diagonal_clears v a hQ hMul z hDiag) hExp hMax

/-- The current numerator of any two completions with identical prefix
    is the same modulo the suffix's growth factor. Their difference
    equation is an integer-valued rational sum over the current slot
    and suffix, with no contribution from the already fixed prefix. -/
theorem rational_completion_same_residue {s : Finset τ} {D v : ℕ} (hD : 0 < D) (hv : 0 < v)
    (denom : τ → ℕ) (a b : ℤ) (c : τ → ℤ) (z : ℤ)
    (hDiv : ∀ j ∈ s, denom j ∣ D)
    (hDiag : ((a : ℚ) - b) / (v : ℚ) + ∑ j ∈ s, (c j : ℚ) / (denom j : ℚ) = (z : ℚ)) :
    a % (denominatorGrowth D v : ℤ) = b % (denominatorGrowth D v : ℤ) := by
  let z₀ : ℤ := ∑ j ∈ s, c j * (↑(D / denom j : ℕ) : ℤ)
  have hz₀ : (D : ℚ) * ∑ j ∈ s, (c j : ℚ) / (denom j : ℚ) = (z₀ : ℚ) := by
    rw [Finset.mul_sum]
    dsimp [z₀]
    push_cast
    apply Finset.sum_congr rfl
    intro j hj
    have hh := hDiv j hj
    have hpos : 0 < denom j := by
      by_contra! h
      have hzero : denom j = 0 := by omega
      rw [hzero, zero_dvd_iff] at hh
      omega
    exact rat_mul_div_nat_of_dvd hpos hh _
  have h1 : (D : ℚ) * (((a : ℚ) - b) / (v : ℚ)) + (z₀ : ℚ) = (D : ℚ) * (z : ℚ) := by
    rw [← hz₀, ← mul_add, hDiag]
  have h2 : (D : ℚ) * ((a : ℚ) - b) / (v : ℚ) = (D : ℚ) * (z : ℚ) - (z₀ : ℚ) := by
    rw [← mul_div_assoc] at h1
    linarith
  have h3 := (div_eq_iff (show (v : ℚ) ≠ 0 by exact_mod_cast hv.ne')).1 h2
  have hI : (v : ℤ) ∣ (D : ℤ) * (a - b) := by
    refine ⟨(D : ℤ) * z - z₀, ?_⟩
    rw [mul_comm (v : ℤ)]
    exact_mod_cast h3
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2
    (Int.emod_eq_zero_of_dvd (denominatorGrowth_dvd_int hD (a - b) hI))

#print axioms rational_diagonal_no_single_max
#print axioms rational_completion_same_residue

/-- The numerical inequality used after taking the geometric mean of
    numerator counts in the two orderings. -/
theorem two_order_local_sqrt_bound {e f u V : ℝ}
    (he : 1 ≤ e) (hf : 1 ≤ f) (hu : 1 ≤ u) (huV : u ≤ V) (hef : e * f ≤ V) :
    Real.sqrt ((e + u) * (f + u)) ≤ 2 * Real.sqrt (V * u) := by
  have hV0 : 0 ≤ V := by linarith
  have huu : 0 ≤ u := by linarith
  have h₁ : e ≤ V := by
    have hm := mul_le_mul_of_nonneg_left hf (show 0 ≤ e by linarith)
    linarith
  have h₂ : f ≤ V := by
    have hm := mul_le_mul_of_nonneg_right he (show 0 ≤ f by linarith)
    linarith
  have hA : 0 ≤ (e + u) * (f + u) := by
    apply mul_nonneg <;> linarith
  have hB : 0 ≤ V * u := mul_nonneg hV0 huu
  have hC : (e + u) * (f + u) ≤ 4 * (V * u) := by
    have hEU := mul_le_mul_of_nonneg_right h₁ huu
    have hFU := mul_le_mul_of_nonneg_right h₂ huu
    have hUU := mul_le_mul_of_nonneg_right huV huu
    have hVU := mul_le_mul_of_nonneg_left hu hV0
    nlinarith only [hef, hEU, hFU, hUU, hVU]
  calc
    _ ≤ Real.sqrt (4 * (V * u)) := Real.sqrt_le_sqrt hC
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h4]

/-- Geometric balancing against the Fourier coefficient cutoff. -/
theorem two_order_geometric_balance {V U H : ℝ}
    (hV : 0 < V) (hU : 0 < U) (hH : 0 ≤ H) :
    Real.sqrt (V * U) * min H (V / U) / V ≤ Real.sqrt H := by
  have hv : 0 ≤ V * U := by positivity
  let r := V / U
  have hr : 0 < r := by dsimp [r]; positivity
  have he : Real.sqrt (V * U) = U * Real.sqrt r := calc
    _ = Real.sqrt (U^2 * r) := by
      congr 1
      dsimp [r]
      field_simp
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hU.le]
  have hroot : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hm : (min H r) ^ 2 ≤ H * r := by
    rcases le_total H r with hh | hh
    · rw [min_eq_left hh, pow_two]
      exact mul_le_mul_of_nonneg_left hh hH
    · rw [min_eq_right hh, pow_two]
      exact mul_le_mul_of_nonneg_right hh hr.le
  have hmin : min H r ≤ Real.sqrt H * Real.sqrt r := by
    have h := Real.sqrt_le_sqrt hm
    simpa [Real.sqrt_sq (le_min hH hr.le), Real.sqrt_mul hH] using h
  apply (div_le_iff₀ hV).2
  rw [he]
  have hh := mul_le_mul_of_nonneg_left hmin (show 0 ≤ U * Real.sqrt r by positivity)
  have hR : U * r = V := by dsimp [r]; field_simp
  calc
    _ ≤ U * Real.sqrt r * (Real.sqrt H * Real.sqrt r) := hh
    _ = (Real.sqrt H) * (U * (Real.sqrt r)^2) := by ring
    _ = _ := by rw [Real.sq_sqrt hr.le, hR]

#print axioms two_order_local_sqrt_bound
#print axioms two_order_geometric_balance

end GreavesFinite

#print axioms GreavesFinite.rat_mul_div_nat_of_dvd
