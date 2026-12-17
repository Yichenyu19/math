import GreavesMertensProduct

/-!
# R36 frequency majorants on the actual primes

These explicit bounds on exponentially weighted Bernoulli odds supply the
small-atom prefix and large-atom suffix estimates used by the signed
kernel tightness argument. They are uniform under arbitrary prime deletion.
-/

open Finset Real
open scoped BigOperators Nat.Prime

namespace GreavesMertens

/-- Logarithmic position of an actual prime. -/
noncomputable def primePosition (D : ℝ) (p : ℕ) : ℝ := log (p : ℝ) / log D

/-- Upper constant for the log-prime sum with p-1 in the denominator. -/
noncomputable def predConstant : ℝ := mertensConstant + 4*log 4

theorem logPrimePred_upper {y : ℝ} (hy : 2 ≤ y) :
    (∑ p ∈ Nat.primesLE ⌊y⌋₊, log (p : ℝ)/((p : ℝ)-1)) ≤ log y + predConstant := by
  have hm := (abs_le.mp (mertens_first hy)).2
  have hp := log_prime_pred_sub_le ⌊y⌋₊
  unfold logPrimeSum at hm
  unfold predConstant
  linarith only [hm,hp]

/-- Uniform prefix constant. -/
noncomputable def frequencyPrefixConstant : ℝ :=
  exp 1 * (1+predConstant/log 2)

/-- The prefix estimate used in R36 prime.tex. The set S need not include
all primes, and may be thinned in any manner. -/
theorem frequency_prefix (D : ℝ) (S : Finset ℕ) (η : ℕ → ℝ)
    (hD : 2 ≤ D) (hS : S ⊆ Nat.primesLE ⌊D⌋₊)
    (hη : ∀ p ∈ S, η p ≤ exp (primePosition D p)/((p : ℝ)-1))
    {u : ℝ} (hu : 0 < u) :
    (∑ p ∈ S.filter (fun p => primePosition D p ≤ u), η p * primePosition D p) ≤
      frequencyPrefixConstant * u := by
  let Y := exp (u*log D)
  let Q := S.filter (fun p => primePosition D p ≤ u)
  have hD₀ : 0 ≤ D := by linarith
  have hDl : 0 < log D := log_pos (by linarith)
  have hlog₂ : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hC₀ : 0 ≤ predConstant := by unfold predConstant mertensConstant; positivity
  have hY₀ : 0 ≤ Y := (exp_pos _).le
  have hlogY : log Y = u*log D := log_exp _
  have hQ : Q ⊆ Nat.primesLE ⌊Y⌋₊ := by
    intro p hp
    obtain ⟨hpS,hpos⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hP⟩ := Nat.mem_primesLE.mp (hS hpS)
    have hh : log (p : ℝ) ≤ u*log D := (div_le_iff₀ hDl).mp hpos
    have hpy : (p : ℝ) ≤ Y := by
      simpa only [Y,exp_log (Nat.cast_pos.mpr hP.pos)] using Real.exp_le_exp.mpr hh
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hpy,hP⟩
  by_cases hY : 2 ≤ Y
  · have hstep (p : ℕ) (hp : p ∈ Q) :
        η p * primePosition D p ≤ (exp 1/log D) * (log (p : ℝ)/((p : ℝ)-1)) := by
      obtain ⟨hpS,_⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpD,hP⟩ := Nat.mem_primesLE.mp (hS hpS)
      have hp₁ : (1 : ℝ) < p := by exact_mod_cast hP.one_lt
      have hl : 0 ≤ primePosition D p := div_nonneg (log_natCast_nonneg p) hDl.le
      have hl' : primePosition D p ≤ 1 := by
        apply (div_le_one hDl).mpr
        exact log_le_log (Nat.cast_pos.mpr hP.pos) ((Nat.le_floor_iff hD₀).mp hpD)
      calc
        _ ≤ (exp (primePosition D p)/((p : ℝ)-1))*primePosition D p :=
          mul_le_mul_of_nonneg_right (hη p hpS) hl
        _ ≤ (exp 1/((p : ℝ)-1))*primePosition D p :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hl') (sub_nonneg.mpr hp₁.le)) hl
        _ = _ := by unfold primePosition; ring
    have hYlog : log 2 ≤ u*log D := by
      rw [← hlogY]
      exact log_le_log (by norm_num) hY
    have hinv : 1 / log D ≤ u / log 2 := by
      rw [div_le_div_iff₀ hDl hlog₂]
      simpa only [one_mul] using hYlog
    change (∑ p ∈ Q, η p * primePosition D p) ≤ _
    calc
      _ ≤ ∑ p ∈ Q, (exp 1/log D)*(log (p : ℝ)/((p : ℝ)-1)) := Finset.sum_le_sum hstep
      _ = (exp 1/log D)*(∑ p ∈ Q, log (p : ℝ)/((p : ℝ)-1)) := by rw [Finset.mul_sum]
      _ ≤ (exp 1/log D)*(∑ p ∈ Nat.primesLE ⌊Y⌋₊, log (p : ℝ)/((p : ℝ)-1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum_of_subset_of_nonneg hQ (fun p hp _ =>
          div_nonneg (log_natCast_nonneg p)
            (sub_nonneg.mpr (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)))
      _ ≤ (exp 1/log D)*(u*log D + predConstant) :=
        mul_le_mul_of_nonneg_left (by rw [←hlogY]; exact logPrimePred_upper hY) (by positivity)
      _ = exp 1 * (u + predConstant*(1/log D)) := by field_simp [hDl.ne']
      _ ≤ exp 1 * (u + predConstant*(u/log 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hinv hC₀)) (exp_nonneg _)
      _ = _ := by unfold frequencyPrefixConstant; ring
  · have he : Q = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hpY,hP⟩ := Nat.mem_primesLE.mp (hQ hp)
      exact hY ((Nat.cast_le.mpr hP.two_le).trans ((Nat.le_floor_iff hY₀).mp hpY))
    change (∑ p ∈ Q, η p * primePosition D p) ≤ _
    rw [he, Finset.sum_empty]
    unfold frequencyPrefixConstant
    positivity

private theorem reciprocalPrimeSum_sub_eq_band {x y : ℝ} (h : x ≤ y) :
    reciprocalPrimeSum y - reciprocalPrimeSum x = bandMass x y := by
  have hsub : Nat.primesLE ⌊x⌋₊ ⊆ Nat.primesLE ⌊y⌋₊ := by
    intro p hp
    obtain ⟨hle,hP⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_le_floor h),hP⟩
  have hh := Finset.sum_sdiff (f := fun p : ℕ => 1/(p : ℝ)) hsub
  unfold reciprocalPrimeSum bandMass primeBand
  linarith only [hh]

private theorem primeSquareReciprocal_le (S : Finset ℕ) (hP : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, 1/(p : ℝ)^2 ≤ (2*log 4)/log 2 := by
  have hlog₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have h₂ (p : ℕ) (hp : p ∈ S) : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
  have hh := prime_log_sq_tail S (w := (2:ℝ)) (by norm_num) hP h₂
  apply (le_div_iff₀ hlog₂).mpr
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum ?_).trans (hh.trans_eq (by ring))
  intro p hp
  calc
    _ = log 2/(p : ℝ)^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (log_le_log (by norm_num : (0:ℝ) < 2) (h₂ p hp)) (sq_nonneg _)

/-- Global excess of the modified odds over 1/p. This last constant is
independent of D, thresholds, and the surviving subfamily. -/
noncomputable def frequencyExcessConstant : ℝ :=
  4 * (1 + mertensConstant/log 2) + 2*((2*log 4)/log 2)

private theorem eta_pointwise_excess {D : ℝ} (hD : 2 ≤ D) {p : ℕ}
    (hP : p.Prime) (hPD : (p : ℝ) ≤ D) {η : ℝ}
    (hη : η ≤ exp (primePosition D p)/((p : ℝ)-1)) :
    η ≤ 1/(p : ℝ) + 4*(primePosition D p/(p : ℝ)) + 2*(1/(p : ℝ)^2) := by
  let x := primePosition D p
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hP.two_le
  have hp₁ : (0 : ℝ) < (p : ℝ)-1 := by linarith
  have hp₀ : (0 : ℝ) < p := by linarith
  have hlogD : 0 < log D := log_pos (by linarith)
  have hx : 0 ≤ x := div_nonneg (log_natCast_nonneg _) hlogD.le
  have hx' : x ≤ 1 := (div_le_one hlogD).mpr (log_le_log hp₀ hPD)
  have he := (le_abs_self (exp x-1)).trans (Real.abs_exp_sub_one_le (by rwa [abs_of_nonneg hx]))
  rw [abs_of_nonneg hx] at he
  have hd : 1/((p : ℝ)-1) ≤ 2/(p : ℝ) := by
    field_simp [hp₀.ne',hp₁.ne']
    linarith only [hp₂]
  have hd' : 1/((p : ℝ)-1)-1/(p : ℝ) ≤ 2/(p : ℝ)^2 := by
    field_simp [hp₀.ne',hp₁.ne']
    nlinarith only [hp₂,mul_nonneg hp₀.le (show 0≤(p : ℝ)-2 by linarith)]
  calc
    _ ≤ exp x / ((p : ℝ)-1) := hη
    _ = 1/(p : ℝ) + (1/((p : ℝ)-1)-1/(p : ℝ)) + (exp x-1)*(1/((p : ℝ)-1)) := by ring
    _ ≤ 1/(p : ℝ)+2/(p : ℝ)^2 + (2*x)*(2/(p : ℝ)) := by
      apply add_le_add (add_le_add le_rfl hd')
      exact mul_le_mul he hd (by positivity) (by positivity)
    _ = _ := by ring

theorem frequency_excess_sum (D : ℝ) (S : Finset ℕ) (η : ℕ → ℝ)
    (hD : 2 ≤ D) (hS : S ⊆ Nat.primesLE ⌊D⌋₊)
    (hη : ∀ p ∈ S, η p ≤ exp (primePosition D p)/((p : ℝ)-1)) :
    (∑ p ∈ S, η p) ≤ (∑ p ∈ S, 1/(p : ℝ)) + frequencyExcessConstant := by
  have hD₀ : 0 ≤ D := by linarith
  have hlogD := log_pos (show 1 < D by linarith)
  have hlog₂ := log_pos (show (1:ℝ) < 2 by norm_num)
  have hF (p : ℕ) (hp : p ∈ S) := Nat.mem_primesLE.mp (hS hp)
  have h₂ := primeSquareReciprocal_le S (fun p hp => (hF p hp).2)
  have h₁ : ∑ p ∈ S, primePosition D p/(p : ℝ) ≤ 1+mertensConstant/log 2 := by
    have hC₀ : 0 ≤ mertensConstant := by unfold mertensConstant; positivity
    calc
      _ = (∑ p ∈ S, log (p : ℝ)/(p : ℝ))/log D := by
        rw [div_eq_mul_inv,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro p _
        unfold primePosition
        ring
      _ ≤ logPrimeSum D/log D := by
        apply div_le_div_of_nonneg_right _ hlogD.le
        exact Finset.sum_le_sum_of_subset_of_nonneg hS fun p hp _ =>
          div_nonneg (log_natCast_nonneg p) (Nat.cast_nonneg _)
      _ ≤ (log D+mertensConstant)/log D :=
        div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (mertens_first hD)).2]) hlogD.le
      _ = 1+mertensConstant/log D := by rw [add_div,div_self hlogD.ne']
      _ ≤ _ := add_le_add le_rfl (div_le_div_of_nonneg_left hC₀ hlog₂ (log_le_log (by norm_num) hD))
  calc
    _ ≤ ∑ p ∈ S, (1/(p : ℝ) + 4*(primePosition D p/(p : ℝ)) + 2*(1/(p : ℝ)^2)) :=
      Finset.sum_le_sum fun p hp => eta_pointwise_excess hD (hF p hp).2
        ((Nat.le_floor_iff hD₀).mp (hF p hp).1) (hη p hp)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
      unfold frequencyExcessConstant
      have hm₁ := mul_le_mul_of_nonneg_left h₁ (show (0 : ℝ) ≤ 4 by norm_num)
      have hm₂ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℝ) ≤ 2 by norm_num)
      linarith only [hm₁,hm₂]

noncomputable def frequencySuffixConstant : ℝ :=
  exp (2*(frequencyExcessConstant+2*reciprocalConstant))

/-- The large-atom factor in the R36 Fourier estimate: the reciprocal
prime mass costs at most log(1/u)+O(1), leading to the exact exponent 2. -/
theorem frequency_suffix_product (D : ℝ) (S : Finset ℕ) (η : ℕ → ℝ)
    (hD : 2 ≤ D) (hS : S ⊆ Nat.primesLE ⌊D⌋₊)
    (hη₀ : ∀ p ∈ S, 0 ≤ η p)
    (hη : ∀ p ∈ S, η p ≤ exp (primePosition D p)/((p : ℝ)-1))
    {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    (∏ p ∈ S.filter (fun p => u < primePosition D p), (1+2*η p)) ≤
      frequencySuffixConstant/u^2 := by
  let Q := S.filter (fun p => u < primePosition D p)
  let Y := exp (u*log D)
  have hD₀ : 0 ≤ D := by linarith
  have hDl : 0 < log D := log_pos (by linarith)
  have hY₀ : 0 ≤ Y := (exp_pos _).le
  have hlogY : log Y = u*log D := log_exp _
  have hYD : Y ≤ D := by
    rw [← exp_log (show 0<D by linarith)]
    apply exp_le_exp.mpr
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hu' hDl.le
  have hR₀ : 0 ≤ reciprocalConstant := by unfold reciprocalConstant mertensConstant; positivity
  have hmass : (∑ p ∈ Q, 1/(p : ℝ)) ≤ -log u+2*reciprocalConstant := by
    by_cases hY : 2 ≤ Y
    · have hQ : Q ⊆ primeBand Y D := by
        intro p hp
        obtain ⟨hpS,hpU⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpD,hP⟩ := Nat.mem_primesLE.mp (hS hpS)
        apply (mem_primeBand hY₀ hD₀).mpr
        have hl : u*log D < log (p : ℝ) := (lt_div_iff₀ hDl).mp hpU
        exact ⟨by simpa only [Y,exp_log (Nat.cast_pos.mpr hP.pos)] using exp_lt_exp.mpr hl,
          (Nat.le_floor_iff hD₀).mp hpD,hP⟩
      calc
        _ ≤ bandMass Y D := Finset.sum_le_sum_of_subset_of_nonneg hQ (fun p _ _ => by positivity)
        _ = reciprocalPrimeSum D-reciprocalPrimeSum Y :=
          (reciprocalPrimeSum_sub_eq_band hYD).symm
        _ ≤ _ := by
          have h₁ := (abs_le.mp (mertens_reciprocal hD)).2
          have h₂ := (abs_le.mp (mertens_reciprocal hY)).1
          rw [hlogY,log_mul hu.ne' hDl.ne'] at h₂
          linarith only [h₁,h₂]
    · have hYsmall : u*log D ≤ 1 := by
        have hlog : log Y ≤ log 2 := log_le_log (exp_pos _) (le_of_not_ge hY)
        rw [hlogY] at hlog
        exact hlog.trans (by have hh := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith only [hh])
      have hll : log (log D) ≤ -log u := by
        have he := log_nonpos (mul_pos hu hDl).le hYsmall
        rw [log_mul hu.ne' hDl.ne'] at he
        linarith only [he]
      calc
        _ ≤ reciprocalPrimeSum D := Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.filter_subset _ _).trans hS) (fun p _ _ => by positivity)
        _ ≤ _ := by linarith only [(abs_le.mp (mertens_reciprocal hD)).2,hll,hR₀]
  have he := frequency_excess_sum D Q η hD ((Finset.filter_subset _ _).trans hS)
    (fun p hp => hη p ((Finset.mem_filter.mp hp).1))
  have hsum : ∑ p ∈ Q, η p ≤ -log u + (frequencyExcessConstant+2*reciprocalConstant) := by
    linarith only [he,hmass]
  change ∏ p ∈ Q, (1+2*η p) ≤ _
  calc
    _ ≤ ∏ p ∈ Q, exp (2*η p) := Finset.prod_le_prod₀
      (fun p hp => by have := hη₀ p ((Finset.mem_filter.mp hp).1); positivity)
      (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (2*η p))
    _ = exp (2 * ∑ p ∈ Q, η p) := by rw [← exp_sum,Finset.mul_sum]
    _ ≤ exp (2 * (-log u + (frequencyExcessConstant+2*reciprocalConstant))) :=
      exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum (by norm_num))
    _ = _ := by
      rw [show 2 * (-log u + (frequencyExcessConstant+2*reciprocalConstant)) =
        2*(frequencyExcessConstant+2*reciprocalConstant) - (2:ℕ)*log u by push_cast; ring,
        exp_sub,exp_nat_mul,exp_log hu]
      rfl

noncomputable def frequencyOdds (D : ℝ) (θ : ℕ → ℝ) (p : ℕ) :=
  exp (primePosition D p) * (θ p/(1-θ p))

theorem frequency_odds_nonnegative {D : ℝ} {θ : ℕ → ℝ} {p : ℕ}
    (hp : Nat.Prime p) (hθ₀ : 0 ≤ θ p) (hθ : θ p ≤ 1/(p : ℝ)) :
    0 ≤ frequencyOdds D θ p := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : (0 : ℝ) < p := by linarith
  have hθ₁ : θ p < 1 := hθ.trans_lt ((div_lt_iff₀ hp₀).mpr (by linarith))
  exact mul_nonneg (exp_nonneg _) (div_nonneg hθ₀ (sub_nonneg.mpr hθ₁.le))

theorem frequency_odds_majorized {D : ℝ} {θ : ℕ → ℝ} {p : ℕ}
    (hp : Nat.Prime p) (hθ : θ p ≤ 1/(p : ℝ)) :
    frequencyOdds D θ p ≤ exp (primePosition D p)/((p : ℝ)-1) := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : (0 : ℝ) < p := by linarith
  have hp₁ : (1 : ℝ) < p := by linarith
  have hθ₁ : θ p < 1 := hθ.trans_lt ((div_lt_iff₀ hp₀).mpr (by linarith))
  have hl := (le_div_iff₀ hp₀).mp hθ
  have hf : θ p/(1-θ p) ≤ 1/((p : ℝ)-1) := by
    apply (div_le_div_iff₀ (sub_pos.mpr hθ₁) (sub_pos.mpr hp₁)).mpr
    linarith only [hl]
  unfold frequencyOdds
  simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hf (exp_nonneg (primePosition D p))

theorem frequency_odds_bounds (D : ℝ) (S : Finset ℕ) (θ : ℕ → ℝ)
    (hD : 2 ≤ D) (hS : S ⊆ Nat.primesLE ⌊D⌋₊)
    (hθ : ∀ p ∈ S, 0 ≤ θ p ∧ θ p ≤ 1/(p : ℝ)) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ((∑ p ∈ S.filter (fun p => primePosition D p ≤ u), frequencyOdds D θ p * primePosition D p)
        ≤ frequencyPrefixConstant*u) ∧
    ((∏ p ∈ S.filter (fun p => u < primePosition D p), (1+2*frequencyOdds D θ p))
        ≤ frequencySuffixConstant/u^2) := by
  have hpos p hp := frequency_odds_nonnegative (Nat.prime_of_mem_primesLE (hS hp))
    (hθ p hp).1 (hθ p hp).2 (D:=D)
  have hmaj p hp := frequency_odds_majorized (Nat.prime_of_mem_primesLE (hS hp))
    (hθ p hp).2 (D:=D)
  exact ⟨frequency_prefix D S (frequencyOdds D θ) hD hS hmaj hu,
    frequency_suffix_product D S (frequencyOdds D θ) hD hS hpos hmaj hu hu'⟩

#print axioms frequency_odds_nonnegative
#print axioms frequency_odds_majorized
#print axioms frequency_odds_bounds
#print axioms logPrimePred_upper
#print axioms frequency_prefix
#print axioms frequency_excess_sum
#print axioms frequency_suffix_product

end GreavesMertens


#print axioms GreavesMertens.reciprocalPrimeSum_sub_eq_band

#print axioms GreavesMertens.primeSquareReciprocal_le

#print axioms GreavesMertens.eta_pointwise_excess
