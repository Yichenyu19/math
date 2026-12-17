import GreavesMertensReciprocal
import GreavesPrimeBands

/-!
# Full and rough Euler products for R37

These inequalities use the verified Mertens reciprocal estimate and a
quadratic bound for the log of each factor. Nothing is inferred from a
non-uniform pointwise estimate in the modulus.
-/

open Real Finset
open scoped BigOperators Nat.Prime

namespace GreavesMertens

noncomputable def primeProduct (S : Finset ℕ) : ℝ :=
  ∏ p ∈ S, (1 - 1/(p : ℝ))

noncomputable def smallPrimeProduct (x : ℝ) : ℝ := primeProduct (Nat.primesLE ⌊x⌋₊)

/-- An elementary log comparison that works for p=2 as well. -/
private theorem neglog_error {u : ℝ} (_hu : 0 ≤ u) (hu' : u ≤ 1/2) :
    u ≤ -log (1-u) ∧ -log (1-u) ≤ u+2*u^2 := by
  have hp : 0 < 1-u := by linarith
  have h₁ := log_le_sub_one_of_pos hp
  have h₂ := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h₂
  refine ⟨by linarith only [h₁], h₂.trans ?_⟩
  have he : (1-u)⁻¹ - 1 = u + u^2/(1-u) := by field_simp; ring
  rw [he]
  apply add_le_add le_rfl
  apply (div_le_iff₀ hp).mpr
  nlinarith only [mul_nonneg (sq_nonneg u) (show 0 ≤ 1-2*u by linarith)]

theorem primeProduct_pos {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 < primeProduct S := by
  apply Finset.prod_pos
  intro p hp
  have hh : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).one_lt
  exact sub_pos.mpr ((div_lt_one (zero_lt_one.trans hh)).mpr hh)

private theorem primeProduct_log (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    -log (primeProduct S) = ∑ p ∈ S, -log (1 - 1/(p : ℝ)) := by
  unfold primeProduct
  rw [log_prod, Finset.sum_neg_distrib]
  intro p hp
  have hh : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (hS p hp).one_lt
  exact (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hh)).mpr hh)).ne'

private theorem prime_recip_le_half {p : ℕ} (hp : p.Prime) :
    (1 : ℝ)/(p : ℝ) ≤ 1/2 := by
  exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp.two_le)

theorem prime_product_rough_bounds (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    exp (-2 * ∑ p ∈ S, 1/(p : ℝ)) ≤ primeProduct S ∧ primeProduct S ≤ 1 := by
  have hpos := primeProduct_pos hS
  constructor
  · apply (log_le_log_iff (exp_pos _) hpos).mp
    rw [log_exp]
    have h : -log (primeProduct S) ≤ 2 * ∑ p ∈ S, 1/(p : ℝ) := by
      rw [primeProduct_log S hS,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      have h₀ : (0:ℝ) ≤ 1/(p : ℝ) := by positivity
      have h₁ := prime_recip_le_half (hS p hp)
      exact (neglog_error h₀ h₁).2.trans
        (by nlinarith only [mul_nonneg h₀ (show 0 ≤ 1-2*(1/(p:ℝ)) by linarith)])
    linarith only [h]
  · apply Finset.prod_le_one₀
    · intro p hp
      have hh := prime_recip_le_half (hS p hp)
      linarith
    · intro p _
      exact sub_le_self _ (by positivity)

private noncomputable def squareRecipBound : ℝ := (2*log 4)/log 2

private theorem sum_prime_reciprocal_squared_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, (1/(p : ℝ))^2 ≤ squareRecipBound := by
  have hlog : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hS₂ : ∀ p ∈ S, (2 : ℝ) ≤ (p : ℝ) := fun p hp => by exact_mod_cast (hS p hp).two_le
  have ht := prime_log_sq_tail S (w := (2:ℝ)) (by norm_num) hS hS₂
  apply (le_div_iff₀ hlog).mpr
  rw [Finset.sum_mul]
  refine le_trans ?_ (ht.trans_eq (by ring))
  apply Finset.sum_le_sum
  intro p hp
  have hle := log_le_log (by norm_num : (0:ℝ) < 2) (hS₂ p hp)
  have he : (1/(p : ℝ))^2 * log 2 = log 2/(p : ℝ)^2 := by ring
  rw [he]
  exact div_le_div_of_nonneg_right hle (sq_nonneg _)

/-- Uniform log discrepancy between a finite Euler product and the
reciprocal sum. The error is summable across all primes. -/
theorem primeProduct_log_error (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 ≤ -log (primeProduct S) - ∑ p ∈ S, 1/(p : ℝ) ∧
      -log (primeProduct S) - ∑ p ∈ S, 1/(p : ℝ) ≤ 2*squareRecipBound := by
  rw [primeProduct_log S hS,← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_nonneg
    intro p hp
    exact sub_nonneg.mpr (neglog_error (by positivity) (prime_recip_le_half (hS p hp))).1
  · calc
      _ ≤ ∑ p ∈ S, 2 * (1/(p : ℝ))^2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hh := (neglog_error (by positivity : (0:ℝ) ≤ 1/(p:ℝ))
          (prime_recip_le_half (hS p hp))).2
        linarith only [hh]
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_prime_reciprocal_squared_le S hS) (by norm_num)

/-- Explicit positive absolute constants for the full product. This
includes, in particular, the lower bound that feeds R37's class reserve. -/
theorem smallPrimeProduct_mertens {x : ℝ} (hx : 2 ≤ x) :
    exp (-(reciprocalConstant + 2*squareRecipBound)) / log x ≤ smallPrimeProduct x ∧
      smallPrimeProduct x ≤ exp reciprocalConstant / log x := by
  have hlx : 0 < log x := log_pos (by linarith)
  have hp (p : ℕ) (hp : p ∈ Nat.primesLE ⌊x⌋₊) := Nat.prime_of_mem_primesLE hp
  have hVpos : 0 < smallPrimeProduct x := primeProduct_pos hp
  have hP := primeProduct_log_error _ hp
  change 0 ≤ -log (smallPrimeProduct x) - reciprocalPrimeSum x ∧
    -log (smallPrimeProduct x) - reciprocalPrimeSum x ≤ 2*squareRecipBound at hP
  obtain ⟨hP₀,hP₁⟩ := hP
  obtain ⟨hl,hu⟩ := abs_le.mp (mertens_reciprocal hx)
  constructor
  · apply (log_le_log_iff (div_pos (exp_pos _) hlx) hVpos).mp
    rw [log_div (exp_ne_zero _) hlx.ne',log_exp]
    linarith only [hP₁,hu]
  · apply (log_le_log_iff hVpos (div_pos (exp_pos _) hlx)).mp
    rw [log_div (exp_ne_zero _) hlx.ne',log_exp]
    linarith only [hP₀,hl]

theorem smallPrimeProduct_power {X t : ℝ} (hX : 1 < X) (ht : 2 ≤ X^t) :
    exp (-(reciprocalConstant + 2*squareRecipBound)) / (t*log X) ≤ smallPrimeProduct (X^t) ∧
      smallPrimeProduct (X^t) ≤ exp reciprocalConstant / (t*log X) := by
  simpa only [log_rpow (zero_lt_one.trans hX)] using smallPrimeProduct_mertens ht

/-- Pointwise absolute positive lower bound for the factor on a rough band,
with the explicit short-window coefficient. -/
theorem roughBand_product_lower {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    exp (-2*((log y-log x+2*mertensConstant)/log x)) ≤ primeProduct (primeBand x y) := by
  have hb := (reciprocal_band_bounds hx hxy).2
  have hp : ∀ p ∈ primeBand x y, p.Prime := fun p hp =>
    ((mem_primeBand (by linarith) (by linarith)).mp hp).2.2
  exact (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hb (by norm_num : (-2:ℝ) ≤ 0))).trans
    (prime_product_rough_bounds _ hp).1

#print axioms prime_product_rough_bounds
#print axioms primeProduct_log_error
#print axioms smallPrimeProduct_mertens
#print axioms smallPrimeProduct_power
#print axioms roughBand_product_lower

end GreavesMertens


#print axioms GreavesMertens.neglog_error

#print axioms GreavesMertens.primeProduct_log

#print axioms GreavesMertens.prime_recip_le_half

#print axioms GreavesMertens.sum_prime_reciprocal_squared_le
