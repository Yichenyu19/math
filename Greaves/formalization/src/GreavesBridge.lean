import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic

/-!
# Greaves (1985): implication of the proposed R37 existence theorem

This file proves the size and quantifier bridge only. In particular
`R37MainClaim` is a proposition, not an axiom, and not a theorem proved here.
-/

open Filter Asymptotics
open scoped BigOperators

namespace GreavesBridge

/-- Number of elements of a finite set divisible by a natural modulus. -/
def multiples (A : Finset ℕ) (d : ℕ) : ℕ := (A.filter (fun a => d ∣ a)).card

/-- Count distinct prime factors (Greaves's convention on p. 146). -/
def omega (n : ℕ) : ℕ := n.primeFactors.card

/-- The example of a level used by Greaves on p. 144. -/
noncomputable def level (x : ℝ) : ℝ := x / (Real.log x)^2

/-- Eq. (1): a single bound for all positive moduli at this value of X. -/
def UniformDiscrepancy (C x : ℝ) (A : Finset ℕ) : Prop :=
  ∀ d : ℕ, 0 < d → |(multiples A d : ℝ) - x / (d : ℝ)| ≤ C

/-- Finite-set formulation of the special zero-defect prediction, with X real.
Only the chosen degree and the uniform error bound are fixed before the
threshold. No equality of card A and X is required by this prediction. -/
def ZeroDefect : Prop :=
  ∀ R : ℕ, 2 ≤ R → ∀ g C : ℝ, 0 < g → g < (R : ℝ) → 0 ≤ C →
    ∀ᶠ x : ℝ in atTop, ∀ A : Finset ℕ,
      (∀ a ∈ A, 0 < a ∧ (a : ℝ) < (level x)^g) →
      UniformDiscrepancy C x A →
      ∃ a ∈ A, omega a ≤ R

/-- Also record the integer-indexed form. It follows from the real form.
The counterfamily will exist for every sufficiently large natural X. -/
def ZeroDefectNat : Prop :=
  ∀ R : ℕ, 2 ≤ R → ∀ g C : ℝ, 0 < g → g < (R : ℝ) → 0 ≤ C →
    ∀ᶠ x : ℕ in atTop, ∀ A : Finset ℕ,
      (∀ a ∈ A, 0 < a ∧ (a : ℝ) < (level (x : ℝ))^g) →
      UniformDiscrepancy C (x : ℝ) A →
      ∃ a ∈ A, omega a ≤ R

/-- This variant assumes (1) only for positive d ≤ D. Its weaker input
makes the prediction stronger; in particular it implies `ZeroDefect`. -/
def ZeroDefectShort : Prop :=
  ∀ R : ℕ, 2 ≤ R → ∀ g C : ℝ, 0 < g → g < (R : ℝ) → 0 ≤ C →
    ∀ᶠ x : ℝ in atTop, ∀ A : Finset ℕ,
      (∀ a ∈ A, 0 < a ∧ (a : ℝ) < (level x)^g) →
      (∀ d : ℕ, 0 < d → (d : ℝ) ≤ level x →
        |(multiples A d : ℝ) - x / (d : ℝ)| ≤ C) →
      ∃ a ∈ A, omega a ≤ R

/-- The main part of the claimed R37 construction, with constants outside R
and the threshold for X after R. -/
def R37BasicClaim : Prop :=
  ∃ δ C : ℝ, ∃ R₀ : ℕ, 0 < δ ∧ 0 ≤ C ∧
    ∀ R : ℕ, R₀ ≤ R → ∀ᶠ X : ℕ in atTop, ∃ A : Finset ℕ,
      A.card = X ∧ UniformDiscrepancy C (X : ℝ) A ∧
      ∀ a ∈ A, 0 < a ∧ (X : ℝ)^((R : ℝ) - δ) / 2 < (a : ℝ) ∧
        (a : ℝ) ≤ (X : ℝ)^((R : ℝ) - δ) ∧ R < omega a

/-- The complete stated R37 conclusion, including short counts, sparse
support, uniform prime-power cap, and the weighted squared-prime tail.
The absolute bounds for the polynomial location, support, and tail are
quantified explicitly. The unrestricted e outside the short moduli is not
used; a witness may be set to zero there. -/
def R37MainClaim : Prop :=
  ∃ δ κ C K₁ K₂ : ℝ, ∃ R₀ H : ℕ,
    0 < δ ∧ 0 < κ ∧ 0 ≤ C ∧ 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
    ∀ R : ℕ, R₀ ≤ R → ∀ᶠ X : ℕ in atTop, ∃ A : Finset ℕ,
      A.card = X ∧ UniformDiscrepancy C (X : ℝ) A ∧
      (∀ a ∈ A, 0 < a ∧ (X : ℝ)^((R : ℝ) - δ) / 2 < (a : ℝ) ∧
        (a : ℝ) ≤ (X : ℝ)^((R : ℝ) - δ) ∧ R < omega a) ∧
      (∃ Y : ℕ, ∃ e : ℕ → ℕ, Y ≤ X^H ∧
        (∀ d : ℕ, 0 < d → d ≤ X → e d ≤ 1 ∧
          multiples A d = (Y + X) / d - Y / d + e d) ∧
        (((Finset.Icc 1 X).filter (fun d => e d ≠ 0)).card : ℝ) ≤
          K₁ * (X : ℝ)^(1 - 4 * κ) ∧
        (∀ d : ℕ, 0 < d → d ≤ X → (d : ℝ) ≤ (X : ℝ)^(1 - κ) → e d = 0)) ∧
      (∀ a ∈ A, ∀ p j : ℕ, p.Prime → 2 ≤ j → p^j ∣ a → p^j ≤ X) ∧
      (∀ w : ℝ, 2 ≤ w →
        ∑ p ∈ (Finset.range (X + 1)).filter
            (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ)),
          Real.log (p : ℝ) * (multiples A (p^2) : ℝ) ≤ K₂ * (X : ℝ) / w)

theorem R37MainClaim.basic (h : R37MainClaim) : R37BasicClaim := by
  obtain ⟨δ, κ, C, K₁, K₂, R₀, H, hδ, hκ, hC, hK₁, hK₂, hall⟩ := h
  refine ⟨δ, C, R₀, hδ, hC, fun R hR => (hall R hR).mono ?_⟩
  intro X hX
  obtain ⟨A, hcard, hcount, hrows, _⟩ := hX
  exact ⟨A, hcard, hcount, hrows⟩

/-- Fixed positive defect beats the logarithmic loss in Greaves's level. -/
theorem eventually_size_bridge {R δ : ℝ} (hδ : 0 < δ) (hg : 0 < R - δ / 2) :
    ∀ᶠ x : ℝ in atTop, x^(R - δ) < (level x)^(R - δ / 2) := by
  let c : ℝ := δ / (8 * (R - δ / 2))
  have hc : 0 < c := by dsimp [c]; positivity
  have hlog : ∀ᶠ t : ℝ in atTop, ‖Real.log t‖ ≤ c * ‖id t‖ :=
    isLittleO_iff.mp Real.isLittleO_log_id_atTop hc
  filter_upwards [Real.tendsto_log_atTop.eventually hlog, eventually_gt_atTop (1 : ℝ)]
    with x hbound hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hlev : 0 < level x := by unfold level; positivity
  change ‖Real.log (Real.log x)‖ ≤ c * ‖Real.log x‖ at hbound
  simp only [Real.norm_eq_abs, abs_of_pos hl] at hbound
  have hloglog : Real.log (Real.log x) ≤ c * Real.log x :=
    (le_abs_self _).trans hbound
  have hcancel : 8 * (R - δ / 2) * c = δ := by
    dsimp [c]
    exact mul_div_cancel₀ _ (show 8 * (R - δ / 2) ≠ 0 by positivity)
  have hbound' : 8 * (R - δ / 2) * Real.log (Real.log x) ≤ δ * Real.log x := calc
    _ ≤ 8 * (R - δ / 2) * (c * Real.log x) :=
      mul_le_mul_of_nonneg_left hloglog (by positivity)
    _ = _ := by rw [← mul_assoc, hcancel]
  have hmargin : 0 < δ * Real.log x := mul_pos hδ hl
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hx0 _) (Real.rpow_pos_of_pos hlev _)).mp
  rw [Real.log_rpow hx0, Real.log_rpow hlev, level,
    Real.log_div hx0.ne' (pow_ne_zero 2 hl.ne'), Real.log_pow]
  nlinarith only [hbound', hmargin]

/-- The asymptotic comparison concerns a genuine growing sieve level. -/
theorem tendsto_level_atTop : Tendsto level atTop atTop := by
  have hslow := isLittleO_iff.mp
    (isLittleO_log_rpow_rpow_atTop (s := (1/2 : ℝ)) (2 : ℝ) (by norm_num))
    (show (0 : ℝ) < 1 by norm_num)
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [hslow, eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show (0:ℝ) < (1/2 : ℝ) by norm_num)).eventually_ge_atTop b]
    with x hlog hx hb
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl : 0 < Real.log x := Real.log_pos hx
  have hpow : 0 < x ^ (1/2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  simp only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log x)),
    abs_of_pos hpow, one_mul] at hlog
  refine hb.trans ((le_div_iff₀ (pow_pos hl 2)).mpr ?_)
  calc
    x ^ (1/2 : ℝ) * Real.log x ^ 2 ≤ x ^ (1/2 : ℝ) * x ^ (1/2 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog hpow.le
    _ = x := by rw [← Real.rpow_add hx0, show (1/2 : ℝ) + 1/2 = 1 by norm_num, Real.rpow_one]

/-- Passing to the scaled level X/[2(C+1) log² X] gives the strict
averaged remainder inequality also discussed on p. 146. The sieve
dimension condition (3) is a separate assertion about the model density. -/
theorem averaged_remainder_at_scaled_level (A : Finset ℕ) {C x : ℝ}
    (hC : 0 ≤ C) (hx : 1 < x) (hdis : UniformDiscrepancy C x A) :
    let D := x / (2*(C+1)*(Real.log x)^2)
    ∑ d ∈ Finset.Icc 1 (Nat.floor D), |(multiples A d : ℝ) - x / (d : ℝ)|
      < x / (Real.log x)^2 := by
  dsimp only
  let D := x / (2*(C+1)*(Real.log x)^2)
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hp : 0 < (Real.log x)^2 := pow_pos (Real.log_pos hx) 2
  have hp' : 0 < 2*(C+1)*(Real.log x)^2 := by positivity
  have hD : 0 ≤ D := (div_pos hx0 hp').le
  change ∑ d ∈ Finset.Icc 1 (Nat.floor D), |(multiples A d : ℝ) - x / (d : ℝ)| < _
  have hcard : (Finset.Icc 1 (Nat.floor D)).card = Nat.floor D := by simp
  calc
    _ ≤ ∑ _d ∈ Finset.Icc 1 (Nat.floor D), C := by
      apply Finset.sum_le_sum
      intro d hd
      exact hdis d (Finset.mem_Icc.mp hd).1
    _ = (Nat.floor D : ℝ) * C := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ D * C := mul_le_mul_of_nonneg_right (Nat.floor_le hD) hC
    _ < x / (Real.log x)^2 := by
      change x / (2*(C+1)*(Real.log x)^2) * C < x / (Real.log x)^2
      rw [div_mul_eq_mul_div, lt_div_iff₀ hp, div_mul_eq_mul_div, div_lt_iff₀ hp']
      nlinarith only [mul_pos hx0 hp, mul_nonneg hC (mul_nonneg hx0.le hp.le)]

/-- A fixed R,g,C and eventually an explicit counterexample set for each
integer X. In particular, this does not merely refute a uniform threshold
over all choices of R or over all choices of g. -/
theorem counterfamily_of_R37BasicClaim (h : R37BasicClaim) :
    ∃ R : ℕ, ∃ g C : ℝ, 2 ≤ R ∧ 0 < g ∧ g < (R : ℝ) ∧ 0 ≤ C ∧
      ∀ᶠ X : ℕ in atTop, ∃ A : Finset ℕ,
        A.card = X ∧ UniformDiscrepancy C (X : ℝ) A ∧
        ∀ a ∈ A, 0 < a ∧ (a : ℝ) < (level (X : ℝ))^g ∧ R < omega a := by
  obtain ⟨δ, C, R₀, hδ, hC, hR37⟩ := h
  obtain ⟨M, hM⟩ := exists_nat_gt δ
  let R : ℕ := max 2 (max R₀ M)
  have hR₀ : R₀ ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR₂ : 2 ≤ R := le_max_left _ _
  have hδR : δ < (R : ℝ) :=
    hM.trans_le (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hg : 0 < (R : ℝ) - δ / 2 := by linarith
  refine ⟨R, (R : ℝ) - δ / 2, C, hR₂, hg, by linarith, hC, ?_⟩
  have hsize := tendsto_natCast_atTop_atTop.eventually (eventually_size_bridge hδ hg)
  filter_upwards [hsize, hR37 R hR₀] with X hsizeX hX
  obtain ⟨A, hcard, hcount, hrows⟩ := hX
  refine ⟨A, hcard, hcount, fun a ha => ?_⟩
  rcases hrows a ha with ⟨hpos, hlow, hhigh, homega⟩
  exact ⟨hpos, hhigh.trans_lt hsizeX, homega⟩

theorem zeroDefectNat_of_zeroDefect (h : ZeroDefect) : ZeroDefectNat := by
  intro R hR g C hg hgR hC
  exact tendsto_natCast_atTop_atTop.eventually (h R hR g C hg hgR hC)

theorem zeroDefect_of_zeroDefectShort (h : ZeroDefectShort) : ZeroDefect := by
  intro R hR g C hg hgR hC
  filter_upwards [h R hR g C hg hgR hC] with X hX A hrows hcounts
  exact hX A hrows (fun d hd _ => hcounts d hd)

theorem not_zeroDefectNat_of_R37BasicClaim (h : R37BasicClaim) : ¬ ZeroDefectNat := by
  intro hGreaves
  obtain ⟨R, g, C, hR, hg, hgR, hC, hFamily⟩ := counterfamily_of_R37BasicClaim h
  have hbad : ∀ᶠ _X : ℕ in atTop, False := by
    filter_upwards [hFamily, hGreaves R hR g C hg hgR hC] with X hX hgood
    obtain ⟨A, hcard, hcount, hrows⟩ := hX
    obtain ⟨a, ha, hω⟩ := hgood A (fun a ha => ⟨(hrows a ha).1, (hrows a ha).2.1⟩) hcount
    exact (not_lt_of_ge hω) (hrows a ha).2.2
  exact hbad.exists.elim (fun _ hx => hx)

theorem not_zeroDefect_of_R37MainClaim (h : R37MainClaim) : ¬ ZeroDefect := by
  exact not_zeroDefectNat_of_R37BasicClaim h.basic ∘ zeroDefectNat_of_zeroDefect

theorem not_zeroDefectShort_of_R37MainClaim (h : R37MainClaim) : ¬ ZeroDefectShort :=
  not_zeroDefect_of_R37MainClaim h ∘ zeroDefect_of_zeroDefectShort

#print axioms R37MainClaim.basic
#print axioms eventually_size_bridge
#print axioms tendsto_level_atTop
#print axioms averaged_remainder_at_scaled_level
#print axioms counterfamily_of_R37BasicClaim
#print axioms not_zeroDefect_of_R37MainClaim
#print axioms not_zeroDefectShort_of_R37MainClaim

end GreavesBridge

