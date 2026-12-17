import GreavesRelativeError
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.Order.OrderClosed

/-!
# Switched upper and lower marginal bounds after resampling

Short packets have relative error controlled by gamma tending to 1.
All packets have a bounded coefficient times their product weight, with
the coefficient depending only on the finite bin system and its mass
bounds, not on the chosen packet.
-/

open scoped BigOperators Topology
open GreavesPacketLaw Filter

namespace GreavesResampling

variable {P : Type*} [DecidableEq P]

omit [DecidableEq P] in
/-- For bounded sample count, the leading coefficient for arbitrary tests
is bounded by the larger of 1 and (M/L)^M. -/
theorem leading_uniform_upper (w : P → ℝ) (S A : Finset P) (M k : ℕ)
    (hk : k ≤ M) (hA : A.card ≤ M) (hw : ∀ p ∈ A, 0 ≤ w p)
    (hL : 0 < ∑ p ∈ S, w p) :
    leading w S A k ≤ (∏ p ∈ A, w p) * max (1 : ℝ) ((M : ℝ) / ∑ p ∈ S, w p)^M := by
  let L := ∑ p ∈ S, w p
  let W := ∏ p ∈ A, w p
  let b : ℝ := (M : ℝ) / L
  have hW : 0 ≤ W := Finset.prod_nonneg hw
  have hB : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) hL.le
  have hkp : ((k : ℝ)^A.card) ≤ ((M : ℝ)^A.card) :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hk) _
  have hc := (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos A.card) : (0:ℝ) < (Nat.factorial A.card : ℝ))).mp
    (Nat.choose_le_pow_div (α := ℝ) A.card k)
  have hb : b^A.card ≤ max (1 : ℝ) (b^M) := by
    by_cases h : b ≤ 1
    · exact ((pow_le_pow_of_le_one hB h (Nat.zero_le A.card)).trans_eq (pow_zero b)).trans (le_max_left _ _)
    · exact (pow_le_pow_right₀ (le_of_not_ge h) hA).trans (le_max_right _ _)
  change W*((Nat.choose k A.card : ℝ)*(Nat.factorial A.card : ℝ))/L^A.card ≤ W*(max 1 b)^M
  have hb' : b^A.card ≤ (max 1 b)^M := by
    by_cases h : b ≤ 1
    · rw [max_eq_left h, one_pow]
      exact (pow_le_pow_of_le_one hB h (Nat.zero_le A.card)).trans_eq (pow_zero b)
    · rw [max_eq_right (le_of_not_ge h)]
      exact pow_le_pow_right₀ (le_of_not_ge h) hA
  calc
    _ ≤ W * (M : ℝ)^A.card / L^A.card :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hc.trans hkp) hW) (pow_nonneg hL.le _)
    _ = W*b^A.card := by unfold b; rw [div_pow, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb' hW

variable {I : Type*} [Fintype I] [Fintype P] [DecidableEq I]

/-- All-moduli upper factor. No exact input moment for the prescribed
profile is used for this bound. -/
noncomputable def upperFactor (bins : I → Finset P) (w : P → ℝ) (M : ℕ) (ε : I → ℝ) :=
  (∏ i, (max (1 : ℝ) ((M : ℝ) / ∑ p ∈ bins i, w p))^M) / gamma bins w M ε

theorem resampled_all_moment {bins A : I → Finset P} {ν : Finset P → ℝ}
    {w : P → ℝ} {M : ℕ} {ε : I → ℝ} (H : GoodResampling bins ν w M ε)
    (hν : ∑ T : Finset P, ν T = 1)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j))) (hA : ∀ i, A i ⊆ bins i) :
    ∑ U : Finset P, resampledLaw bins ν w U * incidence (merge A) U ≤
      markedWeight A w * upperFactor bins w M ε := by
  have hL (i : I) : 0 < ∑ p ∈ bins i, w p :=
    (H.bin_mass i).trans_le (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (H.eps_nonneg i)))
  have h := (resampled_hit_vs_leading H hdis hA).2
  have hW : 0 ≤ markedWeight A w :=
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun p _ => H.atom_nonneg p
  let C := ∏ i, (max (1 : ℝ) ((M : ℝ) / ∑ p ∈ bins i, w p))^M
  have hC : 0 ≤ C := Finset.prod_nonneg fun i _ => pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  apply h.trans
  change (∑ T : Finset P, ν T * ∏ i, leading w (bins i) (A i) (occupancy bins T i)) /
    gamma bins w M ε ≤ markedWeight A w * (C / gamma bins w M ε)
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ H.gamma_pos.le
  calc
    _ ≤ ∑ T : Finset P, ν T * (markedWeight A w * C) := by
      apply Finset.sum_le_sum
      intro T _
      by_cases hzero : ν T = 0
      · simp [hzero]
      · apply mul_le_mul_of_nonneg_left _ (H.input_nonneg T)
        by_cases ha : ∀ i, (A i).card ≤ M
        · unfold markedWeight C
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_le_prod₀
          · intro i _
            unfold leading
            have hv : 0 ≤ ∏ p ∈ A i, w p := Finset.prod_nonneg fun p _ => H.atom_nonneg p
            have hLi := (hL i).le
            positivity
          · intro i _
            exact leading_uniform_upper w (bins i) (A i) M (occupancy bins T i)
              (H.occupancy_le T hzero i) (ha i) (fun p _ => H.atom_nonneg p) (hL i)
        · obtain ⟨i, hi⟩ := not_forall.mp ha
          have hk : occupancy bins T i < (A i).card :=
            (H.occupancy_le T hzero i).trans_lt (lt_of_not_ge hi)
          have hz : leading w (bins i) (A i) (occupancy bins T i) = 0 := by
            simp [leading, Nat.choose_eq_zero_of_lt hk]
          rw [Finset.prod_eq_zero (Finset.mem_univ i) hz]
          exact mul_nonneg hW hC
    _ = _ := by rw [← Finset.sum_mul, hν, one_mul]

/-- Turning the explicit short comparison into a uniform relative error:
the allowed test type J can vary with n. No interchange of pointwise
limits and maximum over the growing test family is used. -/
theorem uniform_relative_of_gamma_tendsto
    {J : ℕ → Type*} (Γ : ℕ → ℝ) (mass pred : ∀ n, J n → ℝ)
    (hΓ : Tendsto Γ atTop (𝓝 1))
    (h : ∀ᶠ n in atTop, ∀ t : J n, 0 < mass n t ∧
        mass n t * (Γ n)^2 ≤ pred n t ∧ pred n t ≤ mass n t / Γ n) :
    ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ t : J n, |pred n t / mass n t - 1| ≤ η := by
  intro η hη
  have hl : Tendsto (fun n => (Γ n)^2) atTop (𝓝 (1 : ℝ)) := by simpa using hΓ.pow 2
  have hu : Tendsto (fun n => (Γ n)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using hΓ.inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)
  filter_upwards [h, hl.eventually_const_le (show 1-η < (1 : ℝ) by linarith),
    hu.eventually_le_const (show (1 : ℝ) < 1+η by linarith)] with n hn hln hun t
  obtain ⟨hm, hlo, hhi⟩ := hn t
  have hhlo : (Γ n)^2 ≤ pred n t / mass n t := by
    apply (le_div_iff₀ hm).mpr
    simpa only [mul_comm] using hlo
  have hhhi : pred n t / mass n t ≤ (Γ n)⁻¹ := by
    apply (div_le_iff₀ hm).mpr
    simpa only [div_eq_mul_inv, mul_comm] using hhi
  rw [abs_le]
  exact ⟨by linarith [hln.trans hhlo], by linarith [hhhi.trans hun]⟩

#print axioms leading_uniform_upper
#print axioms resampled_all_moment
#print axioms uniform_relative_of_gamma_tendsto

omit [DecidableEq P] [Fintype P] [DecidableEq I] in
/-- A fixed finite bin system with vanishing maximum-weight/mass ratios
has gamma→1. The atom type need not be finite here: the bins themselves
may grow and vary with n. -/
theorem gamma_tendsto_one
    (bins : ℕ → I → Finset P) (w : ℕ → P → ℝ) (M : ℕ) (ε : ℕ → I → ℝ)
    (hL : ∀ i, ∀ᶠ n in atTop, ∑ p ∈ bins n i, w n p ≠ 0)
    (hsmall : ∀ i, Tendsto (fun n => ε n i / ∑ p ∈ bins n i, w n p) atTop (𝓝 0)) :
    Tendsto (fun n => gamma (bins n) (w n) M (ε n)) atTop (𝓝 1) := by
  have hi (i : I) :
      Tendsto (fun n => (shrink (w n) (bins n i) M (ε n i))^M) atTop (𝓝 1) := by
    have ht : Tendsto (fun n => (1-(2*M : ℕ) * (ε n i / ∑ p ∈ bins n i, w n p))^M)
        atTop (𝓝 1) := by
      simpa only [mul_zero, sub_zero, one_pow] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub ((hsmall i).const_mul ((2*M : ℕ) : ℝ))).pow M)
    apply ht.congr'
    filter_upwards [hL i] with n hn
    unfold shrink
    rw [sub_div, div_self hn, mul_div_assoc]
  have hprod := tendsto_finsetProd (f := fun i n => (shrink (w n) (bins n i) M (ε n i))^M)
    (a := fun _ => (1 : ℝ)) Finset.univ (fun i _ => hi i)
  simpa only [gamma, Finset.prod_const_one] using hprod

omit [DecidableEq P] [Fintype P] [DecidableEq I] in
/-- If the bin totals stay above a common positive lower bound and gamma
stays above 1/2, the all-packet upper factor is uniformly bounded. -/
theorem upperFactor_uniform
    (bins : I → Finset P) (w : P → ℝ) (M : ℕ) (ε : I → ℝ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hL : ∀ i, ℓ ≤ ∑ p ∈ bins i, w p)
    (hγ : (1/2 : ℝ) ≤ gamma bins w M ε) :
    upperFactor bins w M ε ≤
      2 * ((max (1 : ℝ) ((M : ℝ)/ℓ))^M)^(Fintype.card I) := by
  have hγ0 : 0 < gamma bins w M ε := (by norm_num : (0 : ℝ) < 1/2).trans_le hγ
  let C : ℝ := (max (1 : ℝ) ((M : ℝ)/ℓ))^M
  have hC : 0 ≤ C := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hh : (∏ i, (max (1 : ℝ) ((M : ℝ)/∑ p ∈ bins i, w p))^M) ≤
      ∏ _i : I, C := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    · intro i _
      exact pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
        (max_le_max le_rfl (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hℓ (hL i))) _
  unfold upperFactor
  calc
    _ ≤ (∏ _i : I, C) / gamma bins w M ε := div_le_div_of_nonneg_right hh hγ0.le
    _ ≤ (∏ _i : I, C) / (1/2 : ℝ) :=
      div_le_div_of_nonneg_left (Finset.prod_nonneg fun _ _ => hC) (by norm_num) hγ
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ]; dsimp [C]; ring

#print axioms gamma_tendsto_one
#print axioms upperFactor_uniform

end GreavesResampling
