import GreavesMainTheorem
import GreavesGeneralDimension

open Filter Asymptotics GreavesBridge
open scoped BigOperators Topology

namespace GreavesGeneral

noncomputable def scaledLevel (C x : ℝ) : ℝ :=
  x/(2*(C+1)*(Real.log x)^2)

theorem tendsto_scaledLevel_atTop {C : ℝ} (hC : 0 ≤ C) :
    Tendsto (scaledLevel C) atTop atTop := by
  have h : 0 < 2*(C+1) := by positivity
  have ht := GreavesBridge.tendsto_level_atTop.atTop_div_const h
  convert ht using 1
  funext x
  unfold scaledLevel GreavesBridge.level
  rw [div_div, mul_comm]

theorem eventually_size_bridge_scaled {R δ C : ℝ} (hδ : 0 < δ)
    (hg : 0 < R-δ/2) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, x^(R-δ) < (scaledLevel C x)^(R-δ/2) := by
  let g := R-δ/2
  let k : ℝ := 2*(C+1)
  let c : ℝ := δ/(8*g)
  have hk : 0 < k := by dsimp [k]; positivity
  have hc : 0 < c := by dsimp [c,g]; positivity
  have hlog : ∀ᶠ t : ℝ in atTop, ‖Real.log t‖ ≤ c * ‖id t‖ :=
    isLittleO_iff.mp Real.isLittleO_log_id_atTop hc
  have hlarge : ∀ᶠ x : ℝ in atTop, 8*g*Real.log k/δ < Real.log x :=
    Real.tendsto_log_atTop.eventually_gt_atTop _
  filter_upwards [Real.tendsto_log_atTop.eventually hlog, eventually_gt_atTop (1:ℝ), hlarge]
    with x hsmall hx hbig
  have hx0 : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hlev : 0 < scaledLevel C x := div_pos hx0 (mul_pos hk (sq_pos_of_pos hlogx))
  have hcdef : 8*g*c=δ := by dsimp [c]; exact mul_div_cancel₀ _ (by positivity)
  change ‖Real.log (Real.log x)‖ ≤ c * ‖Real.log x‖ at hsmall
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogx] at hsmall
  have hbound : 8*g*Real.log (Real.log x) ≤ δ*Real.log x := by
    calc
      _ ≤ 8*g*(c*Real.log x) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hsmall) (by positivity)
      _ = _ := by rw [←mul_assoc,hcdef]
  have hconst := (div_lt_iff₀ hδ).mp hbig
  apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos hx0 _)
    (Real.rpow_pos_of_pos hlev _)).mp
  rw [Real.log_rpow hx0, Real.log_rpow hlev, scaledLevel,
    Real.log_div hx0.ne' (mul_ne_zero hk.ne' (pow_ne_zero 2 hlogx.ne')),
    Real.log_mul hk.ne' (pow_ne_zero 2 hlogx.ne'), Real.log_pow]
  change (R-δ)*Real.log x < g*(Real.log x - (Real.log k + 2*Real.log (Real.log x)))
  have heq : R-δ = g-δ/2 := by dsimp [g]; ring
  rw [heq]
  nlinarith only [hbound,hconst,mul_pos hδ hlogx]

/-- The full general linear-sieve reading on p.146 with rho(d)=1.
    The degree g misses R by a fixed positive amount, so this also
    negates the wording “for every positive defect”. -/
theorem fixed_general_counterfamily :
    ∃ (R : ℕ) (g η C : ℝ), 2 ≤ R ∧ 0 < g ∧ 0 < η ∧ g < (R:ℝ)-η ∧ 0 ≤ C ∧
      (∀ w z : ℝ, 1 ≤ w → w ≤ z →
        -dimensionBoundFromOne <
          (∑ p ∈ (primesBefore z).filter (fun p : ℕ => w ≤ (p:ℝ)), primeLogWeight p) -
            Real.log (z/w) ∧
          (∑ p ∈ (primesBefore z).filter (fun p : ℕ => w ≤ (p:ℝ)), primeLogWeight p) -
            Real.log (z/w) < dimensionBoundFromOne) ∧
      ∀ᶠ X : ℕ in atTop, ∃ (A : Finset ℕ) (remainder : ℕ → ℝ),
        A.card = X ∧
        (∀ d : ℕ, 0 < d → (multiples A d:ℝ) = (X:ℝ)/(d:ℝ) + remainder d) ∧
        (∑ d ∈ Finset.Icc 1 ⌊scaledLevel C (X:ℝ)⌋₊, |remainder d|) <
          (X:ℝ)/(Real.log (X:ℝ))^2 ∧
        ∀ a ∈ A, 0 < a ∧ (a:ℝ) < (scaledLevel C (X:ℝ))^g ∧ R < a.primeFactors.card := by
  obtain ⟨δ,C,R₀,hδ,hC,hFam⟩ := GreavesMertens.r37_all_moduli.basic
  obtain ⟨M,hM⟩ := exists_nat_gt δ
  let R : ℕ := max 2 (max R₀ M)
  have hR₀ : R₀ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR₂ : 2 ≤ R := le_max_left _ _
  have hδR : δ < (R:ℝ) :=
    hM.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
  have hg : 0 < (R:ℝ)-δ/2 := by linarith
  refine ⟨R,(R:ℝ)-δ/2,δ/4,C,hR₂,hg,by positivity,by linarith,hC,
    fun w z hw hwz => dimensionOne_strict_from_one hw hwz,?_⟩
  have hSize := tendsto_natCast_atTop_atTop.eventually (eventually_size_bridge_scaled hδ hg hC)
  have hL : ∀ᶠ X : ℕ in atTop, 1 < (X:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop 1
  filter_upwards [hFam R hR₀,hSize,hL] with X hX hSizeX hx
  obtain ⟨A,hCard,hDis,hRows⟩ := hX
  let e : ℕ → ℝ := fun d => (multiples A d:ℝ) - (X:ℝ)/(d:ℝ)
  refine ⟨A,e,hCard,fun d _ => by dsimp [e]; ring,?_,?_⟩
  · exact averaged_remainder_at_scaled_level A hC hx hDis
  · intro a ha
    obtain ⟨haPos,_,haSize,haMany⟩ := hRows a ha
    exact ⟨haPos,haSize.trans_lt hSizeX,haMany⟩

#print axioms tendsto_scaledLevel_atTop
#print axioms eventually_size_bridge_scaled
#print axioms fixed_general_counterfamily

end GreavesGeneral
