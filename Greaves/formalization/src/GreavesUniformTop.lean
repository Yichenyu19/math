import GreavesTopCofactors
import GreavesR37ManyGoodIoc
import GreavesSelectClassTests

noncomputable section
namespace GreavesFinite
open Finset Filter
open scoped BigOperators
/-- The literal logarithmic width epsilon produces an O_t(epsilon)
bound uniformly in the short modulus and the top family. -/
theorem uniformly_topCofactors_mass (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ (top : Finset ℕ),
      (∀ r ∈ top, GeometricTop X t ε r) → ∀ d : ℕ, 0 < d → (d : ℝ) ≤ X^(1-ε) →
      ∑ j ∈ topCofactors top d, (1 : ℝ)/(j : ℝ) ≤ C*ε := by
  obtain ⟨C,hC,h⟩ := GreavesMertens.rough_packet_estimates_eventually ht ht1
  refine ⟨2*C/t,by positivity,?_⟩
  intro ε hε
  filter_upwards [h,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (2*GreavesMertens.mertensConstant/ε))] with X hX₀ hX hLog
  intro top hTop d hd hdX
  have hx0 := zero_lt_one.trans hX
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hL := div_pos (Real.rpow_pos_of_pos hx0 (1-ε)) hd0
  have hU := div_pos hx0 hd0
  have hXe : X^(1-ε) ≤ X := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX.le
      (show 1-ε ≤ 1 by linarith)
  have hLU := div_le_div_of_nonneg_right hXe hd0.le
  have hwidth : Real.log (X/(d : ℝ))-Real.log (X^(1-ε)/(d : ℝ)) ≤ ε*Real.log X := by
    rw [Real.log_div hx0.ne' hd0.ne',Real.log_div (Real.rpow_pos_of_pos hx0 _).ne' hd0.ne',Real.log_rpow hx0]
    nlinarith
  have hErr : 2*GreavesMertens.mertensConstant/(t*Real.log X) ≤ ε/t := by
    apply (div_le_div_iff₀ (mul_pos ht (Real.log_pos hX)) ht).mpr
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hLog) ht.le
    nlinarith only [hh]
  have h' := hX₀.2 ε (X^(1-ε)/(d : ℝ)) (X/(d : ℝ)) hε.le hL hLU hwidth
  apply cofactor_window top hX hε.le hTop hd hdX (2*C/t*ε)
  refine h'.trans ?_
  have hh := mul_le_mul_of_nonneg_left (add_le_add_left hErr (ε/t)) hC.le
  convert hh using 1 <;> ring

end GreavesFinite
#print axioms GreavesFinite.uniformly_topCofactors_mass
