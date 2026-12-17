import GreavesPowerGuardSupport
import GreavesActualPacketRelabel

/-! Algebraic two-Euler-factor lower estimate for an actual legal guard.
The state and packet reserve bounds are explicit inputs to this lemma. -/
noncomputable section
namespace GreavesPowerState
open Finset GreavesV2
open scoped BigOperators
set_option maxHeartbeats 1500000

def jointGuardConstant (α : ℝ) : ℝ := α * reserveConstant^2/2

theorem jointGuardConstant_pos {α : ℝ} (hα : 0 < α) : 0 < jointGuardConstant α := by
  unfold jointGuardConstant
  exact div_pos (mul_pos hα (sq_pos_of_pos reserveConstant_pos)) (by norm_num)

theorem joint_guard_mass_of_bounds {D t m : ℕ} (hD : 1 < D) (ht : t ∣ Q D)
    {T : Finset ℕ} (hT : T ⊆ available D t) (he : packetInteger t T = m)
    {α F q : ℝ} (hα : 0 < α) (hF₀ : 0 ≤ F)
    (hF : reserveConstant/2/((h t : ℝ)*Real.log (D : ℝ)) ≤ F)
    (hq : α*reserveConstant/(Real.log (D : ℝ)*(∏ p ∈ T,(p:ℝ))) ≤ q) :
    jointGuardConstant α / (m : ℝ) / (Real.log (D : ℝ))^2 ≤ F*q := by
  have hHt : 0 < (h t : ℝ) := by
    exact_mod_cast h_pos (ne_zero_of_dvd_ne_zero (Q_ne_zero D) ht)
  have hLog : 0 < Real.log (D : ℝ) := by
    apply Real.log_pos
    exact_mod_cast hD
  have hT0 : 0 < ∏ p ∈ T, (p:ℝ) := prod_pos (fun p hp => Nat.cast_pos.mpr
    (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp (hT hp)).1).pos)
  have hq0 : 0 ≤ α * reserveConstant / (Real.log (D : ℝ)*(∏ p ∈ T,(p:ℝ))) :=
    (div_pos (mul_pos hα reserveConstant_pos) (mul_pos hLog hT0)).le
  have hMul := mul_le_mul hF hq hq0 hF₀
  have hm : (m : ℝ) = (h t : ℝ)*(∏ p ∈ T,(p:ℝ)) := by
    rw [← he,packetInteger,simpleProduct,Nat.cast_mul,Nat.cast_prod]
  calc
    _ = (reserveConstant/2/((h t:ℝ)*Real.log (D:ℝ))) *
        (α*reserveConstant/(Real.log (D:ℝ)*(∏ p ∈ T,(p:ℝ)))) := by
      rw [hm,jointGuardConstant]
      field_simp [hHt.ne',hLog.ne',hT0.ne']
    _ ≤ _ := hMul

/-- Exact lower bound for a legal physical packet; F is instantiated
by the positively repaired weight of this state. -/
theorem legal_guard_joint_atom_lower {D t l u v : ℕ} (hD : 1 < D) (ht : t ∣ Q D)
    {T : Finset ℕ} (hT : T ⊆ available D t) (he : packetInteger t T = l*u*v)
    {B δ α F : ℝ} {q : Finset ℕ → ℝ}
    (hα : 0 < α) (hF₀ : 0 ≤ F)
    (hF : reserveConstant/2/((h t : ℝ)*Real.log (D : ℝ)) ≤ F)
    (hLaw : GreavesPacketLaw.PhysicalPrimePacketLaw D (available D t) (conditionalTheta D) B δ α q)
    (hSize : GreavesPacketLaw.physicalLogSize D T < B)
    (hGain : 1+δ < (T.card:ℝ)-GreavesPacketLaw.physicalLogSize D T) :
    jointGuardConstant α / ((l*u*v : ℕ) : ℝ) / (Real.log (D : ℝ))^2 ≤ F*q T :=
  joint_guard_mass_of_bounds hD ht hT he hα hF₀ hF (hLaw.reserve T hT hSize hGain)

end GreavesPowerState
#print axioms GreavesPowerState.joint_guard_mass_of_bounds
#print axioms GreavesPowerState.legal_guard_joint_atom_lower
