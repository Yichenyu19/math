import GreavesMainTheorem
import GreavesPowerRepair
import GreavesActualPacketRelabel
import GreavesActualMixedMoment
import GreavesV2Law

open Finset Filter GreavesPacketLaw GreavesMertens
open scoped BigOperators Topology
noncomputable section
namespace GreavesPowerState

def StatewisePackets (D : ℕ) (B δ α : ℝ) (q : ℕ → Finset ℕ → ℝ) : Prop :=
  ∀ t, t ∣ Q D → h t ≤ D^8 →
    PhysicalPrimePacketLaw D (available D t) (conditionalTheta D) B δ α (q t)

theorem conditionalTheta_range {D p : ℕ} (hp : p.Prime) :
    1/((p:ℝ)+1) ≤ conditionalTheta D p ∧ conditionalTheta D p ≤ 1/(p:ℝ) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h := one_div_le_one_div_of_le hp' (by linarith : (p:ℝ) ≤ p+1)
  unfold conditionalTheta
  split
  · exact ⟨le_rfl,h⟩
  · exact ⟨h,le_rfl⟩

theorem eventual_statewise_packets :
    ∃ B δ α : ℝ, 3 ≤ B ∧ 0 < δ ∧ δ < 1/20 ∧ 0 < α ∧
      ∀ᶠ D : ℕ in atTop, ∃ q, StatewisePackets D B δ α q := by
  classical
  obtain ⟨τ,B,δ,α,hτ,hδ,hδ1,hα,hα1,hLaw⟩ := r36_general_finite_law
  let B' := max B 3
  refine ⟨B',δ,α,le_max_right _ _,hδ,hδ1,hα,?_⟩
  filter_upwards [hLaw B' (le_max_left _ _),eventually_ge_atTop (2:ℕ)] with D hD hD2
  have hx (t : ℕ) : ∃ q, t ∣ Q D → h t ≤ D^8 →
      PhysicalPrimePacketLaw D (available D t) (conditionalTheta D) B' δ α q := by
    by_cases ht : t ∣ Q D ∧ h t ≤ D^8
    · have hcap : (∏ p ∈ (h t).primeFactors,(p:ℝ)) ≤ (D:ℝ)^(4:ℝ) := by
        rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast]
        rw [← Nat.cast_prod]
        exact_mod_cast exception_product_cap (ne_zero_of_dvd_ne_zero (Q_ne_zero D) ht.1) ht.2
      have hPe : available D t ⊆ Nat.primesLE D := sdiff_subset
      have hθ (p : ℕ) (hp : p ∈ available D t) :
          1/((p:ℝ)+1) ≤ conditionalTheta D p ∧ conditionalTheta D p ≤ 1/(p:ℝ) :=
        conditionalTheta_range (Nat.prime_of_mem_primesLE (hPe hp))
      have he := hD ∅ (h t).primeFactors (empty_subset _) (state_primeFactors_le ht.1) hcap
      rw [empty_union] at he
      obtain ⟨q,hq⟩ := he (conditionalTheta D) hθ
      exact ⟨_,fun _ _ => physicalLaw_of_PacketLaw hq hD2 hPe hα.le hθ⟩
    · exact ⟨0,fun h₁ h₂ => (ht ⟨h₁,h₂⟩).elim⟩
  choose q hq using hx
  exact ⟨q,hq⟩

theorem StatewisePackets.moments {D : ℕ} {B δ α : ℝ} {q : ℕ → Finset ℕ → ℝ}
    (hq : StatewisePackets D B δ α q) : ConditionalPacketMoments D (repairedWeight D) q := by
  intro t ht hpos T hT hle
  have hcap : h t ≤ D^8 := le_of_not_gt fun h => hpos (repairedWeight_zero h)
  exact (hq t (Nat.dvd_of_mem_divisors ht) hcap).moment T hT hle

theorem StatewisePackets.divisibility {D d : ℕ} {B δ α : ℝ} {q : ℕ → Finset ℕ → ℝ}
    (hq : StatewisePackets D B δ α q) (hd : 0 < d) (hdD : d ≤ D) :
    jointDivisibilityProbability D (repairedWeight D) q d = 1 / (d:ℝ) :=
  actual_repaired_mixed_divisibility hd.ne' hdD _ _
    (fun _ hud hu => repairedWeight_moment hud hu) hq.moments

#print axioms conditionalTheta_range
#print axioms eventual_statewise_packets
#print axioms StatewisePackets.moments
#print axioms StatewisePackets.divisibility
end GreavesPowerState
