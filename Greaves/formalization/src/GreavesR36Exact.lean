import GreavesJointStateAtoms
import GreavesGuardMassAlgebra
import GreavesV2Main

open Finset Filter GreavesPacketLaw GreavesV2 GreavesPowerState
open scoped BigOperators
noncomputable section

namespace GreavesMertens

/-- The probability law used for exact rounding has two genuine Euler
reserves. Different labels for the same output integer are allowed at the
probability stage; a single positive atom lower-bounds their total mass. -/
theorem r36_exact_probability : EventuallyFiniteR36Law := by
  obtain ⟨B,δ,α,hB,hδ,hδ1,hα,hLaw⟩ := eventual_statewise_packets
  refine ⟨B+8,δ,jointGuardConstant α,hδ,hδ1,jointGuardConstant_pos hα,?_⟩
  filter_upwards [hLaw,eventually_repaired_reserve,eventually_guard_has_legal_state B δ hB hδ1,
    eventually_ge_atTop (2:ℕ)] with D hLaw hp hGuard hD
  obtain ⟨q,hq⟩ := hLaw
  refine ⟨↥(jointAtoms D),inferInstance,jointMass D q,jointValue D,
    jointMass_nonneg hp hq,jointMass_total (by omega) hq,?_,?_,jointMass_support hD hp hq⟩
  · intro d hd hdD
    exact (jointMass_divisor_filter D d q).trans (hq.divisibility hd hdD)
  · intro l u v hAllowed
    obtain ⟨t,T,ht,hcap,hT,he,hSize,hGain⟩ := hGuard l u v hAllowed
    have hcap8 : h t ≤ D^8 := hcap.trans (Nat.le_self_pow (by norm_num) D)
    have hF := hp t ht
    have hbound := legal_guard_joint_atom_lower (show 1 < D by omega) ht hT he hα hF.1
      (hF.2 hcap8) (hq t ht hcap8) hSize hGain
    exact hbound.trans (jointMass_atom_le hp hq ht hT he)

/-- Exact finite-modulus counterexample. The formula is written only with
standard Lean/Mathlib objects, without any Greaves-specific predicate.
The positive saving is uniform in R; the threshold for D may depend on R. -/
theorem r36_exact_floor_counterfamily :
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      ∀ᶠ D : ℕ in atTop, ∃ A : Finset ℕ,
        A.card = ⌈(D:ℝ) * Real.log (D:ℝ)^50⌉₊ ∧
        (∀ d : ℕ, 0 < d → d ≤ D →
          (A.filter (fun n => d ∣ n)).card = ⌈(D:ℝ) * Real.log (D:ℝ)^50⌉₊ / d) ∧
        ∀ n ∈ A, 0 < n ∧ R < n.primeFactors.card ∧
          (n:ℝ) < (D:ℝ)^((R:ℝ)-c) :=
  r36_of_actual_finite_law r36_exact_probability

#check r36_general_margin
#check r36_general_finite_law
#check r36_exact_probability
#check r36_exact_floor_counterfamily
#print axioms r36_general_margin
#print axioms r36_general_finite_law
#print axioms r36_exact_probability
#print axioms r36_exact_floor_counterfamily

end GreavesMertens
