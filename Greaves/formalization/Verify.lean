import GreavesBothTheorems

/-! Re-type the result without any local predicate or wrapper.
    No instance or hypothesis is supplied to the theorem being checked. -/
open Filter

#check GreavesMertens.no_actual_defect_sequence
#check GreavesMertens.r36_reciprocal_margin
#check GreavesMertens.r37_all_moduli
#check GreavesMertens.fixed_counterfamily
#check GreavesMertens.greaves_zero_defect_negated
#check GreavesMertens.greaves_zero_defect_nat_negated
#check GreavesMertens.greaves_zero_defect_short_negated

#print GreavesBridge.multiples
#print GreavesBridge.omega
#print GreavesBridge.level
#print GreavesBridge.UniformDiscrepancy
#print GreavesBridge.R37MainClaim
#print GreavesBridge.ZeroDefect
#print GreavesBridge.ZeroDefectNat
#print GreavesBridge.ZeroDefectShort
#print GreavesMertens.R36ReciprocalMarginClaim
#print GreavesPacketLaw.UniformDeletedReciprocalMarginNat

theorem audited_greaves_family :
    ∃ (r : ℕ) (g C : ℝ), 2 ≤ r ∧ 0 < g ∧ g < (r : ℝ) ∧ 0 ≤ C ∧
    ∀ᶠ n : ℕ in atTop, ∃ S : Finset ℕ,
      S.card = n ∧
      (∀ d : ℕ, 0 < d →
        |((S.filter (fun m => d ∣ m)).card : ℝ) - (n : ℝ) / (d : ℝ)| ≤ C) ∧
      (∀ m ∈ S, 0 < m ∧
        (m : ℝ) < ((n : ℝ) / (Real.log (n : ℝ))^2)^g ∧ r < (Nat.primeFactors m).card) :=
  GreavesMertens.fixed_counterfamily

#check audited_greaves_family
#print axioms audited_greaves_family
#print axioms GreavesMertens.no_actual_defect_sequence
#print axioms GreavesMertens.r36_reciprocal_margin
#print axioms GreavesMertens.r37_all_moduli
#print axioms GreavesMertens.fixed_counterfamily
#print axioms GreavesMertens.greaves_zero_defect_negated
#print axioms GreavesMertens.greaves_zero_defect_nat_negated
#print axioms GreavesMertens.greaves_zero_defect_short_negated

#check GreavesMertens.r36_general_margin
#check GreavesMertens.r36_general_finite_law
#check GreavesMertens.packet_law_uniform_in_larger_cutoff
#check GreavesMertens.r36_exact_probability
#check GreavesMertens.r36_exact_floor_counterfamily
#check GreavesMertens.all_real_counterfamily
#check GreavesGeneral.fixed_general_counterfamily
#print GreavesGeneral.scaledLevel
#print GreavesGeneral.primesBefore
#print GreavesGeneral.primeLogWeight
#print GreavesPacketLaw.PacketLaw
#print GreavesPacketLaw.allowed
#print GreavesMertens.R36GeneralMarginClaim
#print GreavesMertens.UniformGeneralMarginNat
#print GreavesV2.EventuallyFiniteR36Law
#print GreavesV2.FiniteR36Law

theorem audited_exact :
    ∃ c : ℝ, 0 < c ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      ∀ᶠ D : ℕ in atTop, ∃ A : Finset ℕ,
        A.card = ⌈(D:ℝ) * Real.log (D:ℝ)^50⌉₊ ∧
        (∀ d : ℕ, 0 < d → d ≤ D →
          (A.filter (fun n => d ∣ n)).card = ⌈(D:ℝ) * Real.log (D:ℝ)^50⌉₊ / d) ∧
        ∀ n ∈ A, 0 < n ∧ R < n.primeFactors.card ∧
          (n:ℝ) < (D:ℝ)^((R:ℝ)-c) :=
  GreavesMertens.r36_exact_floor_counterfamily

#check audited_exact
#print axioms audited_exact
#print axioms GreavesMertens.r36_general_margin
#print axioms GreavesMertens.r36_general_finite_law
#print axioms GreavesMertens.packet_law_uniform_in_larger_cutoff
#print axioms GreavesMertens.r36_exact_probability
#print axioms GreavesMertens.r36_exact_floor_counterfamily
#print axioms GreavesMertens.all_real_counterfamily
#print axioms GreavesGeneral.fixed_general_counterfamily

