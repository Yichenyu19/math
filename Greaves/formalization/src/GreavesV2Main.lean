import GreavesV2RepairWindows

open Filter

namespace GreavesV2

/-- The finite-modulus theorem of R36, assuming only the actual explicit
    finite law. All numerical estimates, sampling, rounding, and final
    prime labels are derived here via checked theorems. -/
theorem r36_of_actual_finite_law (hLaw : EventuallyFiniteR36Law) :
    ∃ saving : ℝ, 0 < saving ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      ∀ᶠ D : ℕ in atTop, ∃ A : Finset ℕ, A.card = roundingX D ∧
        (∀ d : ℕ, 0 < d → d ≤ D →
          (A.filter (fun n => d ∣ n)).card = roundingX D / d) ∧
        ∀ n ∈ A, 0 < n ∧ R < n.primeFactors.card ∧
          (n : ℝ) < (D : ℝ)^((R : ℝ) - saving) :=
  eventually_r36_of_law_and_repairWindows hLaw eventually_true_repairWindows

#print axioms r36_of_actual_finite_law

end GreavesV2
