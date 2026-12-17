import GreavesTwoInequalities
import GreavesMarginTerminal
import GreavesManyParameterLimit
import GreavesEmptyManyLimit

/-!
No conditional statistic or asymptotic bound is supplied as input to these
endpoints.  See GreavesBridge for the exact special-case Greaves predicates.
The reciprocal finite law suffices for R37. The full finite law also permits
bounded exceptional products and all admissible Bernoulli parameters.
-/
open Filter
namespace GreavesMertens

theorem no_actual_defect_sequence : ¬ Nonempty ActualR36DefectSequence := by
  rintro ⟨s⟩
  obtain ⟨L⟩ := orderedDefectLimits_nonempty s
  exact L.exclude_via_two_inequalities L.many_parameter (L.empty_many 3)

theorem r36_general_margin : R36GeneralMarginClaim := by
  by_contra h
  exact no_actual_defect_sequence (actual_defect_sequence_of_not_R36_general_margin h)

theorem r36_general_finite_law : R36GeneralFiniteLawClaim :=
  r36_general_margin.to_finite_law

#print axioms r36_general_margin
#print axioms r36_general_finite_law

theorem r36_reciprocal_margin : R36ReciprocalMarginClaim := by
  by_contra h
  exact no_actual_defect_sequence (actual_defect_sequence_of_not_R36_margin h)

theorem r37_all_moduli : GreavesBridge.R37MainClaim :=
  (r37_of_no_actual_defect_sequence no_actual_defect_sequence).1

/-- All quantifiers are visible. In particular C, g and R do not vary with X.
This statement mentions no project-specific predicate. -/
theorem fixed_counterfamily :
    ∃ R : ℕ, ∃ g C : ℝ, 2 ≤ R ∧ 0 < g ∧ g < (R : ℝ) ∧ 0 ≤ C ∧
      ∀ᶠ X : ℕ in atTop, ∃ A : Finset ℕ,
        A.card = X ∧
        (∀ d : ℕ, 0 < d →
          |((A.filter (fun a => d ∣ a)).card : ℝ) - (X : ℝ) / (d : ℝ)| ≤ C) ∧
        ∀ a ∈ A, 0 < a ∧
          (a : ℝ) < ((X : ℝ) / (Real.log (X : ℝ))^2)^g ∧ R < a.primeFactors.card :=
  GreavesBridge.counterfamily_of_R37BasicClaim r37_all_moduli.basic

theorem greaves_zero_defect_negated : ¬ GreavesBridge.ZeroDefect :=
  GreavesBridge.not_zeroDefect_of_R37MainClaim r37_all_moduli

theorem greaves_zero_defect_nat_negated : ¬ GreavesBridge.ZeroDefectNat :=
  GreavesBridge.not_zeroDefectNat_of_R37BasicClaim r37_all_moduli.basic

theorem greaves_zero_defect_short_negated : ¬ GreavesBridge.ZeroDefectShort :=
  GreavesBridge.not_zeroDefectShort_of_R37MainClaim r37_all_moduli

#check no_actual_defect_sequence
#check r36_reciprocal_margin
#check r37_all_moduli
#check fixed_counterfamily
#check greaves_zero_defect_negated
#check greaves_zero_defect_nat_negated
#check greaves_zero_defect_short_negated
#print axioms no_actual_defect_sequence
#print axioms r36_reciprocal_margin
#print axioms r37_all_moduli
#print axioms fixed_counterfamily
#print axioms greaves_zero_defect_negated
#print axioms greaves_zero_defect_nat_negated
#print axioms greaves_zero_defect_short_negated

end GreavesMertens
