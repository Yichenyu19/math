import GreavesMarginSequence
import GreavesR37AnalyticAssembly

/-! Eliminating the actual normalized failure sequence is a sufficient
finite-margin conclusion and completes the R37 implication. -/
noncomputable section
namespace GreavesMertens

theorem r37_of_no_actual_defect_sequence (h : ¬ Nonempty ActualR36DefectSequence) :
    GreavesBridge.R37MainClaim ∧ (¬ GreavesBridge.ZeroDefect ∧ ¬ GreavesBridge.ZeroDefectShort) := by
  have hm : R36ReciprocalMarginClaim := by
    by_contra hm
    exact h (actual_defect_sequence_of_not_R36_margin hm)
  obtain ⟨τ,B,δ,α,hτ,hδ,hδ1,hα,hα1,hMargin⟩ := hm
  exact GreavesResampling.R37_from_R36_signed_margin τ B δ α hτ hδ hδ1 hα hα1 hMargin

end GreavesMertens
#print axioms GreavesMertens.r37_of_no_actual_defect_sequence
