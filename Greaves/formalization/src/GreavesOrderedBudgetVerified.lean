import GreavesOrderedNormBudget
import GreavesOrderedRNSurvival

open GreavesQuadratic GreavesMarkedBudget
open scoped ENNReal
noncomputable section
namespace GreavesMertens

/-- The actual R36 signed weak limits satisfy all cost hypotheses needed by
the positive-part comparison. No mass-retention assumption is supplied. -/
theorem orderedDefectLimits_rn_budget_verified {s : ActualR36DefectSequence}
    (L : OrderedDefectLimits s) :
    smallPacketMass (L.u true) < ∞ ∧
      smallPacketMass (L.u false) + jointCorrectionCost (L.v true) ≤ smallPacketMass (L.u true) :=
  orderedDefectLimits_rn_budget_of_low_order L L.low_order_positive_rn

#print axioms orderedDefectLimits_rn_budget_verified

end GreavesMertens
