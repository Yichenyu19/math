import GreavesOpenParameterTransfer
import GreavesWholeSmallMobius
import GreavesWholeMarkedMobius

open Filter MeasureTheory GreavesSecondOrder GreavesQuadratic GreavesSupport GreavesMarkedBudget Set
open scoped Topology ENNReal
noncomputable section
namespace GreavesMertens

theorem OrderedDefectLimits.exclude_via_two_inequalities {s : ActualR36DefectSequence}
    (L : OrderedDefectLimits s)
    (hmany : ∀ k : ℕ, ∀ᵐ z ∂smallPrimeReference.prod (Measure.pi fun _ : Fin k => markPrimeReference),
      (∀ i, z.2 i < z.1) → z.1 < ∑ i, z.2 i →
      L.u true 1 (fun _ => z.1) ≤ ∑ i, L.v true (z.2 i) 0 Fin.elim0)
    (hEmpty : ∀ᵐ b ∂Measure.pi (fun _ : Fin 3 => markPrimeReference),
      1 < ∑ i, b i → L.u true 0 Fin.elim0 ≤ ∑ i, L.v true (b i) 0 Fin.elim0) : False :=
  L.exclude_via_four_transfers (L.small_mobius s) (L.marked_mobius s) hmany hEmpty

#check OrderedDefectLimits.exclude_via_two_inequalities
#print axioms OrderedDefectLimits.exclude_via_two_inequalities
end GreavesMertens
