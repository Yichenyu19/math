import GreavesSignedExclusion
import GreavesSmallSigned

open Filter MeasureTheory GreavesSecondOrder GreavesMarkedBudget GreavesSupport Set
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

def smallPacketMass (P : Kernel) : ℝ≥0∞ :=
  ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ z, (ENNReal.ofReal (P n z) * ∏ i, ENNReal.ofReal (z i)⁻¹)
      ∂tupleMeasure (openWindowBase (1/2)) n

def smallSymmetric (P : Kernel) : Prop :=
  ∀ n (e : Equiv.Perm (Fin n)), ∀ᵐ z ∂tupleMeasure (openWindowBase (1/2)) n, P n (z ∘ e) = P n z

def smallNonnegative (P : Kernel) : Prop :=
  ∀ n, ∀ᵐ z ∂tupleMeasure (openWindowBase (1/2)) n, 0 ≤ P n z

def smallLevel (P : Kernel) (b : ℝ) : Prop :=
  ∀ n, ∀ᵐ z ∂tupleMeasure (openWindowBase (1/2)) n, b < total z →
    packetMobius (kernelOnPacket P z) Finset.univ = 0

theorem smallSymmetric_sub {P N : Kernel} (hP : smallSymmetric P) (hN : smallSymmetric N) :
    smallSymmetric (subtractKernel P N) := by
  intro n e
  filter_upwards [hP n e,hN n e] with z hp hn
  simp only [subtractKernel,hp,hn]

theorem extendSmallSym_subtract (P N : Kernel) (c : ℝ) :
    extendSmallSym c (subtractKernel P N) = subtractKernel (extendSmallSym c P) (extendSmallSym c N) := by
  funext n z
  simp only [extendSmallSym,extendSmall,kernelOnPacket,symmetrizeSmall,subtractKernel,
    Finset.sum_sub_distrib,sub_div]

/-- The two retained densities need not be mutually singular: no exchange
of a weak limit and a positive-part operation is assumed. -/
theorem smallSigned_cost {P N : Kernel}
    (hmP : ∀ n, Measurable (P n)) (hmN : ∀ n, Measurable (N n))
    (hsP : smallSymmetric P) (hsN : smallSymmetric N)
    (hp : smallNonnegative P) (hn : smallNonnegative N)
    (hfP : smallPacketMass P < ∞) (hfN : smallPacketMass N < ∞) :
    let D := extendSmallSym (1/2) (subtractKernel P N)
    cutoffCost (1/2) D < ∞ ∧ cutoffCost (1/2) (negKernel D) < ∞ ∧
      (cutoffCost (1/2) D).toReal - (cutoffCost (1/2) (negKernel D)).toReal =
        (smallPacketMass P).toReal - (smallPacketMass N).toReal := by
  let U := extendSmallSym (1/2) P
  let V := extendSmallSym (1/2) N
  let D := extendSmallSym (1/2) (subtractKernel P N)
  have heP : cutoffCost (1/2) U = smallPacketMass P := cutoffCost_extendSmallSym hsP
  have heN : cutoffCost (1/2) V = smallPacketMass N := cutoffCost_extendSmallSym hsN
  have heD : D = subtractKernel U V := extendSmallSym_subtract P N _
  have hU := extendSmallSym_nonneg hsP hp
  have hV := extendSmallSym_nonneg hsN hn
  have hff : cutoffCost (1/2) U < ∞ := heP.trans_lt hfP
  have hgg : cutoffCost (1/2) V < ∞ := heN.trans_lt hfN
  have hdiff : subtractKernel U D = V := by
    funext n z
    rw [heD]
    simp only [subtractKernel, sub_sub_cancel]
  have he := half_cost_difference_eq_signed_parts (measurable_extendSmallSym (1/2) hmP)
    (measurable_extendSmallSym (1/2) (measurable_subtractKernel hmP hmN)) hU
    (hdiff.symm ▸ hV) hff (by rw [hdiff]; exact hgg)
  unfold halfCostDifference at he
  rw [hdiff,heP,heN] at he
  refine ⟨lt_of_le_of_lt ?_ hff,lt_of_le_of_lt ?_ hgg,he.symm⟩
  · apply weightedSpectrum_mono_ae
    intro n
    filter_upwards [ae_mono (cutoffBox_le_positiveBox (1/2) n) (hV n)] with z hz
    apply ENNReal.ofReal_le_ofReal
    change D n z ≤ U n z
    rw [heD]
    exact sub_le_self _ hz
  · apply weightedSpectrum_mono_ae
    intro n
    filter_upwards [ae_mono (cutoffBox_le_positiveBox (1/2) n) (hU n)] with z hz
    apply ENNReal.ofReal_le_ofReal
    change -D n z ≤ V n z
    rw [heD,subtractKernel,neg_sub]
    exact sub_le_self _ hz

theorem smallSigned_budget {P N : Kernel} {C : ℝ≥0∞}
    (hmP : ∀ n, Measurable (P n)) (hmN : ∀ n, Measurable (N n))
    (hsP : smallSymmetric P) (hsN : smallSymmetric N)
    (hp : smallNonnegative P) (hn : smallNonnegative N)
    (hfP : smallPacketMass P < ∞) (hB : smallPacketMass N + C ≤ smallPacketMass P) :
    let D := extendSmallSym (1/2) (subtractKernel P N)
    C < ∞ ∧ cutoffCost (1/2) D < ∞ ∧ cutoffCost (1/2) (negKernel D) < ∞ ∧
      C.toReal ≤ (cutoffCost (1/2) D).toReal - (cutoffCost (1/2) (negKernel D)).toReal := by
  obtain ⟨hfN,hC⟩ := ENNReal.add_lt_top.mp (hB.trans_lt hfP)
  obtain ⟨h₁,h₂,h₃⟩ := smallSigned_cost hmP hmN hsP hsN hp hn hfP hfN
  refine ⟨hC,h₁,h₂,?_⟩
  rw [h₃]
  have hh := ENNReal.toReal_mono hfP.ne hB
  rw [ENNReal.toReal_add hfN.ne hC.ne] at hh
  linarith

#print axioms smallSymmetric_sub
#print axioms extendSmallSym_subtract
#print axioms smallSigned_cost
#print axioms smallSigned_budget
end GreavesQuadratic
