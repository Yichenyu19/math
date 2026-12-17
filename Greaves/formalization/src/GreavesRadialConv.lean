import GreavesRadialDampedBridge
import Mathlib.MeasureTheory.Measure.WithDensity

open Filter MeasureTheory Set GreavesSecondOrder
open scoped BigOperators ENNReal
namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 800000

local instance (ν : Measure ℝ) [SigmaFinite ν] (K : GreavesQuadratic.Kernel) (n : ℕ) :
    SFinite (radialOrder ν K n) := by unfold radialOrder; infer_instance

local instance (ν : Measure ℝ) [SigmaFinite ν] (n : ℕ) : SFinite (GreavesSupport.seedDegree ν n) := by
  unfold GreavesSupport.seedDegree; infer_instance

lemma radialOrder_lintegral (ν : Measure ℝ) {K : GreavesQuadratic.Kernel} (n : ℕ)
    (hK : Measurable (K n)) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ t, f t ∂radialOrder ν K n) = (n.factorial : ℝ≥0∞)⁻¹ *
      ∫⁻ z, GreavesQuadratic.ennKernel K n z * f (total z) ∂GreavesSupport.tupleMeasure ν n := by
  unfold radialOrder
  have hC : Measurable (GreavesQuadratic.ennKernel K n) := hK.ennreal_ofReal
  have ht : Measurable (fun z : Fin n → ℝ => f (total z)) := hf.comp measurable_total
  rw [lintegral_smul_measure,lintegral_map hf measurable_total,
    lintegral_withDensity_eq_lintegral_mul _ hC ht]
  rfl

/-- The real convolution measure on the left is the same normalized
nonnegative packet integral, with two labelled tuple totals. -/
theorem radialOrder_conv_apply (ν : Measure ℝ) [SigmaFinite ν]
    {K H : GreavesQuadratic.Kernel} (k j : ℕ) (hK : Measurable (K k)) (hH : Measurable (H j))
    {I : Set ℝ} (hI : MeasurableSet I) :
    ((radialOrder ν K k).conv (radialOrder ν H j)) I =
      (k.factorial : ℝ≥0∞)⁻¹ * (j.factorial : ℝ≥0∞)⁻¹ *
        ∫⁻ z : Fin k → ℝ, ∫⁻ y : Fin j → ℝ,
          (GreavesQuadratic.ennKernel K k z * GreavesQuadratic.ennKernel H j y) *
            I.indicator (fun _ => (1:ℝ≥0∞)) (total z + total y)
          ∂GreavesSupport.tupleMeasure ν j ∂GreavesSupport.tupleMeasure ν k := by
  let f : ℝ → ℝ≥0∞ := I.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hI
  rw [← lintegral_indicator_one hI]
  change (∫⁻ t, f t ∂((radialOrder ν K k).conv (radialOrder ν H j))) = _
  rw [Measure.lintegral_conv hf]
  have hm : Measurable (fun x : ℝ => ∫⁻ y, f (x+y) ∂radialOrder ν H j) := by
    exact (show Measurable (fun z : ℝ × ℝ => f (z.1+z.2)) from hf.comp measurable_add).lintegral_prod_right'
  change (∫⁻ x, (∫⁻ y, f (x+y) ∂radialOrder ν H j) ∂radialOrder ν K k) = _
  rw [radialOrder_lintegral ν k hK hm]
  have hInner (x : ℝ) :
      (∫⁻ y, f (x+y) ∂radialOrder ν H j) =
      (j.factorial : ℝ≥0∞)⁻¹ * ∫⁻ y, GreavesQuadratic.ennKernel H j y * f (x+total y)
        ∂GreavesSupport.tupleMeasure ν j :=
    radialOrder_lintegral ν j hH (hf.comp (measurable_const.add measurable_id))
  simp_rw [hInner]
  rw [mul_assoc]
  apply congrArg (fun x : ℝ≥0∞ => (k.factorial : ℝ≥0∞)⁻¹ * x)
  have hProdMeas : Measurable (fun p : (Fin k → ℝ) × (Fin j → ℝ) =>
      (GreavesQuadratic.ennKernel K k p.1 * GreavesQuadratic.ennKernel H j p.2) *
        f (total p.1 + total p.2)) :=
    (((hK.ennreal_ofReal).comp measurable_fst).mul ((hH.ennreal_ofReal).comp measurable_snd)).mul
      (hf.comp ((measurable_total.comp measurable_fst).add (measurable_total.comp measurable_snd)))
  have hOutMeas : Measurable (fun z : Fin k → ℝ =>
      ∫⁻ y : Fin j → ℝ, (GreavesQuadratic.ennKernel K k z * GreavesQuadratic.ennKernel H j y) *
        f (total z+total y) ∂GreavesSupport.tupleMeasure ν j) := hProdMeas.lintegral_prod_right'
  rw [← lintegral_const_mul _ hOutMeas]
  apply lintegral_congr
  intro z
  rw [mul_left_comm]
  have hY : Measurable (fun y : Fin j → ℝ =>
      GreavesQuadratic.ennKernel H j y * f (total z+total y)) :=
    (hH.ennreal_ofReal).mul (hf.comp (measurable_const.add measurable_total))
  rw [← lintegral_const_mul _ hY]
  congr 1
  apply lintegral_congr
  intro y
  rw [mul_assoc]

def convPiece (ν : Measure ℝ) (K : GreavesQuadratic.Kernel) (I : Set ℝ) {n : ℕ}
    (S : Finset (Fin n)) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (kernelOnPacket K z S) *
      I.indicator (fun _ => (1:ℝ≥0∞)) (total z) ∂GreavesSupport.tupleMeasure ν n

lemma measurable_convPiece (K : GreavesQuadratic.Kernel) {n : ℕ} (S : Finset (Fin n))
    (hK : ∀ n, Measurable (K n)) {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable (fun z : Fin n → ℝ => ENNReal.ofReal (kernelOnPacket K z S) *
      I.indicator (fun _ => (1:ℝ≥0∞)) (total z)) := by
  have hSelect : Measurable (sortedPacket S : (Fin n → ℝ) → Fin S.card → ℝ) :=
    (sortedPacket_quasiMeasurePreserving_measure (volume : Measure ℝ) S).measurable
  exact ((hK S.card).comp hSelect).ennreal_ofReal.mul
    ((measurable_const.indicator hI).comp measurable_total)

theorem radialOrder_conv_seedDegree_of_labels (ν : Measure ℝ) [SigmaFinite ν]
    {K : GreavesQuadratic.Kernel} (hK : ∀ n, Measurable (K n))
    {n : ℕ} (S : Finset (Fin n)) {I : Set ℝ} (hI : MeasurableSet I) :
    ((radialOrder ν K S.card).conv (GreavesSupport.seedDegree ν Sᶜ.card)) I =
      (↑(S.card.factorial) : ℝ≥0∞)⁻¹ * (↑(Sᶜ.card.factorial) : ℝ≥0∞)⁻¹ * convPiece ν K I S := by
  rw [← radialOrder_seedDegree ν Sᶜ.card,radialOrder_conv_apply ν _ _ (hK _) measurable_const hI]
  simp only [GreavesQuadratic.ennKernel,ENNReal.ofReal_one,mul_one]
  unfold convPiece
  apply congrArg (fun x : ℝ≥0∞ => ((S.card.factorial : ℝ≥0∞)⁻¹ *
    (Sᶜ.card.factorial : ℝ≥0∞)⁻¹) * x)
  let G (p : (Fin S.card → ℝ) × (Fin Sᶜ.card → ℝ)) :=
    ENNReal.ofReal (K S.card p.1) * I.indicator (fun _ => (1:ℝ≥0∞)) (total p.1+total p.2)
  have hG : Measurable G := ((hK _).ennreal_ofReal.comp measurable_fst).mul
    ((measurable_const.indicator hI).comp ((measurable_total.comp measurable_fst).add
      (measurable_total.comp measurable_snd)))
  change (∫⁻ x : Fin S.card → ℝ, ∫⁻ y : Fin Sᶜ.card → ℝ, G (x,y)
    ∂GreavesSupport.tupleMeasure ν Sᶜ.card ∂GreavesSupport.tupleMeasure ν S.card) = _
  rw [← GreavesSupport.lintegral_packetPartition S ν G hG]
  apply lintegral_congr
  intro z
  have hT : total z = total ((GreavesSupport.packetPartition S z).1) +
      total ((GreavesSupport.packetPartition S z).2) :=
    GreavesSupport.packetPartition_add S z
  have he : (GreavesSupport.packetPartition S z).1 = sortedPacket S z := by
    funext i; exact GreavesSupport.packetPartition_first S z i
  unfold G kernelOnPacket
  rw [← hT,he]

#print axioms radialOrder_lintegral
#print axioms radialOrder_conv_apply
#print axioms measurable_convPiece
#print axioms radialOrder_conv_seedDegree_of_labels

end
end GreavesMarkedBudget
