import GreavesTransferExclusion
import GreavesActualLimitBudget
import GreavesOrderedRNSurvival
import GreavesOneParameterLimit

open Filter MeasureTheory GreavesSecondOrder GreavesQuadratic GreavesSupport GreavesMarkedBudget Set
open scoped Topology ENNReal
noncomputable section
namespace GreavesMertens

variable {s : ActualR36DefectSequence}

theorem OrderedDefectLimits.first_open (L : OrderedDefectLimits s) :
    ∀ᵐ p ∂correctionBase.prod correctionBase, p.2 < p.1 →
      kernelSingleton L.d p.2 ≤ kernelSingleton (L.v true p.1) p.2 := by
  have h := ae_mono (orderedCorrectionReference_ge_open 1) L.one_parameter
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have hem : MeasurePreserving e.symm correctionBase (correctionTuple 1) :=
    (measurePreserving_piUnique (fun _ : Fin 1 => correctionBase)).symm
  have : SigmaFinite correctionBase := by unfold correctionBase openWindowBase; infer_instance
  have he (x : ℝ) : e.symm x = fun _ : Fin 1 => x := by funext i; fin_cases i; rfl
  filter_upwards [((MeasurePreserving.id correctionBase).prod hem).quasiMeasurePreserving.ae h]
    with p hp
  change (e.symm p.2) 0 < p.1 → L.d 1 (e.symm p.2) ≤ L.v true p.1 1 (e.symm p.2) at hp
  rw [he] at hp
  exact hp

theorem OrderedDefectLimits.many_open (L : OrderedDefectLimits s)
    (hmany : ∀ k : ℕ, ∀ᵐ z ∂smallPrimeReference.prod (Measure.pi fun _ : Fin k => markPrimeReference),
      (∀ i, z.2 i < z.1) → z.1 < ∑ i, z.2 i →
      L.u true 1 (fun _ => z.1) ≤ ∑ i, L.v true (z.2 i) 0 Fin.elim0) :
    ∀ᵐ x ∂correctionBase, manyInequality x (kernelSingleton (L.u true) x) (correctionEmpty (L.v true)) := by
  have : SigmaFinite correctionBase := by unfold correctionBase openWindowBase; infer_instance
  have hmem : ∀ᵐ x ∂correctionBase, x ∈ Ioo (0:ℝ) (1/2) := ae_restrict_mem measurableSet_Ioo
  have hglobal (k : ℕ) := ae_mono smallPrimeReference_ge_open (Measure.ae_ae_of_ae_prod (hmany k))
  filter_upwards [hmem,ae_all_iff.mpr hglobal] with x hx ht
  intro k
  have hopen : openWindowBase x ≤ markPrimeReference :=
    (Measure.restrict_mono (Ioo_subset_Ioo_right hx.2.le) le_rfl).trans markPrimeReference_ge_open
  have : SigmaFinite (openWindowBase x) := by unfold openWindowBase; infer_instance
  have hcoord : ∀ᵐ y ∂packetBox x k, ∀ i, y i < x := by
    rw [ae_all_iff]
    intro i
    have hh : ∀ᵐ t ∂openWindowBase x, t ∈ Ioo 0 x := ae_restrict_mem measurableSet_Ioo
    exact ((Measure.quasiMeasurePreserving_eval (fun _ : Fin k => openWindowBase x) i).ae hh).mono
      (fun _ hh => hh.2)
  filter_upwards [ae_mono (tupleOrder_mono hopen k) (ht k),hcoord] with y hy hu
  exact hy hu

theorem OrderedDefectLimits.empty_open (L : OrderedDefectLimits s)
    (hEmpty : ∀ᵐ b ∂Measure.pi (fun _ : Fin 3 => markPrimeReference),
      1 < ∑ i, b i → L.u true 0 Fin.elim0 ≤ ∑ i, L.v true (b i) 0 Fin.elim0) :
    ∀ᵐ b ∂packetBox (1/2) 3, (∀ i, b i ∈ Ioo (7/20 : ℝ) (2/5)) →
      L.u true 0 Fin.elim0 ≤ ∑ i, L.v true (b i) 0 Fin.elim0 := by
  have : SigmaFinite (openWindowBase (1/2)) := by unfold openWindowBase; infer_instance
  filter_upwards [ae_mono (tupleOrder_mono markPrimeReference_ge_open 3) hEmpty] with b hb h
  apply hb
  rw [Fin.sum_univ_three]
  linarith [(h 0).1,(h 1).1,(h 2).1]

theorem OrderedDefectLimits.exclude_via_four_transfers (L : OrderedDefectLimits s)
    (hU : ∀ n, ∀ᵐ z ∂orderedSmallReference n, 1 < total z →
      packetMobius (kernelOnPacket L.d z) Finset.univ = 0)
    (hC : ∀ n, ∀ᵐ p ∂orderedCorrectionReference n, p.1 < total p.2 →
      packetMobius (kernelOnPacket (L.v true p.1) p.2) Finset.univ = 0)
    (hmany : ∀ k : ℕ, ∀ᵐ z ∂smallPrimeReference.prod (Measure.pi fun _ : Fin k => markPrimeReference),
      (∀ i, z.2 i < z.1) → z.1 < ∑ i, z.2 i →
      L.u true 1 (fun _ => z.1) ≤ ∑ i, L.v true (z.2 i) 0 Fin.elim0)
    (hEmpty : ∀ᵐ b ∂Measure.pi (fun _ : Fin 3 => markPrimeReference),
      1 < ∑ i, b i → L.u true 0 Fin.elim0 ≤ ∑ i, L.v true (b i) 0 Fin.elim0) : False := by
  have hB := orderedDefectLimits_rn_budget_of_retention L L.positive_smallPacketMass
  exact L.exclusion_of_transfer hU hC L.first_open (L.many_open hmany) (L.empty_open hEmpty)
    L.low_order_positive_rn hB.1 hB.2

#print axioms OrderedDefectLimits.first_open
#print axioms OrderedDefectLimits.many_open
#print axioms OrderedDefectLimits.empty_open
#print axioms OrderedDefectLimits.exclude_via_four_transfers
end GreavesMertens
