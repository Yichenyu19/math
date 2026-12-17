import GreavesJointCorrection

open MeasureTheory Set Filter GreavesSecondOrder GreavesQuadratic
open scoped ENNReal BigOperators
namespace GreavesMarkedBudget
noncomputable section

local instance (c : ℝ) : SigmaFinite (openWindowBase c) := by unfold openWindowBase; infer_instance

theorem jointCorrection_first_fubini {C : ℝ → Kernel} {D : Kernel}
    (h : ∀ᵐ p ∂correctionBase.prod correctionBase,
      p.2 < p.1 → kernelSingleton D p.2 ≤ kernelSingleton (C p.1) p.2) :
    ∀ᵐ b ∂correctionBase, ∀ᵐ x ∂openWindowBase b,
      kernelSingleton D x ≤ kernelSingleton (C b) x := by
  have hW : ∀ᵐ b ∂correctionBase, b ∈ Ioo (0:ℝ) (1/2) := ae_restrict_mem measurableSet_Ioo
  filter_upwards [hW,Measure.ae_ae_of_ae_prod h] with b hb h
  have hM : openWindowBase b ≤ correctionBase :=
    Measure.restrict_mono (Ioo_subset_Ioo_right hb.2.le) le_rfl
  filter_upwards [ae_mono hM h,
    ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioo (a := 0) (b := b))] with x hx hx'
  exact hx hx'.2

theorem jointCorrection_symmetric_fubini {C : ℝ → Kernel}
    (h : ∀ n (e : Equiv.Perm (Fin n)), ∀ᵐ p ∂correctionBase.prod (correctionTuple n),
      C p.1 n (p.2 ∘ e) = C p.1 n p.2) :
    ∀ᵐ b ∂correctionBase, ∀ n (e : Equiv.Perm (Fin n)),
      ∀ᵐ z ∂correctionTuple n, C b n (z ∘ e) = C b n z := by
  rw [ae_all_iff]
  intro n
  rw [ae_all_iff]
  intro e
  exact Measure.ae_ae_of_ae_prod (h n e)

theorem jointCorrection_nonneg_fubini {C : ℝ → Kernel}
    (h : ∀ n, ∀ᵐ p ∂correctionBase.prod (correctionTuple n), 0 ≤ C p.1 n p.2) :
    ∀ᵐ b ∂correctionBase, ∀ n, ∀ᵐ z ∂correctionTuple n, 0 ≤ C b n z := by
  rw [ae_all_iff]
  intro n
  exact Measure.ae_ae_of_ae_prod (h n)

theorem jointCorrection_level_fubini {C : ℝ → Kernel}
    (h : ∀ n, ∀ᵐ p ∂correctionBase.prod (correctionTuple n), p.1 < total p.2 →
      packetMobius (kernelOnPacket (C p.1) p.2) Finset.univ = 0) :
    ∀ᵐ b ∂correctionBase, ∀ n, ∀ᵐ z ∂correctionTuple n, b < total z →
      packetMobius (kernelOnPacket (C b) z) Finset.univ = 0 := by
  rw [ae_all_iff]
  intro n
  exact Measure.ae_ae_of_ae_prod (h n)

theorem preBalanceCorrection_of_joint {C : ℝ → Kernel} {D : Kernel}
    (hm : ∀ n, Measurable (fun p : ℝ × (Fin n → ℝ) => C p.1 n p.2))
    (hs : ∀ n (e : Equiv.Perm (Fin n)), ∀ᵐ p ∂correctionBase.prod (correctionTuple n),
      C p.1 n (p.2 ∘ e) = C p.1 n p.2)
    (hn : ∀ n, ∀ᵐ p ∂correctionBase.prod (correctionTuple n), 0 ≤ C p.1 n p.2)
    (hl : ∀ n, ∀ᵐ p ∂correctionBase.prod (correctionTuple n), p.1 < total p.2 →
      packetMobius (kernelOnPacket (C p.1) p.2) Finset.univ = 0)
    (hfirst : ∀ᵐ p ∂correctionBase.prod correctionBase,
      p.2 < p.1 → kernelSingleton D p.2 ≤ kernelSingleton (C p.1) p.2)
    (hFin : jointCorrectionCost C < ∞) :
    Measurable (correctionEmpty C) ∧ (∀ b, 0 ≤ correctionRealCost C b) ∧
    Integrable (fun b => correctionRealCost C b/(1-b)) correctionBase ∧
    (∫ b, correctionRealCost C b/(1-b) ∂correctionBase) = (jointCorrectionCost C).toReal ∧
    (∀ᵐ b ∂correctionBase, ∃ F : Kernel,
      PreBalanceCorrection (extendSmallSym (1/2) D) (correctionEmpty C) (correctionRealCost C) b F) :=
  preBalanceCorrection_bundle hm (jointCorrection_symmetric_fubini hs)
    (jointCorrection_nonneg_fubini hn) (jointCorrection_level_fubini hl)
    (jointCorrection_first_fubini hfirst) hFin

#print axioms jointCorrection_first_fubini
#print axioms jointCorrection_symmetric_fubini
#print axioms jointCorrection_nonneg_fubini
#print axioms jointCorrection_level_fubini
#print axioms preBalanceCorrection_of_joint

end
end GreavesMarkedBudget
