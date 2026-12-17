import GreavesActualLimitBudget
import GreavesOrderedPositiveMass

open Set Finset Filter MeasureTheory GreavesQuadratic GreavesSecondOrder GreavesMarkedBudget GreavesSupport
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace GreavesMertens

variable {s : ActualR36DefectSequence}

theorem orderedDefectLimits_low_mass_half (L : OrderedDefectLimits s) :
    (1/2 : ℝ) ≤ (L.U 0 true).mass.toReal + (L.U 1 true).mass.toReal := by
  let m := (L.U 0 true).mass.toReal + (L.U 1 true).mass.toReal
  have ht₀ := (NNReal.continuous_coe.tendsto (L.U 0 true).mass).comp (L.small_tendsto 0 true).mass
  have ht₁ := (NNReal.continuous_coe.tendsto (L.U 1 true).mass).comp (L.small_tendsto 1 true).mass
  have ht := ht₀.add ht₁
  by_contra! hb
  let ε : ℝ := (1/2-m)/2
  have hε : 0 < ε := by unfold ε m; linarith
  have he := (s.singleton_nontrivial ε hε).filter_mono L.refines
  have hEvt : ∀ᶠ j in (L.V : Filter ℕ),
      1/2-ε ≤ ((actualSmallOrdered (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j)
        (s.coefficients j) 0 true).mass : ℝ) +
      ((actualSmallOrdered (s.D j) (s.deleted j) (s.exceptions j) (s.probabilities j)
        (s.coefficients j) 1 true).mass : ℝ) := by
    filter_upwards [he] with j hj
    rw [actual_small_low_order_masses _ _ _ _ (s.normalized j).1]
    exact hj
  have h := ge_of_tendsto ht hEvt
  change (1/2:ℝ)-ε ≤ m at h
  unfold ε m at h
  linarith

lemma orderedDefectLimits_u_order_eq_of_ac (L : OrderedDefectLimits s) (σ : Bool)
    (n : ℕ) (hAC : (L.U n σ : Measure _) ≪ orderedSmallReference n) :
    (n.factorial : ℝ≥0∞)⁻¹ *
      (∫⁻ z, (ENNReal.ofReal (L.u σ n z) * ∏ i, ENNReal.ofReal (z i)⁻¹)
        ∂tupleMeasure (openWindowBase (1/2)) n) =
      normalizedOrderedMassENN n (L.U n σ) := by
  rw [integral_u_eq_reference_rn, normalizedOrderedMassENN, ← setLIntegral_univ,
    Measure.setLIntegral_rnDeriv' hAC MeasurableSet.univ]

/-- The saved closed-cube mass in degrees 0 and 1 is exactly retained by
the density if those two particular measures are absolutely continuous.
No such assertion is needed for orders ≥2 or any other sign component. -/
theorem orderedDefectLimits_retention_from_low_order_ac (L : OrderedDefectLimits s)
    (h0 : (L.U 0 true : Measure _) ≪ orderedSmallReference 0)
    (h1 : (L.U 1 true : Measure _) ≪ orderedSmallReference 1) :
    (1/2 : ℝ≥0∞) ≤ smallPacketMass (L.u true) := by
  have hh := ENNReal.ofReal_le_ofReal (orderedDefectLimits_low_mass_half L)
  have he (n : ℕ) (hn : n.factorial = 1) :
      normalizedOrderedMassENN n (L.U n true) = ENNReal.ofReal ((L.U n true).mass : ℝ) := by
    rw [normalizedOrderedMassENN_eq_ofReal,normalizedOrderedMass,hn,Nat.cast_one,div_one]
  have hv : ENNReal.ofReal (1/2) = (1/2 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (show (0:ℝ) < 2 by norm_num)]
    norm_num
  rw [hv, ENNReal.ofReal_add (NNReal.coe_nonneg _) (NNReal.coe_nonneg _),
    ← he 0 rfl, ← he 1 rfl] at hh
  apply hh.trans
  rw [← orderedDefectLimits_u_order_eq_of_ac L true 0 h0,
    ← orderedDefectLimits_u_order_eq_of_ac L true 1 h1]
  unfold smallPacketMass
  have hT := ENNReal.sum_le_tsum (s := ({0,1} : Finset ℕ))
    (f := fun n => (n.factorial : ℝ≥0∞)⁻¹ *
      (∫⁻ z, (ENNReal.ofReal (L.u true n z) * ∏ i, ENNReal.ofReal (z i)⁻¹)
        ∂tupleMeasure (openWindowBase (1/2)) n))
  simpa only [sum_insert (by simp : 0 ∉ ({1} : Finset ℕ)), sum_singleton] using hT

theorem orderedDefectLimits_rn_budget_from_low_order_ac (L : OrderedDefectLimits s)
    (h0 : (L.U 0 true : Measure _) ≪ orderedSmallReference 0)
    (h1 : (L.U 1 true : Measure _) ≪ orderedSmallReference 1) :
    smallPacketMass (L.u true) < ∞ ∧
      smallPacketMass (L.u false) + jointCorrectionCost (L.v true) ≤ smallPacketMass (L.u true) :=
  orderedDefectLimits_rn_budget_of_retention L (orderedDefectLimits_retention_from_low_order_ac L h0 h1)

#print axioms orderedDefectLimits_low_mass_half
#print axioms orderedDefectLimits_retention_from_low_order_ac
#print axioms orderedDefectLimits_rn_budget_from_low_order_ac

end GreavesMertens
