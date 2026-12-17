import GreavesThinBandCardinality

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget Finset
open scoped ENNReal BigOperators
noncomputable section
namespace GreavesQuadratic

def thinSmall : Set ℝ := Ioo 0 (1/2)
def thinStrip (h : ℝ) : Set ℝ := Ioo (1/2) (1/2+h)
def thinMixedSet (h : ℝ) : Set (ℝ×ℝ) :=
  {z | z.1 ∈ thinSmall ∧ z.2 ∈ Ioo (1-z.1) (1+h-z.1)}

def singletonThinCost (D : Kernel) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (max (kernelSingleton D x) 0 / (x*(1-x)))

def thinMixedMajorant (D : Kernel) (h : ℝ) (z : ℝ×ℝ) : ℝ≥0∞ :=
  (thinMixedSet h).indicator (fun w => singletonThinCost D w.1) z

def emptyPositive (D : Kernel) : ℝ := max (D 0 Fin.elim0) 0

def thinBigMajorant (D : Kernel) (h : ℝ) (z : ℝ×ℝ) : ℝ≥0∞ :=
  (thinStrip h ×ˢ thinStrip h).indicator (fun _ => ENNReal.ofReal (4*emptyPositive D)) z

lemma measurable_thinMixedSet (h : ℝ) : MeasurableSet (thinMixedSet h) := by
  change MeasurableSet ((Prod.fst ⁻¹' thinSmall) ∩
    ({z : ℝ×ℝ | 1-z.1 < z.2} ∩ {z : ℝ×ℝ | z.2 < 1+h-z.1}))
  exact (measurable_fst measurableSet_Ioo).inter
    ((measurableSet_lt (by fun_prop) measurable_snd).inter (measurableSet_lt measurable_snd (by fun_prop)))

lemma measurable_singletonThinCost {D : Kernel} (hD : ∀ n, Measurable (D n)) :
    Measurable (singletonThinCost D) := by
  have hm : Measurable (kernelSingleton D) := (hD 1).comp (by fun_prop)
  unfold singletonThinCost
  fun_prop

lemma measurable_thinMixedMajorant {D : Kernel} (hD : ∀ n, Measurable (D n)) (h : ℝ) :
    Measurable (thinMixedMajorant D h) :=
  ((measurable_singletonThinCost hD).comp measurable_fst).indicator (measurable_thinMixedSet h)

lemma measurable_thinBigMajorant (D : Kernel) (h : ℝ) : Measurable (thinBigMajorant D h) :=
  measurable_const.indicator ((measurableSet_Ioo).prod measurableSet_Ioo)

theorem lintegral_thinMixedMajorant {D : Kernel} (hD : ∀ n, Measurable (D n)) (h : ℝ) :
    (∫⁻ z, thinMixedMajorant D h z ∂(volume : Measure ℝ).prod volume) =
      ENNReal.ofReal h * ∫⁻ x in thinSmall, singletonThinCost D x := by
  rw [lintegral_prod _ (measurable_thinMixedMajorant hD h).aemeasurable,
    ← lintegral_const_mul _ (measurable_singletonThinCost hD),
    ← lintegral_indicator (show MeasurableSet thinSmall from measurableSet_Ioo)]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ thinSmall
  · have he (y : ℝ) : thinMixedMajorant D h (x,y) =
        (Ioo (1-x) (1+h-x)).indicator (fun _ => singletonThinCost D x) y := by
      unfold thinMixedMajorant
      by_cases hy : y ∈ Ioo (1-x) (1+h-x)
      · exact (Set.indicator_of_mem (show (x,y) ∈ thinMixedSet h from ⟨hx,hy⟩) _).trans
          (Set.indicator_of_mem hy (fun _ : ℝ => singletonThinCost D x)).symm
      · exact (Set.indicator_of_notMem (show (x,y) ∉ thinMixedSet h from fun h => hy h.2) _).trans
          (Set.indicator_of_notMem hy _).symm
    simp_rw [he, Set.indicator_of_mem hx]
    rw [lintegral_indicator measurableSet_Ioo, lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Ioo]
    rw [show 1+h-x-(1-x) = h by ring, mul_comm]
  · have he (y : ℝ) : thinMixedMajorant D h (x,y) = 0 :=
      Set.indicator_of_notMem (show (x,y) ∉ thinMixedSet h from fun h => hx h.1) _
    simp_rw [he, Set.indicator_of_notMem hx, lintegral_zero]

theorem lintegral_thinBigMajorant (D : Kernel) (h : ℝ) :
    (∫⁻ z, thinBigMajorant D h z ∂(volume : Measure ℝ).prod volume) =
      ENNReal.ofReal (4*emptyPositive D) * (ENNReal.ofReal h)^2 := by
  unfold thinBigMajorant thinStrip
  rw [lintegral_indicator ((measurableSet_Ioo).prod measurableSet_Ioo),
    lintegral_const, Measure.restrict_apply_univ, Measure.prod_prod]
  simp only [thinStrip, Real.volume_Ioo, show 1/2+h-(1/2) = h by ring]
  rw [pow_two]

theorem lintegral_thinMixedMajorant_swap {D : Kernel} (hD : ∀ n, Measurable (D n)) (h : ℝ) :
    (∫⁻ z : ℝ×ℝ, thinMixedMajorant D h z.swap ∂(volume : Measure ℝ).prod volume) =
      ENNReal.ofReal h * ∫⁻ x in thinSmall, singletonThinCost D x := by
  rw [← lintegral_map (measurable_thinMixedMajorant hD h) measurable_swap, Measure.prod_swap,
    lintegral_thinMixedMajorant hD h]

#print axioms lintegral_thinMixedMajorant
#print axioms lintegral_thinBigMajorant
#print axioms lintegral_thinMixedMajorant_swap

end GreavesQuadratic
