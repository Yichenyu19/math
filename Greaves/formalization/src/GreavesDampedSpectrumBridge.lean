import GreavesOddRightLoss
import GreavesActualDampedWindow

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 700000

lemma measurePreserving_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {e : α → β} (he : MeasurePreserving e μ ν)
    {f : β → ℝ≥0∞} (hf : Measurable f) :
    MeasurePreserving e (μ.withDensity (f ∘ e)) (ν.withDensity f) := by
  refine ⟨he.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply he.measurable hs, withDensity_apply _ (he.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (he.measurable hs), ← lintegral_indicator hs,
    ← he.lintegral_comp (hf.indicator hs)]
  apply lintegral_congr
  intro x
  by_cases hx : e x ∈ s
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (show x ∈ e ⁻¹' s from hx)]; rfl
  · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (show x ∉ e ⁻¹' s from hx)]

def tupleDensity (n : ℕ) (f : ℝ → ℝ≥0∞) (z : Fin n → ℝ) := ∏ i, f (z i)

lemma measurable_tupleDensity {f : ℝ → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable (tupleDensity n f) := by unfold tupleDensity; fun_prop

lemma cons_preserving_const (μ : Measure ℝ) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (fun z : ℝ × (Fin n → ℝ) => Fin.cons z.1 z.2)
      (μ.prod (GreavesSupport.tupleMeasure μ n)) (GreavesSupport.tupleMeasure μ (n+1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hem : MeasurePreserving e.symm (μ.prod (GreavesSupport.tupleMeasure μ n))
      (GreavesSupport.tupleMeasure μ (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (0:Fin (n+1))).symm
  convert hem using 1
  funext z
  exact (Fin.insertNth_zero' _ _).symm

theorem tupleMeasure_withDensity_const (μ : Measure ℝ) [SigmaFinite μ]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) [SigmaFinite (μ.withDensity f)] (n : ℕ) :
    GreavesSupport.tupleMeasure (μ.withDensity f) n =
      (GreavesSupport.tupleMeasure μ n).withDensity (tupleDensity n f) := by
  induction n with
  | zero =>
    have he : GreavesSupport.tupleMeasure (μ.withDensity f) 0 =
        GreavesSupport.tupleMeasure μ 0 := by
      apply Measure.pi_eq
      intro s hs; simp
    rw [he, show tupleDensity 0 f = fun _ => 1 by funext z; simp [tupleDensity],
      withDensity_const, one_smul]
  | succ n ih =>
    have hW := (cons_preserving_const (μ.withDensity f) n).map_eq
    have hBase := cons_preserving_const μ n
    have hD := (measurePreserving_withDensity_comp hBase (measurable_tupleDensity hf (n+1))).map_eq
    rw [← hW, ih, prod_withDensity hf (measurable_tupleDensity hf n), ← hD]
    congr 2
    funext z
    simp [tupleDensity, Function.comp_apply, Fin.prod_univ_succ, Fin.cons_zero,Fin.cons_succ]

lemma boundedPositiveBox_restrict_radial_eq (R : ℝ) (n : ℕ) :
    (GreavesSupport.tupleMeasure ((volume : Measure ℝ).restrict (Ioc 0 R)) n).restrict
      {z | total z ≤ R} = (positiveBox n).restrict {z | total z ≤ R} := by
  let V := GreavesSupport.tupleMeasure volume n
  have hp : positiveBox n = V.restrict (Set.univ.pi (fun _ => Ioi 0)) :=
    (Measure.restrict_pi_pi _ _).symm
  have hb : GreavesSupport.tupleMeasure ((volume : Measure ℝ).restrict (Ioc 0 R)) n =
      V.restrict (Set.univ.pi (fun _ => Ioc 0 R)) := (Measure.restrict_pi_pi _ _).symm
  have hs : MeasurableSet {z : Fin n → ℝ | total z ≤ R} :=
    measurableSet_le measurable_total measurable_const
  rw [hp,hb, Measure.restrict_restrict hs, Measure.restrict_restrict hs]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_setOf_eq, mem_univ_pi, mem_Ioc, mem_Ioi]
  constructor
  · rintro ⟨hz,h⟩
    exact ⟨hz,fun i => (h i).1⟩
  · rintro ⟨hz,h⟩
    exact ⟨hz,fun i => ⟨h i,(coordinate_le_total (fun i => (h i).le) i).trans hz⟩⟩

theorem dampedWindow_tuple_linIntegral_radial (a R : ℝ) (ha : 0 ≤ a) (n : ℕ)
    (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z in {z | total z ≤ R}, F z ∂GreavesSupport.tupleMeasure
      (GreavesSupport.dampedWindow a R) n) =
    ∫⁻ z in {z | total z ≤ R}, (dampedWeight a z *
      ∏ i, ENNReal.ofReal (z i)⁻¹) * F z ∂positiveBox n := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 R)
  let f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (GreavesSupport.damp a x / x)
  have hf : Measurable f := by unfold f GreavesSupport.damp; fun_prop
  have : SigmaFinite (μ.withDensity f) := by
    change SigmaFinite (GreavesSupport.dampedWindow a R)
    infer_instance
  have hWd : GreavesSupport.tupleMeasure (GreavesSupport.dampedWindow a R) n =
      (GreavesSupport.tupleMeasure μ n).withDensity (tupleDensity n f) :=
    tupleMeasure_withDensity_const μ f hf n
  have hs : MeasurableSet {z : Fin n → ℝ | total z ≤ R} :=
    measurableSet_le measurable_total measurable_const
  rw [hWd, restrict_withDensity hs,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_tupleDensity hf n) hF]
  change (∫⁻ z in {z | total z ≤ R}, (tupleDensity n f z * F z) ∂GreavesSupport.tupleMeasure μ n) = _
  rw [boundedPositiveBox_restrict_radial_eq R n]
  apply lintegral_congr_ae
  filter_upwards [ae_mono (μ := (positiveBox n).restrict {z | total z ≤ R})
    Measure.restrict_le_self (positiveBox_ae n)] with z hz
  congr 1
  unfold tupleDensity dampedWeight
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => keep_nonneg ha (hz i).le),
      ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  change ENNReal.ofReal (keep a (z i) / (z i)) =
    ENNReal.ofReal (keep a (z i)) * ENNReal.ofReal (z i)⁻¹
  rw [← ENNReal.ofReal_mul (keep_nonneg ha (hz i).le), div_eq_mul_inv]

#print axioms measurePreserving_withDensity_comp
#print axioms cons_preserving_const
#print axioms tupleMeasure_withDensity_const
#print axioms boundedPositiveBox_restrict_radial_eq
#print axioms dampedWindow_tuple_linIntegral_radial

end
end GreavesMarkedBudget
