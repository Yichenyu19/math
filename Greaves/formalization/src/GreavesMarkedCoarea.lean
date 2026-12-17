import GreavesMarkedLower

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace GreavesMarkedBudget
open GreavesSecondOrder
noncomputable section

def plane : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

instance : SigmaFinite plane := by unfold plane; infer_instance

def triangle (t : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < t}

def sliceInput (p : ℝ × ℝ) (t : ℝ) : Fin 3 → ℝ :=
  tripleCoordinates p.1 p.2 (t-p.1-p.2)

def rawSlice (D : (Fin 3 → ℝ) → ℝ≥0∞) (t : ℝ) :=
  ∫⁻ p in triangle t, D (sliceInput p t) ∂plane

def coords (z : ℝ × (ℝ × ℝ)) := tripleCoordinates z.2.1 z.2.2 z.1

lemma measurable_coords : Measurable coords := by
  apply Measurable.of_eval
  intro i
  fin_cases i
  · exact measurable_fst.comp measurable_snd
  · exact measurable_snd.comp measurable_snd
  · exact measurable_fst

lemma coords_volume_preserving :
    MeasurePreserving coords ((volume : Measure ℝ).prod plane)
      (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) := by
  have hM := measurable_coords
  refine ⟨hM, ?_⟩
  symm
  apply Measure.pi_eq
  intro S hS
  have hPre : coords ⁻¹' Set.univ.pi S = S 2 ×ˢ (S 0 ×ˢ S 1) := by
    ext z
    change coords z ∈ Set.univ.pi S ↔ z ∈ S 2 ×ˢ (S 0 ×ˢ S 1)
    rw [Set.mem_univ_pi, Set.mem_prod, Set.mem_prod]
    constructor
    · intro h
      exact ⟨h 2,h 0,h 1⟩
    · intro h i
      fin_cases i
      · exact h.2.1
      · exact h.2.2
      · exact h.1
  rw [Measure.map_apply hM (.univ_pi hS), hPre, plane,
    Measure.prod_prod, Measure.prod_prod, Fin.prod_univ_three]
  rw [mul_comm (volume (S 2)), mul_assoc]

lemma total_coords (z : ℝ × (ℝ × ℝ)) : total (coords z) = z.2.1 + z.2.2 + z.1 := by
  simp [total, Fin.sum_univ_three, coords, tripleCoordinates]

def pullback (z : ℝ × (ℝ × ℝ)) : ℝ × (ℝ × ℝ) :=
  (z.1-z.2.1-z.2.2, z.2)

lemma pullback_volume_preserving :
    MeasurePreserving pullback ((volume : Measure ℝ).prod plane)
      ((volume : Measure ℝ).prod plane) := by
  let V : Measure ℝ := volume
  let P := plane
  let : SigmaFinite P := by dsimp [P]; infer_instance
  have hSkew : MeasurePreserving (fun z : (ℝ × ℝ) × ℝ => (z.1,z.2+(-(z.1.1+z.1.2))))
      (P.prod V) (P.prod V) := by
    apply (MeasurePreserving.id P).skew_product (g := fun p x => x+(-(p.1+p.2)))
    · change Measurable (fun z : (ℝ × ℝ) × ℝ => z.2+(-(z.1.1+z.1.2)))
      fun_prop
    · exact ae_of_all _ (fun p => (measurePreserving_add_right V (-(p.1+p.2))).map_eq)
  have hmp := (Measure.measurePreserving_swap (μ := P) (ν := V)).comp
    (hSkew.comp (Measure.measurePreserving_swap (μ := V) (ν := P)))
  convert hmp using 1
  funext z
  apply Prod.ext
  · change z.1-z.2.1-z.2.2 = z.1+(-(z.2.1+z.2.2)); ring
  · rfl

def cube : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ => Ioo 0 2)

def slab (ε : ℝ) : Set (Fin 3 → ℝ) := cube ∩ total ⁻¹' Ioo 1 (1+ε)

lemma measurableSet_slab (ε : ℝ) : MeasurableSet (slab ε) := by
  have hc : MeasurableSet cube := by
    change MeasurableSet (Set.univ.pi (fun _ : Fin 3 => Ioo 0 2))
    exact .univ_pi (fun _ => measurableSet_Ioo)
  exact hc.inter (measurable_total measurableSet_Ioo)

lemma simplexMass_as_indicator (ε : ℝ) (D : (Fin 3 → ℝ) → ℝ≥0∞) :
    simplexMass ε D =
      ∫⁻ z, (slab ε).indicator D z ∂Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := by
  classical
  have hcube : box 3 =
      (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict cube := by
    exact (Measure.restrict_pi_pi (fun _ : Fin 3 => (volume : Measure ℝ)) (fun _ => Ioo 0 2)).symm
  unfold simplexMass
  rw [hcube, lintegral_indicator (measurableSet_slab ε)]
  have hset : (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict (slab ε) =
      ((Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict cube).restrict
        (total ⁻¹' Ioo 1 (1+ε)) := by
    rw [Measure.restrict_restrict (measurable_total measurableSet_Ioo)]
    unfold slab; rw [inter_comm]
  rw [hset, ← lintegral_indicator (measurable_total measurableSet_Ioo)]
  congr 1
  funext z
  rw [Set.indicator_apply]
  by_cases h : total z ∈ Ioo 1 (1+ε) <;> simp [Set.mem_preimage, h]

lemma measurableSet_triangle (t : ℝ) : MeasurableSet (triangle t) := by
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))

theorem simplexMass_eq_lintegral_slice {ε : ℝ} (he : ε < 1)
    {D : (Fin 3 → ℝ) → ℝ≥0∞} (hD : Measurable D) :
    simplexMass ε D =
      ∫⁻ t in Ioo 1 (1+ε), rawSlice D t ∂(volume : Measure ℝ) := by
  classical
  rw [simplexMass_as_indicator]
  have hm : Measurable ((slab ε).indicator D) := hD.indicator (measurableSet_slab ε)
  rw [← coords_volume_preserving.lintegral_comp hm]
  have hpull := pullback_volume_preserving.lintegral_comp (hm.comp measurable_coords)
  simp only [Function.comp_apply] at hpull
  rw [← hpull]
  have hsplit := lintegral_prod (μ := (volume : Measure ℝ)) (ν := plane) _ (((hm.comp measurable_coords).comp pullback_volume_preserving.measurable).aemeasurable)
  simp only [Function.comp_apply] at hsplit
  rw [hsplit]
  rw [← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Ioo 1 (1+ε)
  · rw [Set.indicator_of_mem ht]
    unfold rawSlice
    rw [← lintegral_indicator (measurableSet_triangle t)]
    apply lintegral_congr
    intro p
    have hcoords : coords (pullback (t,p)) = sliceInput p t := rfl
    rw [Set.indicator_apply, Set.indicator_apply, hcoords]
    have htot : total (sliceInput p t) = t := by
      change total (coords (pullback (t,p))) = t
      rw [total_coords]
      unfold pullback
      ring
    have hiff : sliceInput p t ∈ slab ε ↔ p ∈ triangle t := by
      simp only [slab, mem_inter_iff, cube, mem_univ_pi, mem_preimage, htot]
      constructor
      · rintro ⟨h,_⟩
        exact ⟨(h 0).1,(h 1).1,by have hh := (h 2).1; change 0 < t-p.1-p.2 at hh; linarith⟩
      · intro h
        rcases h with ⟨hy,hz,hs⟩
        refine ⟨?_, ht⟩
        intro i
        fin_cases i
        · change p.1 ∈ Ioo 0 2; exact ⟨hy, by linarith [ht.2]⟩
        · change p.2 ∈ Ioo 0 2; exact ⟨hz, by linarith [ht.2]⟩
        · change t-p.1-p.2 ∈ Ioo 0 2; exact ⟨by linarith, by linarith [ht.2]⟩
    by_cases hp : p ∈ triangle t
    · simp only [hiff.mpr hp, hp, ite_true]
    · have hh : ¬ sliceInput p t ∈ slab ε := fun h => hp (hiff.mp h)
      simp only [hh, hp, ite_false]
  · rw [Set.indicator_of_notMem ht]
    have hh (p : ℝ × ℝ) : coords (pullback (t,p)) ∉ slab ε := by
      intro h
      apply ht
      have htot : total (coords (pullback (t,p))) = t := by
        rw [total_coords]; unfold pullback; ring
      exact htot ▸ h.2
    change (∫⁻ p, (slab ε).indicator D (coords (pullback (t,p))) ∂plane) = 0
    simp only [Set.indicator_of_notMem (hh _), lintegral_zero]

#print axioms coords_volume_preserving
#print axioms pullback_volume_preserving
#print axioms simplexMass_as_indicator
#print axioms simplexMass_eq_lintegral_slice

end
end GreavesMarkedBudget
