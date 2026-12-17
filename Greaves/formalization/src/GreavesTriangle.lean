import GreavesSlice

open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace GreavesQuadratic

theorem tri_measurable (t : ℝ) : MeasurableSet (tri t) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))

theorem tri_subset_box {t s : ℝ} (ht : t ≤ s) : tri t ⊆ box s := by
  rintro z ⟨hx,hy,hs⟩
  exact ⟨⟨hx,by linarith⟩,⟨hy,by linarith⟩⟩

theorem tri_mono {t s : ℝ} (ht : t ≤ s) : tri t ⊆ tri s := by
  rintro z ⟨hx,hy,hs⟩
  exact ⟨hx,hy,hs.trans_le ht⟩

theorem tri_integrable_snd {t : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 t)) : IntegrableOn (fun z => f z.2) (tri t) plane := by
  have hi : IntegrableOn (fun z : ℝ × ℝ => f z.2) (box t) plane := by
    rw [IntegrableOn, box, plane, ← Measure.prod_restrict]
    exact hf.integrable.comp_snd _
  exact hi.mono_set (tri_subset_box le_rfl)

theorem tri_integral_snd {t : ℝ} {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo 0 t)) :
    (∫ z in tri t, f z.2 ∂plane) = ∫ y in Ioo 0 t, (t-y)*f y := by
  have hi := (integrable_indicator_iff (tri_measurable t)).mpr (tri_integrable_snd hf)
  rw [← integral_indicator (tri_measurable t), integral_prod_symm _ hi,
    ← integral_indicator (measurableSet_Ioo (a := (0:ℝ)) (b := t))]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Ioo 0 t
  · rw [indicator_of_mem hy]
    have he : (fun x => (tri t).indicator (fun z => f z.2) (x,y)) =
        (Ioo (0:ℝ) (t-y)).indicator (fun _ => f y) := by
      ext x
      have hm : (x,y) ∈ tri t ↔ x ∈ Ioo (0:ℝ) (t-y) := by
        change (0 < x ∧ 0 < y ∧ x+y<t) ↔ 0<x ∧ x<t-y
        rw [and_iff_right hy.1,lt_sub_iff_add_lt]
      simp only [Set.indicator,hm]
    rw [he,integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,
      Real.volume_real_Ioo_of_le (sub_nonneg.mpr hy.2.le), sub_zero]
  · rw [indicator_of_notMem hy]
    have he : (fun x => (tri t).indicator (fun z => f z.2) (x,y)) = (fun _ => 0) := by
      ext x
      exact indicator_of_notMem (show (x,y) ∉ tri t from
        fun h => hy (tri_subset_box le_rfl h).2) _
    rw [he,integral_zero]

theorem tri_integral_const {t : ℝ} (ht : 0 ≤ t) (d : ℝ) :
    (∫ _ in tri t, d ∂plane) = d*t^2/2 := by
  have hi : IntegrableOn (fun _ : ℝ => d) (Ioo 0 t) := integrableOn_const
    (by simp [Real.volume_Ioo])
  rw [tri_integral_snd hi, integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_sub intervalIntegrable_const
      (show IntervalIntegrable (fun x : ℝ => x) volume 0 t from continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const, smul_eq_mul,
    integral_id]
  ring

theorem thin_triangle_formula {t : ℝ} (ht : 1 < t)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 t))
    (hz : ∀ᵐ y ∂volume.restrict (Ioo 0 t), 1/2 < y → f y = 0) :
    (∫ z in tri t, f z.2 ∂plane) =
    t*(∫ y in Ioo (0:ℝ) (1/2), f y) -
      (∫ y in Ioo (0:ℝ) (1/2), y*f y) := by
  have hs : Ioo (0:ℝ) (1/2) ⊆ Ioo 0 t := Ioo_subset_Ioo_right (by linarith)
  have hI := hf.mono_set hs
  have hmul : IntegrableOn (fun y => y*f y) (Ioo (0:ℝ) (1/2)) := by
    apply hI.integrable.bdd_mul measurable_id.aestronglyMeasurable (c := 1)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy
    rw [id_eq, Real.norm_eq_abs, abs_of_pos hy.1]
    linarith [hy.2]
  rw [tri_integral_snd hf]
  have he : (∫ y in Ioo 0 t, (t-y)*f y) = ∫ y in Ioo 0 (1/2), (t-y)*f y := by
    apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet hs
    filter_upwards [ae_imp_of_ae_restrict hz,Measure.ae_ne volume (1/2:ℝ)] with y hy hne
    rintro ⟨h,h'⟩
    have hle : 1/2 < y := lt_of_le_of_ne (le_of_not_gt (fun hh => h' ⟨h.1, hh⟩)) hne.symm
    rw [hy h hle,mul_zero]
  rw [he]
  simp_rw [sub_mul]
  rw [integral_sub (hI.integrable.const_mul t) hmul.integrable, integral_const_mul]

#print axioms tri_measurable
#print axioms tri_subset_box
#print axioms tri_mono
#print axioms tri_integrable_snd
#print axioms tri_integral_snd
#print axioms tri_integral_const
#print axioms thin_triangle_formula
end GreavesQuadratic
