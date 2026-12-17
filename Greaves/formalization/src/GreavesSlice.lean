import GreavesTrace

open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace GreavesQuadratic

def tri (t : ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1+p.2 < t}
def triWeight (k : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :=
  k (t-p.1-p.2) p.1 p.2 / ((t-p.1-p.2)*p.1*p.2)

def oddSlice (k : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :=
  IntegrableOn (triWeight k t) (tri t) plane ∧
    (∀ᵐ p ∂plane.restrict (tri t), 0 ≤ triWeight k t p) ∧
    (∫ p in tri t, triWeight k t p ∂plane) ≤ 6*(1-1/t)

def reflect : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (1/2-z.1, 1/2-z.2)
  invFun z := (1/2-z.1, 1/2-z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  measurable_toFun := by
    change Measurable (fun z : ℝ × ℝ => (1/2-z.1,1/2-z.2)); fun_prop
  measurable_invFun := by
    change Measurable (fun z : ℝ × ℝ => (1/2-z.1,1/2-z.2)); fun_prop

theorem reflect_preserving : MeasurePreserving reflect plane plane := by
  have hr := (measurePreserving_add_left plane ((1/2,1/2) : ℝ × ℝ)).comp
    (Measure.measurePreserving_neg plane)
  convert hr using 1
  ext1 z
  change (1/2-z.1,1/2-z.2) = ((1/2:ℝ)+(-z.1),1/2+(-z.2))
  simp [sub_eq_add_neg]

theorem frequently_of_ae_pos {P : ℝ → Prop} {d : ℝ} (hd : 0 < d)
    (hp : ∀ᵐ x ∂volume.restrict (Ioo 0 d), P x) :
    ∃ᶠ h in 𝓝[>] (0 : ℝ), P h := by
  intro h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε,hε,he⟩ := h
  have hne : volume (Ioo 0 (min d ε)) ≠ 0 :=
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr (lt_min hd hε))).ne'
  obtain ⟨x,hx,hP⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right (min_le_left _ _)) hp)
  exact he (show dist x 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
    exact hx.2.trans_le (min_le_right _ _)) hx.1 hP

theorem triple_square_bound {k : ℝ → ℝ → ℝ → ℝ} {b h : ℝ}
    (hb : b ≤ 1/6) (hh : h ∈ Ioo (0:ℝ) (1/2)) (ho : oddSlice k (1+h)) :
    let P := fun z : ℝ × ℝ => k (z.1+z.2+h) (1/2-z.1) (1/2-z.2)
    IntegrableOn P (box b) plane ∧ (∫ z in box b, |P z| ∂plane) ≤ 6*h := by
  let P := fun z : ℝ × ℝ => k (z.1+z.2+h) (1/2-z.1) (1/2-z.2)
  let U := fun z => triWeight k (1+h) (reflect z)
  let D := fun z : ℝ × ℝ => (z.1+z.2+h)*(1/2-z.1)*(1/2-z.2)
  obtain ⟨hI,hN,hB⟩ := ho
  have h0 := hh.1
  have h1 := hh.2
  have hi : reflect '' box b ⊆ tri (1+h) := by
    rintro _ ⟨z, ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩,rfl⟩
    change 0 < 1/2-z.1 ∧ 0 < 1/2-z.2 ∧ 1/2-z.1+(1/2-z.2) < 1+h
    constructor
    · linarith
    constructor <;> linarith
  have hU : IntegrableOn U (box b) plane :=
    (reflect_preserving.integrableOn_image reflect.measurableEmbedding).mp (hI.mono_set hi)
  have hU0 : ∀ᵐ z ∂plane.restrict (box b), 0 ≤ U z :=
    (reflect_preserving.quasiMeasurePreserving.restrict
      (show MapsTo reflect (box b) (tri (1+h)) from
        fun z hz => hi (mem_image_of_mem _ hz))).ae hN
  have hD : ∀ᵐ z ∂plane.restrict (box b), 0 < D z ∧ D z ≤ 1 ∧ P z = D z * U z := by
    filter_upwards [ae_restrict_mem (μ := plane) (show MeasurableSet (box b) from
      measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
    obtain ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩ := hz
    have hx : 0 < z.1+z.2+h := by linarith
    have hy : 0 < 1/2-z.1 := by linarith
    have hw : 0 < 1/2-z.2 := by linarith
    have hn : 0 < D z := by unfold D; positivity
    refine ⟨hn, ?_, ?_⟩
    · exact (mul_le_of_le_one_right (mul_nonneg hx.le hy.le) (by linarith : 1/2-z.2 ≤ 1)).trans
        ((mul_le_of_le_one_right hx.le (by linarith : 1/2-z.1 ≤ 1)).trans (by linarith))
    · have hU' : U z = P z / D z := by
        dsimp [U,P,D,triWeight,reflect]
        rw [show 1+h-(1/2-z.1)-(1/2-z.2)=z.1+z.2+h by ring]
      rw [hU', mul_div_cancel₀ _ hn.ne']
  have hle : ∀ᵐ z ∂plane.restrict (box b), |P z| ≤ U z := by
    filter_upwards [hD,hU0] with z hz hz'
    rw [hz.2.2, abs_of_nonneg (mul_nonneg hz.1.le hz')]
    exact mul_le_of_le_one_left hz' hz.2.1
  have hmeas : AEStronglyMeasurable P (plane.restrict (box b)) := by
    have hm : Measurable D := by unfold D; fun_prop
    exact (hm.aestronglyMeasurable.mul hU.integrable.aestronglyMeasurable).congr
      (hD.mono (fun _ hz => hz.2.2.symm))
  have hP : IntegrableOn P (box b) plane := by
    apply hU.integrable.mono' hmeas
    simpa only [Real.norm_eq_abs] using hle
  refine ⟨hP, ?_⟩
  calc
    _ ≤ ∫ z in box b, U z ∂plane := integral_mono_ae hP.integrable.abs hU.integrable hle
    _ = ∫ p in reflect '' box b, triWeight k (1+h) p ∂plane :=
      (reflect_preserving.setIntegral_image_emb reflect.measurableEmbedding (triWeight k (1+h)) (box b)).symm
    _ ≤ _ := (setIntegral_mono_set hI hN hi.eventuallySubset).trans hB
    _ ≤ 6*h := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      field_simp
      nlinarith [sq_nonneg h]

#print axioms reflect_preserving
#print axioms frequently_of_ae_pos
#print axioms triple_square_bound
end GreavesQuadratic
