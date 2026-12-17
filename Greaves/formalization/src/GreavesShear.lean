import GreavesCopositive
import Mathlib.MeasureTheory.Group.Prod

/-!
The two-dimensional shear in the R36 boundary quadratic test.
No mass is assigned to the line x+y=1/2. All applications use a.e.
statements, not diagonal evaluation.
-/

open Filter MeasureTheory Set
open scoped Topology

noncomputable section
namespace GreavesQuadratic

abbrev plane : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
def box (b : ℝ) := Ioo (0:ℝ) b ×ˢ Ioo (0:ℝ) b
def window (b : ℝ) := Ioo (0:ℝ) b ×ˢ Ioo (0:ℝ) (1/2)
def strip (b : ℝ) := Ioo (0:ℝ) (2*b) ×ˢ Ioo (1/2-b : ℝ) (1/2)

def shear : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun z := (z.1+z.2, 1/2-z.1)
  invFun z := (1/2-z.2, z.1-(1/2-z.2))
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
  measurable_toFun := by
    change Measurable (fun z : ℝ × ℝ => (z.1+z.2, 1/2-z.1))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : ℝ × ℝ => (1/2-z.2, z.1-(1/2-z.2)))
    fun_prop

theorem shear_preserving : MeasurePreserving shear plane plane := by
  have h₁ : MeasurePreserving (fun z : ℝ × ℝ => (z.1+z.2,-z.1)) plane plane :=
    measurePreserving_add_prod_neg_right volume volume
  have h₂ := measurePreserving_add_left plane ((0,1/2) : ℝ × ℝ)
  convert h₂.comp h₁ using 1
  ext1 z
  change (z.1+z.2, 1/2-z.1) = ((0:ℝ)+(z.1+z.2),1/2+(-z.1))
  simp [sub_eq_add_neg]

theorem shear_image_strip (b : ℝ) : shear '' box b ⊆ strip b := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨⟨hu, hu'⟩, ⟨hv, hv'⟩⟩ := hp
  change (0 < p.1 + p.2 ∧ p.1 + p.2 < 2*b) ∧
    1/2-b < 1/2-p.1 ∧ 1/2-p.1 < 1/2
  constructor <;> constructor <;> linarith

theorem triangle_in_image (b : ℝ) {p : ℝ × ℝ} (hp : p ∈ window b) (hs : 1/2 < p.1+p.2) :
    p ∈ shear '' box b := by
  obtain ⟨⟨hu, hu'⟩, ⟨hv, hv'⟩⟩ := hp
  refine ⟨shear.symm p, ?_, shear.apply_symm_apply p⟩
  change (0 < 1/2-p.2 ∧ 1/2-p.2 < b) ∧ 0 < p.1-(1/2-p.2) ∧ p.1-(1/2-p.2) < b
  constructor <;> constructor <;> linarith

theorem ae_off_half_line : ∀ᵐ p ∂plane, p.1+p.2 ≠ 1/2 := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1+p.2 ≠ 1/2} :=
    (measurableSet_eq_fun (measurable_fst.add measurable_snd) measurable_const).compl
  apply (Measure.ae_prod_iff_ae_ae hs).mpr
  filter_upwards with x
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) (1/2-x)] with y hy
  intro he
  exact hy (by linarith)

theorem boxIntegral_eq (f : ℝ × ℝ → ℝ) (b : ℝ) :
    (∫ z in box b, f (shear z) ∂plane) = ∫ z in shear '' box b, f z ∂plane :=
  (shear_preserving.setIntegral_image_emb shear.measurableEmbedding f (box b)).symm

theorem boxIntegral_swap (f : ℝ × ℝ → ℝ) (b : ℝ) :
    (∫ z in box b, f z.swap ∂plane) = ∫ z in box b, f z ∂plane :=
  setIntegral_prod_swap (Ioo 0 b) (Ioo 0 b) f

theorem boxIntegrable_of_strip {f : ℝ × ℝ → ℝ} {b : ℝ} (hi : IntegrableOn f (strip b) plane) :
    IntegrableOn (fun z => f (shear z)) (box b) plane :=
  (shear_preserving.integrableOn_image shear.measurableEmbedding).mp
    (hi.mono_set (shear_image_strip b))

theorem boxIntegral_upper {f : ℝ × ℝ → ℝ} {b : ℝ} (hi : IntegrableOn f (strip b) plane)
    (hf : ∀ᵐ z ∂plane.restrict (strip b), 0 ≤ f z) :
    (∫ z in box b, f (shear z) ∂plane) ≤ ∫ z in strip b, f z ∂plane := by
  rw [boxIntegral_eq]
  exact setIntegral_mono_set hi hf (Eventually.of_forall (fun _ hz => shear_image_strip b hz))

theorem boxIntegral_lower {f : ℝ × ℝ → ℝ} {b : ℝ}
    (hi : IntegrableOn f (strip b) plane) (hf : ∀ᵐ z ∂plane.restrict (strip b), 0 ≤ f z)
    (hzero : ∀ᵐ z ∂plane.restrict (window b), z.1+z.2 < 1/2 → f z = 0) :
    (∫ z in window b, f z ∂plane) ≤ ∫ z in box b, f (shear z) ∂plane := by
  let area := {z : ℝ × ℝ | 1/2 < z.1+z.2}
  have harea : MeasurableSet area := measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  have he : (∫ z in window b, f z ∂plane) =
      ∫ z in area ∩ window b, f z ∂plane := by
    rw [← Measure.restrict_restrict harea, ← integral_indicator harea]
    apply integral_congr_ae
    filter_upwards [hzero, ae_restrict_of_ae ae_off_half_line] with z hz hn
    by_cases h : z ∈ area
    · simp [h]
    · have hl : z.1+z.2 < 1/2 := lt_of_le_of_ne (le_of_not_gt h) hn
      simp [h, hz hl]
  rw [he, boxIntegral_eq]
  exact setIntegral_mono_set (hi.mono_set (shear_image_strip b))
    (ae_restrict_of_ae_restrict_of_subset (shear_image_strip b) hf)
    (Eventually.of_forall (fun _ hz => triangle_in_image b hz.2 hz.1))

#print axioms shear_preserving
#print axioms shear_image_strip
#print axioms triangle_in_image
#print axioms ae_off_half_line
#print axioms boxIntegral_eq
#print axioms boxIntegral_swap
#print axioms boxIntegrable_of_strip
#print axioms boxIntegral_upper
#print axioms boxIntegral_lower
end GreavesQuadratic

