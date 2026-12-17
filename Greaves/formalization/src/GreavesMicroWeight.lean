import GreavesShear

open Filter MeasureTheory Set
open scoped Topology
noncomputable section

namespace GreavesQuadratic

def oneWindow : Set ℝ := Ioo 0 1
def unitBox : Set (ℝ × ℝ) := oneWindow ×ˢ oneWindow
def Wone (a : ℝ) (c : ℝ → ℝ) (x : ℝ) := W a x * c x
def Wpair (a : ℝ) (g : ℝ → ℝ → ℝ) (z : ℝ × ℝ) := W a z.1 * g z.1 z.2
def dMass (a b : ℝ) (c : ℝ → ℝ) := ∫ x in Ioo 0 b, Wone a c x
def edgeMass (a b : ℝ) (g : ℝ → ℝ → ℝ) :=
  ∫ z in window b, Wpair a g z ∂plane

theorem W_nonneg {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) : 0 ≤ W a x := by
  unfold W
  positivity

theorem Wone_integrable {a : ℝ} (ha : 0 ≤ a) {c : ℝ → ℝ}
    (hc : IntegrableOn (fun x => c x / x) oneWindow) :
    IntegrableOn (Wone a c) oneWindow := by
  let v := volume.restrict oneWindow
  have hi : Integrable (fun x => c x / x) v := hc
  have he : AEStronglyMeasurable (fun x => Real.exp (-x*a)) v := by
    apply Measurable.aestronglyMeasurable
    fun_prop
  have h₁ : Integrable (fun x => a * Real.exp (-x*a) * (c x/x)) v := by
    apply (hi.norm.const_mul a).mono' ((he.const_mul a).mul hi.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo
      (a := (0:ℝ)) (b := 1))] with x hx
    have hh : Real.exp (-x*a) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.1.le) ha)
    change ‖a * Real.exp (-x*a) * (c x/x)‖ ≤ a * ‖c x/x‖
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ a * Real.exp (-x*a) by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ha hh) (norm_nonneg _)
  exact h₁.congr (Eventually.of_forall (fun x => by unfold Wone W; ring))

theorem Wpair_integrable {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ → ℝ}
    (hg : IntegrableOn (fun z => g z.1 z.2 / (z.1*z.2)) unitBox plane) :
    IntegrableOn (Wpair a g) unitBox plane := by
  let v := plane.restrict unitBox
  let f := fun z : ℝ × ℝ => g z.1 z.2/(z.1*z.2)
  have hi : Integrable f v := hg
  let w := fun z : ℝ × ℝ => a * Real.exp (-z.1*a) * z.2
  have hw : Measurable w := by unfold w; fun_prop
  have hset : MeasurableSet unitBox := measurableSet_Ioo.prod measurableSet_Ioo
  have h₁ : Integrable (fun z => w z * f z) v := by
    apply (hi.norm.const_mul a).mono' (hw.aestronglyMeasurable.mul hi.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem (μ := plane) hset] with z hz
    have hx : 0 < z.1 := hz.1.1
    have hy : 0 < z.2 := hz.2.1
    have hy1 : z.2 ≤ 1 := hz.2.2.le
    have he : Real.exp (-z.1*a) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.le) ha)
    have hle : w z ≤ a := by
      dsimp [w]
      exact (mul_le_of_le_one_right (by positivity) hy1).trans (mul_le_of_le_one_right ha he)
    have hge : 0 ≤ w z := by dsimp [w]; positivity
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_nonneg hge]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  apply h₁.congr
  filter_upwards [ae_restrict_mem (μ := plane) hset] with z hz
  have hx : 0 < z.1 := hz.1.1
  have hy : 0 < z.2 := hz.2.1
  dsimp [w, f, Wpair, W]
  field_simp

theorem strip_unit {b : ℝ} (hb : b ≤ 1/6) : strip b ⊆ unitBox := by
  rintro z ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
  exact ⟨⟨hx, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem window_unit {b : ℝ} (hb : b ≤ 1/6) : window b ⊆ unitBox := by
  rintro z ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩⟩
  exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩

theorem Wone_tail {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hb' : b ≤ 1/6)
    {c : ℝ → ℝ} (hc : IntegrableOn (fun x => c x / x) oneWindow)
    (hn : ∀ᵐ x ∂volume.restrict oneWindow, 0 ≤ c x) :
    (∫ x in Ioo b (2*b), Wone a c x) ≤
      a * Real.exp (-b*a) * (∫ x in oneWindow, c x / x) := by
  have hsub : Ioo b (2*b) ⊆ oneWindow := by
    intro x hx
    exact ⟨hb.trans hx.1, hx.2.trans_le (by linarith)⟩
  have hi := (Wone_integrable ha hc).mono_set hsub
  have hp : ∀ᵐ x ∂volume.restrict oneWindow, 0 ≤ c x / x := by
    filter_upwards [hn, ae_restrict_mem (μ := volume) (measurableSet_Ioo
      (a := (0:ℝ)) (b := 1))] with x hxx hx
    exact div_nonneg hxx hx.1.le
  have htail := (hc.mono_set hsub).integrable.const_mul (a * Real.exp (-b*a))
  calc
    _ ≤ ∫ x in Ioo b (2*b), a * Real.exp (-b*a) * (c x / x) := by
      apply integral_mono_ae hi.integrable htail
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hp,
        ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hxx hx
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hx.1.le) ha)
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ha) hxx
      dsimp [Wone, W]
      convert hh using 1
      ring
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hc hp hsub.eventuallySubset) (by positivity)

theorem Wone_strip_integrable {a b : ℝ} (ha : 0 ≤ a) (hb' : b ≤ 1/6)
    {c : ℝ → ℝ} (hc : IntegrableOn (fun x => c x / x) oneWindow) :
    IntegrableOn (fun z : ℝ × ℝ => Wone a c z.1) (strip b) plane := by
  have hi := (Wone_integrable ha hc).mono_set (show Ioo 0 (2*b) ⊆ oneWindow by
    intro x hx; exact ⟨hx.1, hx.2.trans_le (by linarith)⟩)
  rw [IntegrableOn, plane, strip, ← Measure.prod_restrict]
  exact hi.integrable.comp_fst _

theorem Wone_strip_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hb' : b ≤ 1/6)
    {c : ℝ → ℝ} (hc : IntegrableOn (fun x => c x / x) oneWindow)
    (hn : ∀ᵐ x ∂volume.restrict oneWindow, 0 ≤ c x) :
    (∫ z in strip b, Wone a c z.1 ∂plane) ≤ b * dMass a b c +
      b * (a * Real.exp (-b*a) * (∫ x in oneWindow, c x / x)) := by
  have hi := Wone_strip_integrable (b := b) ha hb' hc
  have h₁ : IntervalIntegrable (Wone a c) volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hb.le).mpr
    ((Wone_integrable ha hc).mono_set (by intro x hx; exact ⟨hx.1, hx.2.trans_le (by linarith)⟩))
  have h₂ : IntervalIntegrable (Wone a c) volume b (2*b) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : b ≤ 2*b)).mpr
    ((Wone_integrable ha hc).mono_set (by intro x hx; exact ⟨hb.trans hx.1, hx.2.trans_le (by linarith)⟩))
  have hsum := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  rw [intervalIntegral.integral_of_le hb.le,
    intervalIntegral.integral_of_le (by linarith : b ≤ 2*b),
    intervalIntegral.integral_of_le (by linarith : 0 ≤ 2*b),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hsum
  unfold strip plane
  rw [setIntegral_prod _ hi]
  simp only [setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le (by linarith : 1/2-b ≤ 1/2),
    sub_sub_cancel, integral_const_mul]
  rw [← hsum, mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Wone_tail ha hb hb' hc hn) hb.le)

#print axioms W_nonneg
#print axioms Wone_integrable
#print axioms Wpair_integrable
#print axioms strip_unit
#print axioms window_unit
#print axioms Wone_tail
#print axioms Wone_strip_integrable
#print axioms Wone_strip_bound
end GreavesQuadratic

