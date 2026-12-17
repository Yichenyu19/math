import GreavesSlice

open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace GreavesQuadratic

def triLevelSquare (c : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (k : ℝ → ℝ → ℝ → ℝ) (b h : ℝ) :=
  ∀ᵐ z ∂plane.restrict (box b),
    k (z.1+z.2+h) (1/2-z.1) (1/2-z.2) =
      g (z.1+z.2+h) (1/2-z.1) + g (z.1+z.2+h) (1/2-z.2) +
        pairGap c g z - c (z.1+z.2+h)

theorem first_integrable {c : ℝ → ℝ} (hc : IntegrableOn (fun x => c x / x) oneWindow) :
    IntegrableOn c oneWindow := by
  have hb : ∀ᵐ x ∂volume.restrict oneWindow, ‖x‖ ≤ (1:ℝ) := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (show MeasurableSet oneWindow from measurableSet_Ioo)] with x hx
    rw [Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2.le
  have hi := hc.integrable.mul_bdd measurable_id.aestronglyMeasurable hb
  apply hi.congr
  filter_upwards [ae_restrict_mem (μ := volume)
    (show MeasurableSet oneWindow from measurableSet_Ioo)] with x hx
  exact div_mul_cancel₀ _ hx.1.ne'

theorem second_integrable {g : ℝ → ℝ → ℝ}
    (hg : IntegrableOn (fun z => g z.1 z.2/(z.1*z.2)) unitBox plane) :
    IntegrableOn (fun z => g z.1 z.2) unitBox plane := by
  have hmem := ae_restrict_mem (μ := plane)
    (show MeasurableSet unitBox from measurableSet_Ioo.prod measurableSet_Ioo)
  have hb : ∀ᵐ z ∂plane.restrict unitBox, ‖z.1*z.2‖ ≤ (1:ℝ) := by
    filter_upwards [hmem] with z hz
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hz.1.1 hz.2.1)]
    exact (mul_le_of_le_one_right hz.1.1.le hz.2.2.le).trans hz.1.2.le
  have hi := hg.integrable.mul_bdd (measurable_fst.mul measurable_snd).aestronglyMeasurable hb
  apply hi.congr
  filter_upwards [hmem] with z hz
  exact div_mul_cancel₀ _ (mul_pos hz.1.1 hz.2.1).ne'

theorem wall_of_odd_slices {c : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {k : ℝ → ℝ → ℝ → ℝ}
    {b : ℝ} (hb : b ≤ 1/6)
    (hc : IntegrableOn (fun x => c x / x) oneWindow)
    (hg : IntegrableOn (fun z => g z.1 z.2/(z.1*z.2)) unitBox plane)
    (hod : ∀ᵐ t ∂volume.restrict (Ioo (1:ℝ) 2), oddSlice k t)
    (hl : ∀ᵐ h ∂volume.restrict (Ioo (0:ℝ) (1/2)), triLevelSquare c g k b h) :
    wallIdentity c g b := by
  let F := unitBox.indicator (fun z : ℝ × ℝ => g z.1 z.2 - c z.1)
  let G := unitBox.indicator (fun z : ℝ × ℝ => g z.1 z.2)
  have hm : MeasurableSet unitBox := measurableSet_Ioo.prod measurableSet_Ioo
  have hC : IntegrableOn (fun z : ℝ × ℝ => c z.1) unitBox plane := by
    rw [IntegrableOn, plane, unitBox, ← Measure.prod_restrict]
    exact (first_integrable hc).integrable.comp_fst (volume.restrict (Ioo (0:ℝ) 1))
  have hF : Integrable F plane :=
    (integrable_indicator_iff hm).mpr ((second_integrable hg).sub hC)
  have hG : Integrable G plane := (integrable_indicator_iff hm).mpr (second_integrable hg)
  have hmemb := ae_restrict_mem (μ := plane) (show MeasurableSet (box b) from
    measurableSet_Ioo.prod measurableSet_Ioo)
  have he : ∀ h ∈ Ico (0:ℝ) (1/2), ∀ᵐ z ∂plane.restrict (box b),
      F (move h (shear z)) + G (move h (shear z.swap)) + pairGap c g z =
      g (z.1+z.2+h) (1/2-z.1) + g (z.1+z.2+h) (1/2-z.2) +
        pairGap c g z - c (z.1+z.2+h) := by
    intro h hh
    filter_upwards [hmemb] with z hz
    obtain ⟨⟨hu,hu'⟩,⟨hv,hv'⟩⟩ := hz
    have hx : z.1+z.2+h ∈ oneWindow := ⟨by linarith [hh.1], by linarith [hh.2]⟩
    have hy : 1/2-z.1 ∈ oneWindow := ⟨by linarith,by linarith⟩
    have hw : 1/2-z.2 ∈ oneWindow := ⟨by linarith,by linarith⟩
    change F (z.1+z.2+h,(1/2-z.1)+0) + G (z.2+z.1+h,(1/2-z.2)+0) + _ = _
    rw [add_comm z.2 z.1, add_zero, add_zero]
    unfold F G
    rw [indicator_of_mem (show (z.1+z.2+h,1/2-z.1) ∈ unitBox from ⟨hx,hy⟩),
      indicator_of_mem (show (z.1+z.2+h,1/2-z.2) ∈ unitBox from ⟨hx,hw⟩)]
    dsimp; ring
  have hodd : ∀ᵐ h ∂volume.restrict (Ioo (0:ℝ) (1/2)), oddSlice k (1+h) := by
    apply ((measurePreserving_add_left (volume : Measure ℝ) (1:ℝ)).quasiMeasurePreserving.restrict
      (t := Ioo (1:ℝ) 2) (s := Ioo (0:ℝ) (1/2)) ?_).ae hod
    intro h hh
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have ht : ∀ᵐ z ∂plane.restrict (box b), F (shear z) + G (shear z.swap) + pairGap c g z = 0 := by
    apply trace_via_slices hF hG (pairGap c g) b 6
    apply frequently_of_ae_pos (by norm_num : (0:ℝ) < 1/2)
    filter_upwards [hl,hodd,ae_restrict_mem (μ := volume) measurableSet_Ioo] with h hL hO hh
    have h₁ := he h ⟨hh.1.le,hh.2⟩
    obtain ⟨hi,hbnd⟩ := triple_square_bound hb hh hO
    have hEq : (fun z : ℝ × ℝ => k (z.1+z.2+h) (1/2-z.1) (1/2-z.2))
        =ᵐ[plane.restrict (box b)]
          (fun z => F (move h (shear z)) + G (move h (shear z.swap)) + pairGap c g z) := by
      filter_upwards [hL,h₁] with z hz hz'
      exact hz.trans hz'.symm
    refine ⟨hi.integrable.congr hEq, ?_⟩
    exact (integral_congr_ae (hEq.symm.fun_comp abs)).le.trans hbnd
  filter_upwards [ht,he 0 (by constructor <;> norm_num)] with z h₀ h₁
  change F (shear z + 0) + G (shear z.swap + 0) + _ = _ at h₁
  simp only [add_zero] at h₁
  exact sub_eq_zero.mp (h₁.symm.trans h₀)

#print axioms first_integrable
#print axioms second_integrable
#print axioms wall_of_odd_slices
end GreavesQuadratic
