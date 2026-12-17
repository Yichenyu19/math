import GreavesTranslate
import GreavesMicroMean

open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace GreavesQuadratic

/-- The value with h=0 is not postulated: it follows from a sequence
of valid three-body slices off the limiting plane. -/
theorem trace_via_slices {f g : ℝ × ℝ → ℝ} (hf : Integrable f plane)
    (hg : Integrable g plane) (L : ℝ × ℝ → ℝ) (b K : ℝ)
    (hs : ∃ᶠ h in 𝓝[>] (0 : ℝ),
      let P := fun z => f (move h (shear z)) + g (move h (shear z.swap)) + L z
      IntegrableOn P (box b) plane ∧ (∫ z in box b, |P z| ∂plane) ≤ K*h) :
    ∀ᵐ z ∂plane.restrict (box b), f (shear z) + g (shear z.swap) + L z = 0 := by
  let μ := plane.restrict (box b)
  let P := fun h z => f (move h (shear z)) + g (move h (shear z.swap)) + L z
  let Q := fun z => f (shear z) + g (shear z.swap) + L z
  let E := fun (u : ℝ × ℝ → ℝ) h z => u (move h (shear z)) - u (shear z)
  let T := fun (u : ℝ × ℝ → ℝ) h => ∫ z, |u (move h z) - u z| ∂plane
  have hei : ∀ {u}, Integrable u plane → ∀ h, IntegrableOn (E u h) (box b) plane := by
    intro u hu h
    have h0 : IntegrableOn (fun z => u (shear z)) (box b) plane :=
      boxIntegrable_of_strip hu.integrableOn
    exact (box_translate_integrable hu b h).integrable.sub h0.integrable
  have hdei : ∀ h, Integrable (fun z => E g h z.swap) μ :=
    fun h => IntegrableOn.swap (hei hg h)
  have idQ : ∀ h z, Q z = P h z - E f h z - E g h z.swap := by
    intro h z; dsimp [P,Q,E]; ring
  have hi : Integrable Q μ := by
    obtain ⟨h, hh⟩ := hs.exists
    have hp : Integrable (P h) μ := hh.1
    exact ((hp.sub (hei hf h).integrable).sub (hdei h)).congr
      (Eventually.of_forall (fun z => (idQ h z).symm))
  have ht : Tendsto (fun h => K*h + T f h + T g h) (𝓝[>] 0) (𝓝 0) := by
    have ht' := (((show Tendsto (fun h : ℝ => h) (𝓝 0) (𝓝 0) from tendsto_id).const_mul K).add
      (translate_error_tendsto hf)).add (translate_error_tendsto hg)
    rw [mul_zero, zero_add, zero_add] at ht'
    exact ht'.mono_left nhdsWithin_le_nhds
  have hle : (∫ z, |Q z| ∂μ) ≤ 0 := by
    apply le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds ht
    apply hs.mono
    intro h hh
    have hp : Integrable (P h) μ := hh.1
    have he : Integrable (fun z => |E f h z|) μ := (hei hf h).integrable.abs
    have hd : Integrable (fun z => |E g h z.swap|) μ := (hdei h).abs
    have hef : (∫ z, |E f h z| ∂μ) ≤ T f h := box_translate_error hf b h
    have heg : (∫ z, |E g h z.swap| ∂μ) ≤ T g h :=
      (boxIntegral_swap (fun z => |E g h z|) b).le.trans (box_translate_error hg b h)
    have heP : Integrable (fun z => |P h z| + |E f h z|) μ := hp.abs.add he
    calc
      _ ≤ ∫ z, |P h z| + |E f h z| + |E g h z.swap| ∂μ := by
        apply integral_mono_ae hi.abs (heP.add hd)
        filter_upwards with z
        change |Q z| ≤ _
        rw [idQ h z]
        exact (abs_sub _ _).trans (add_le_add_left (abs_sub _ _) _)
      _ = _ := by
        rw [integral_add heP hd, integral_add hp.abs he]
      _ ≤ K*h + T f h + T g h := add_le_add (add_le_add hh.2 hef) heg
  have heq := (integral_eq_zero_iff_of_nonneg (f := fun z => |Q z|)
    (fun z => abs_nonneg _) hi.abs).mp (le_antisymm hle (integral_nonneg (fun z => abs_nonneg _)))
  filter_upwards [heq] with z hz
  exact abs_eq_zero.mp hz

#print axioms trace_via_slices
end GreavesQuadratic
