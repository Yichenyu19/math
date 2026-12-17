import GreavesMicroWeight
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace GreavesQuadratic

def move (h : ℝ) : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun z => z + (h,0), by fun_prop⟩

theorem move_preserving (h : ℝ) : MeasurePreserving (move h) plane plane :=
  measurePreserving_add_right plane ((h,0) : ℝ × ℝ)

theorem translate_error_tendsto {f : ℝ × ℝ → ℝ} (hf : Integrable f plane) :
    Tendsto (fun h => ∫ z, |f (move h z) - f z| ∂plane) (𝓝 0) (𝓝 0) := by
  have hc : Continuous move := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ℝ × (ℝ × ℝ) => z.2 + (z.1, (0:ℝ)))
    fun_prop
  let g := hf.toL1 f
  let U := fun h => Lp.compMeasurePreserving (move h) (move_preserving h) g
  have hu : Continuous U :=
    (continuous_const (y := g)).compMeasurePreservingLp hc move_preserving (by simp)
  have h0 : U 0 = g := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving g (move_preserving 0)).trans ?_
    filter_upwards with z
    change g (z + 0) = g z
    rw [add_zero]
  have hdist := (hu.tendsto 0).dist (tendsto_const_nhds (x := g))
  rw [h0,dist_self] at hdist
  apply hdist.congr'
  filter_upwards with h
  change dist (U h) g = _
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  have hag : g =ᵐ[plane] f := hf.coeFn_toL1
  filter_upwards [Lp.coeFn_compMeasurePreserving g (move_preserving h),
    (move_preserving h).quasiMeasurePreserving.ae hag, hag] with z hz hz' hfz
  change U h z = g (move h z) at hz
  change g (move h z) = f (move h z) at hz'
  rw [hz, hz', hfz, Real.dist_eq]

theorem box_translate_integrable {f : ℝ × ℝ → ℝ} (hf : Integrable f plane) (b h : ℝ) :
    IntegrableOn (fun z => f (move h (shear z))) (box b) plane := by
  exact (((move_preserving h).comp shear_preserving).integrable_comp hf.aestronglyMeasurable
    |>.mpr hf).integrableOn

theorem box_translate_error {f : ℝ × ℝ → ℝ} (hf : Integrable f plane) (b h : ℝ) :
    (∫ z in box b, |f (move h (shear z)) - f (shear z)| ∂plane) ≤
      ∫ z, |f (move h z) - f z| ∂plane := by
  let q := fun z => |f (move h z) - f z|
  have hq : Integrable q plane := (((move_preserving h).integrable_comp
    hf.aestronglyMeasurable |>.mpr hf).sub hf).abs
  rw [boxIntegral_eq q b]
  exact setIntegral_le_integral hq (Eventually.of_forall (fun z => abs_nonneg _))

#print axioms move_preserving
#print axioms translate_error_tendsto
#print axioms box_translate_integrable
#print axioms box_translate_error
end GreavesQuadratic
