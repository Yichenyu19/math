import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic

open MeasureTheory ENNReal Finset
open scoped BigOperators ENNReal

namespace GreavesSupport

/-- The total-size factor on an n+1-coordinate packet is n+1 copies of
a marked first coordinate. This is the exact Tonelli identity underlying
the Volterra total-size multiplier; no moment-finiteness is required for
the equality (which is an equality in ℝ≥0∞). -/
theorem lintegral_total_size_multiplier (ν : Measure ℝ≥0∞) [SigmaFinite ν]
    (n : ℕ) (G : ℝ≥0∞ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ z : Fin (n+1) → ℝ≥0∞, (∑ i, z i)*G (∑ i, z i)
      ∂Measure.pi (fun _ => ν)) =
        (n+1 : ℕ) * (∫⁻ z : Fin (n+1) → ℝ≥0∞,
          z 0*G (∑ i, z i) ∂Measure.pi (fun _ => ν)) := by
  have hperm (i : Fin (n+1)) :
      (∫⁻ z : Fin (n+1) → ℝ≥0∞, z i*G (∑ j, z j)
        ∂Measure.pi (fun _ => ν)) =
      ∫⁻ z : Fin (n+1) → ℝ≥0∞, z 0*G (∑ j, z j)
        ∂Measure.pi (fun _ => ν) := by
    let σ : Fin (n+1) ≃ Fin (n+1) := Equiv.swap i 0
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => ℝ≥0∞) σ
    have hm : MeasurePreserving e (Measure.pi (fun _ => ν)) (Measure.pi (fun _ => ν)) :=
      measurePreserving_piCongrLeft (fun _ => ν) σ
    calc
      _ = ∫⁻ z : Fin (n+1) → ℝ≥0∞, (e z) i*G (∑ j, (e z) j)
          ∂Measure.pi (fun _ => ν) :=
        hm.lintegral_map_equiv (fun z => z i*G (∑ j, z j)) e
      _ = _ := by
        apply lintegral_congr
        intro z
        have he : ∀ j, (e z) j = z (σ.symm j) := by
          intro j
          simpa only [e, Equiv.apply_symm_apply] using
            MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin (n+1) => ℝ≥0∞) σ z (σ.symm j)
        simp_rw [he, σ, Equiv.symm_swap, Equiv.swap_apply_left]
        rw [Equiv.sum_comp]
  calc
    _ = ∫⁻ z : Fin (n+1) → ℝ≥0∞, ∑ i, z i*G (∑ j, z j)
        ∂Measure.pi (fun _ => ν) := by simp only [Finset.sum_mul]
    _ = ∑ i : Fin (n+1), ∫⁻ z : Fin (n+1) → ℝ≥0∞, z i*G (∑ j,z j)
          ∂Measure.pi (fun _ => ν) := by
      apply lintegral_finsetSum
      intro i _
      fun_prop
    _ = _ := by
      simp_rw [hperm]
      simp [nsmul_eq_mul]

#print axioms lintegral_total_size_multiplier

end GreavesSupport
