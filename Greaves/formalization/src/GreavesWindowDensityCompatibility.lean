import GreavesCommonReferenceProducts
import GreavesPrimeAtomWindow

/-! Restricting the reference, not the extracted packet measures,
recovers exactly the same RN densities in every overlap. -/

open Set Filter Real Finset MeasureTheory
open scoped Topology NNReal ENNReal BigOperators

namespace GreavesMertens

theorem rnDeriv_reference_window {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν] {W : Set X} (hW : MeasurableSet W) :
    μ.rnDeriv (ν.restrict W) =ᵐ[ν.restrict W] μ.rnDeriv ν := by
  have hac : ν.restrict W ≪ ν := Measure.restrict_le_self.absolutelyContinuous
  filter_upwards [Measure.rnDeriv_mul_rnDeriv' (μ:=μ) hac,
    hac (Measure.rnDeriv_restrict_self ν hW),
    ae_restrict_mem (μ:=ν) hW] with z hz h₁ hzW
  simpa only [Pi.mul_apply,h₁,Set.indicator_of_mem hzW,Pi.one_apply,mul_one] using hz

theorem rnDeriv_product_reference_window {J X : Type*} [Fintype J] [MeasurableSpace X]
    (μ : Measure (J → X)) [SigmaFinite μ] (ρ : Measure X) [SigmaFinite ρ] {W : Set X}
    (hW : MeasurableSet W) :
    μ.rnDeriv (Measure.pi (fun _ : J => ρ.restrict W)) =ᵐ[Measure.pi (fun _ : J => ρ.restrict W)]
      μ.rnDeriv (Measure.pi (fun _ : J => ρ)) := by
  rw [← Measure.restrict_pi_pi]
  exact rnDeriv_reference_window μ (Measure.pi (fun _ : J => ρ))
    (MeasurableSet.univ_pi (fun _ => hW))

#print axioms rnDeriv_reference_window
#print axioms rnDeriv_product_reference_window
end GreavesMertens
