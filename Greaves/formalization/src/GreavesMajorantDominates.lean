import GreavesMajorantIgnore
import GreavesSignedComparison

open Filter MeasureTheory GreavesSecondOrder GreavesMarkedBudget Finset
open scoped ENNReal
noncomputable section
namespace GreavesQuadratic

def smallMultiNonpositive (D : Kernel) :=
  ∀ n, ∀ᵐ z ∂positiveBox n, 2 ≤ (smallLabels (1/2) z).card → D n z ≤ 0

theorem majorant_packet {n : ℕ} (D F : Kernel) (r : ℝ) (z : Fin n → ℝ) (S : Finset (Fin n)) :
    kernelOnPacket (majorant D F r) z S =
      (max (D 0 Fin.elim0) 0 / r) * kernelOnPacket F z S +
        markedSum (kernelOnPacket F z) (positiveHead D r ∘ z) S := by
  rw [← marker_packet]
  rfl

theorem majorant_dominates {D F : Kernel} {r : ℝ} (hr : 0 < r)
    (he : F 0 Fin.elim0 = r) (hn : positiveNonneg F) (hl : positiveLevel F (1/2))
    (hi : ignoresLargeAE D (1/2)) (hd : smallMultiNonpositive D) :
    positiveNonneg (subtractKernel (majorant D F r) D) := by
  intro n
  have hsub : ∀ᵐ z ∂positiveBox n, ∀ S : Finset (Fin n), 0 ≤ kernelOnPacket F z S :=
    ae_all_iff.mpr (fun S => (sortedPacket_quasiMeasurePreserving_measure positiveAxis S).ae
      (hn S.card))
  filter_upwards [hi n,hd n,majorant_ignores D r hl n,majorant_nonneg D hr hn n,hsub]
    with z hi' hd' hu hv hp
  apply sub_nonneg.mpr
  by_cases hm : 2 ≤ (smallLabels (1/2) z).card
  · exact (hd' hm).trans hv
  rw [hi',hu,majorant_packet]
  by_cases h : (smallLabels (1/2) z).card = 0
  · rw [card_eq_zero.mp h,kernelOnPacket_empty,kernelOnPacket_empty,he,div_mul_cancel₀ _ hr.ne']
    simp only [markedSum,sum_empty,add_zero]
    exact le_max_left _ _
  have h1 : (smallLabels (1/2) z).card = 1 := by omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h1
  have hh : z i ≤ 1/2 := by
    have hi' : i ∈ smallLabels (1/2) z := by rw [hi]; exact mem_singleton_self i
    exact (mem_filter.mp hi').2
  rw [hi]
  apply le_add_of_nonneg_of_le (mul_nonneg (div_nonneg (le_max_right _ _) hr.le) (hp _))
  rw [kernelOnPacket_singleton,markedSum,sum_singleton,erase_singleton,
    kernelOnPacket_empty,he,Function.comp_apply]
  have hw : positiveHead D r (z i) = max (kernelSingleton D (z i)) 0 / r :=
    ite_eq_left hh
  rw [hw,div_mul_cancel₀ _ hr.ne']
  exact le_max_left _ _

theorem subtract_level {H D : Kernel} {b : ℝ} (hH : positiveLevel H b)
    (hD : positiveLevel D b) : positiveLevel (subtractKernel H D) b := by
  have he : subtractKernel H D = linearKernel D H (-1) := by
    funext n z
    unfold subtractKernel linearKernel
    ring
  rw [he]
  exact linearKernel_level hD hH _

theorem subtract_ignores {H D : Kernel} {b : ℝ} (hH : ignoresLargeAE H b)
    (hD : ignoresLargeAE D b) : ignoresLargeAE (subtractKernel H D) b := by
  intro n
  filter_upwards [hH n,hD n] with z hz hd
  unfold subtractKernel
  rw [hz,hd]
  rfl

#print axioms majorant_packet
#print axioms majorant_dominates
#print axioms subtract_level
#print axioms subtract_ignores
end GreavesQuadratic
