import GreavesSortedPackets
import GreavesExponentialTest

namespace GreavesSecondOrder
open Finset MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable def halfReflect (u : ℝ) : ℝ := 1/2-u

theorem map_halfReflect_openWindow (b : ℝ) :
    Measure.map halfReflect (openWindowBase b) =
      (volume : Measure ℝ).restrict (Ioo (1/2-b) (1/2)) := by
  have hmp : MeasurePreserving halfReflect (volume : Measure ℝ) volume :=
    halfShift_volume_preserving
  have hpre : halfReflect ⁻¹' Ioo (1/2-b) (1/2) = Ioo 0 b := by
    ext u
    change (1/2-b < 1/2-u ∧ 1/2-u < 1/2) ↔ (0 < u ∧ u < b)
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [openWindowBase, ← hpre, ← Measure.restrict_map hmp.measurable measurableSet_Ioo, hmp.map_eq]

/-- From the manuscript's one- and two-body dx/x integrability to the
unweighted window assumptions used in the exponential test. -/
theorem half_window_integrability_from_division {b : ℝ} (hb : b ≤ 1/6)
    (c : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (hc : Integrable (fun x => c x / x) (openWindowBase 1))
    (hg : Integrable (fun z => g z.1 z.2 / (z.1*z.2))
      ((openWindowBase 1).prod (openWindowBase 1))) :
    Integrable (fun u => c (1/2-u)) (openWindowBase b) ∧
      Integrable (fun z => g (1/2-z.1) (1/2-z.2))
        ((openWindowBase b).prod (openWindowBase b)) := by
  let ν := openWindowBase 1
  let τ := (volume : Measure ℝ).restrict (Ioo (1/2-b) (1/2))
  have hMem : ∀ᵐ x ∂ν, x ∈ Ioo (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hC01 : Integrable c ν := by
    have hmul := hc.mul_bdd (measurable_id.aestronglyMeasurable :
      AEStronglyMeasurable (fun x : ℝ => x) ν)
      (c := 1) (by
        filter_upwards [hMem] with x hx
        change ‖x‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_pos hx.1]
        exact hx.2.le)
    apply hmul.congr
    filter_upwards [hMem] with x hx
    exact div_mul_cancel₀ _ hx.1.ne'
  have hFst : ∀ᵐ z ∂ν.prod ν, z.1 ∈ Ioo (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := ν)).tendsto_ae.eventually hMem
  have hSnd : ∀ᵐ z ∂ν.prod ν, z.2 ∈ Ioo (0:ℝ) 1 :=
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν)).tendsto_ae.eventually hMem
  have hG01 : Integrable (fun z : ℝ × ℝ => g z.1 z.2) (ν.prod ν) := by
    have hmul := hg.mul_bdd (measurable_fst.mul measurable_snd).aestronglyMeasurable
      (c := 1) (by
        filter_upwards [hFst,hSnd] with z h₁ h₂
        change ‖z.1*z.2‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos h₁.1 h₂.1)]
        exact (mul_le_mul_of_nonneg_right h₁.2.le h₂.1.le).trans (by simpa using h₂.2.le))
    apply hmul.congr
    filter_upwards [hFst,hSnd] with z h₁ h₂
    exact div_mul_cancel₀ _ (mul_pos h₁.1 h₂.1).ne'
  have hsub : Ioo ((1:ℝ)/2-b) (1/2) ⊆ Ioo 0 1 := by
    intro u hu
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hle : τ ≤ ν := Measure.restrict_mono hsub le_rfl
  have hmap : Measure.map halfReflect (openWindowBase b) = τ := map_halfReflect_openWindow b
  have hhalf : Measurable halfReflect := by unfold halfReflect; fun_prop
  have hcMap : Integrable c (Measure.map halfReflect (openWindowBase b)) := by
    rw [hmap]
    exact hC01.mono_measure hle
  have hgMap : Integrable (fun z : ℝ × ℝ => g z.1 z.2)
      (Measure.map (Prod.map halfReflect halfReflect) ((openWindowBase b).prod (openWindowBase b))) := by
    rw [← Measure.map_prod_map _ _ hhalf hhalf,hmap]
    exact hG01.mono_measure (Measure.prod_mono hle hle)
  exact ⟨(integrable_map_measure hcMap.aestronglyMeasurable hhalf.aemeasurable).mp hcMap,
    (integrable_map_measure hgMap.aestronglyMeasurable
      (hhalf.prodMap hhalf).aemeasurable).mp hgMap⟩

/-- Direct test from the manuscript's cardinality-indexed kernel and
the unmodified Lebesgue-a.e. Möbius-level hypothesis. -/
theorem exponential_square_test_from_cardinal_kernel {s b : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hb₆ : b ≤ 1/6)
    (K : (n : Nat) → (Fin n → ℝ) → ℝ) (hEmpty : K 0 Fin.elim0 = 1)
    (hNonnegative : ∀ n, ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)), 0 ≤ K n ω)
    (hLevel : ∀ n, ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)),
      1 < ∑ i, ω i → packetMobius (kernelOnPacket K ω) univ = 0)
    (hc : Integrable (fun x => kernelSingleton K x / x) (openWindowBase 1))
    (hg : Integrable (fun z => kernelPair K z.1 z.2 / (z.1*z.2))
      ((openWindowBase 1).prod (openWindowBase 1))) :
    0 ≤ ∫ z, Real.exp (-(z.1+z.2)*s) *
      (kernelPair K (1/2-z.1) (1/2-z.2) -
       kernelSingleton K (1/2-z.1) - kernelSingleton K (1/2-z.2)+1)
       ∂((openWindowBase b).prod (openWindowBase b)) := by
  obtain ⟨hC,hG⟩ := half_window_integrability_from_division hb₆ (kernelSingleton K) (kernelPair K) hc hg
  exact exponential_square_test_nonnegative hs hb hb₆ (kernelSingleton K) (kernelPair K)
    (fun n ω => kernelOnPacket K (fun i : Fin n => 1/2-ω i))
    hC hG (cardinal_kernel_ae_half_shift K hEmpty hNonnegative hLevel)

#print axioms map_halfReflect_openWindow
#print axioms half_window_integrability_from_division
#print axioms exponential_square_test_from_cardinal_kernel
end GreavesSecondOrder
