import GreavesKernelWindow

/-!
Everything needed from the cardinality-indexed kernel can be stated on
the positive unit box. No extension to negative coordinates is required.
-/
namespace GreavesSecondOrder
open Finset MeasureTheory Set
open scoped BigOperators ENNReal

theorem sortedPacket_quasiMeasurePreserving_measure {ι : Type*} [Fintype ι] [LinearOrder ι]
    (μ : Measure ℝ) [SigmaFinite μ] (S : Finset ι) :
    Measure.QuasiMeasurePreserving (sortedPacket S)
      (Measure.pi (fun _ : ι => μ)) (Measure.pi (fun _ : Fin S.card => μ)) := by
  classical
  have hSplit := measurePreserving_piEquivPiSubtypeProd
    (α := fun _ : ι => ℝ) (fun _ => μ) (fun i => i ∈ S)
  have hft : Subtype.fintype (fun i : ι => i ∈ S) = Finset.Subtype.fintype S :=
    Subsingleton.elim _ _
  rw [hft] at hSplit
  have hProj := Measure.quasiMeasurePreserving_fst
    (μ := Measure.pi (fun _ : S => μ)) (ν := Measure.pi (fun _ : {i // i ∉ S} => μ))
  have hReindex := measurePreserving_piCongrLeft
    (α := fun _ : Fin S.card => ℝ) (fun _ => μ) (S.orderIsoOfFin rfl).symm.toEquiv
  convert (hReindex.quasiMeasurePreserving.comp (hProj.comp hSplit.quasiMeasurePreserving)) using 1
  funext ω j
  simp [sortedPacket, packetOrderEmb, Function.comp_def, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]

theorem cardinal_kernel_ae_packets_measure (μ : Measure ℝ) [SigmaFinite μ]
    (K : (n : Nat) → (Fin n → ℝ) → ℝ) (hEmpty : K 0 Fin.elim0 = 1)
    (hNonnegative : ∀ n, ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => μ), 0 ≤ K n ω)
    (hLevel : ∀ n, ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => μ),
      1 < ∑ i, ω i → packetMobius (kernelOnPacket K ω) univ = 0)
    (n : Nat) :
    ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => μ),
      kernelOnPacket K ω ∅ = 1 ∧ 0 ≤ kernelOnPacket K ω univ ∧
      (∀ S : Finset (Fin n), 1 < ∑ i ∈ S, ω i → packetMobius (kernelOnPacket K ω) S = 0) ∧
      (∀ i, kernelOnPacket K ω {i} = kernelSingleton K (ω i)) ∧
      (∀ i j, i < j → kernelOnPacket K ω {i,j} = kernelPair K (ω i) (ω j)) := by
  have hAll : ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => μ),
      ∀ S : Finset (Fin n), 1 < ∑ i ∈ S, ω i → packetMobius (kernelOnPacket K ω) S = 0 := by
    rw [ae_all_iff]
    intro S
    have h := (sortedPacket_quasiMeasurePreserving_measure μ S).tendsto_ae.eventually (hLevel S.card)
    filter_upwards [h] with ω hω
    intro hSize
    rw [kernelMobius_sortedPacket]
    exact hω (by rwa [sortedPacket_sum])
  filter_upwards [hAll,hNonnegative n] with ω hw hp
  exact ⟨(kernelOnPacket_empty K ω).trans hEmpty,by rwa [kernelOnPacket_univ],hw,
    fun i => kernelOnPacket_singleton K ω i, fun _ _ hij => kernelOnPacket_pair K ω hij⟩

theorem exponential_square_test_from_positive_cardinal_kernel {s b : ℝ}
    (hs : 0 < s) (hb : 0 < b) (hb₆ : b ≤ 1/6)
    (K : (n : Nat) → (Fin n → ℝ) → ℝ) (hEmpty : K 0 Fin.elim0 = 1)
    (hNonnegative : ∀ n, ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => openWindowBase 1), 0 ≤ K n ω)
    (hLevel : ∀ n, ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => openWindowBase 1),
      1 < ∑ i, ω i → packetMobius (kernelOnPacket K ω) univ = 0)
    (hc : Integrable (fun x => kernelSingleton K x / x) (openWindowBase 1))
    (hg : Integrable (fun z => kernelPair K z.1 z.2 / (z.1*z.2))
      ((openWindowBase 1).prod (openWindowBase 1))) :
    0 ≤ ∫ z, Real.exp (-(z.1+z.2)*s) *
      (kernelPair K (1/2-z.1) (1/2-z.2) -
       kernelSingleton K (1/2-z.1) - kernelSingleton K (1/2-z.2)+1)
       ∂((openWindowBase b).prod (openWindowBase b)) := by
  let τ : Measure ℝ := volume.restrict (Ioo (1/2-b) (1/2))
  have hFin : IsFiniteMeasure τ := by
    refine ⟨?_⟩
    change ((volume : Measure ℝ).restrict (Ioo (1/2-b) (1/2))) Set.univ < ∞
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top
  have hI : Ioo ((1:ℝ)/2-b) (1/2) ⊆ Ioo 0 1 := by
    intro x hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hPi (n : Nat) : Measure.pi (fun _ : Fin n => τ) ≤
      Measure.pi (fun _ : Fin n => openWindowBase 1) := by
    have hh := Measure.restrict_mono
      (μ := Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
      (ν := Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
      (show Set.univ.pi (fun _ : Fin n => Ioo ((1:ℝ)/2-b) (1/2)) ⊆
          Set.univ.pi (fun _ : Fin n => Ioo (0:ℝ) 1)
        from Set.pi_mono (fun _ _ => hI)) le_rfl
    rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi] at hh
    exact hh
  have hShift : MeasurePreserving halfReflect (openWindowBase b) τ :=
    ⟨halfShift_volume_preserving.measurable,map_halfReflect_openWindow b⟩
  have hMP (n : Nat) := measurePreserving_pi
    (fun _ : Fin n => openWindowBase b) (fun _ : Fin n => τ) (fun _ : Fin n => hShift)
  obtain ⟨hC,hG⟩ := half_window_integrability_from_division hb₆ (kernelSingleton K) (kernelPair K) hc hg
  refine exponential_square_test_nonnegative_on_box hs hb hb₆ (kernelSingleton K) (kernelPair K)
    (fun _ ω => kernelOnPacket K (fun i => 1/2-ω i)) hC hG ?_
  intro n
  have hh := cardinal_kernel_ae_packets_measure τ K hEmpty
    (fun k => (hNonnegative k).filter_mono (ae_mono (hPi k)))
    (fun k => (hLevel k).filter_mono (ae_mono (hPi k))) n
  exact (hMP n).quasiMeasurePreserving.tendsto_ae.eventually hh

#print axioms sortedPacket_quasiMeasurePreserving_measure
#print axioms cardinal_kernel_ae_packets_measure
#print axioms exponential_square_test_from_positive_cardinal_kernel
end GreavesSecondOrder
