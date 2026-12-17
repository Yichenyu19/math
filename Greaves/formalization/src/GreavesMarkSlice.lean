import GreavesMarkDegree

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped Topology
noncomputable section
namespace GreavesQuadratic

theorem slice_level_of_box {F : Kernel} (hl : boxLevel F 2) (hn : boxNonneg F 2) :
    ∀ᵐ t ∂volume.restrict (Ioo (1:ℝ) 2),
      sliceLevel (F 0 Fin.elim0) (kernelSingleton F) (kernelPair F) (kernelTriple F) t ∧
      0 ≤ rawRealSlice (F 3) t := by
  let V := Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))
  have hRestr : V.restrict cube = packetBox 2 3 :=
    Measure.restrict_pi_pi (fun _ : Fin 3 => (volume : Measure ℝ)) (fun _ => Ioo 0 2)
  have hgood : ∀ᵐ ω ∂V, ω ∈ cube →
      0 ≤ F 3 ω ∧ (1 < ∑ i, ω i → packetMobius (kernelOnPacket F ω) Finset.univ = 0) := by
    apply (ae_restrict_iff' (show MeasurableSet cube from .univ_pi (fun _ => measurableSet_Ioo))).mp
    rw [hRestr]
    exact (hn 3).and (hl 3)
  have hmp := coords_volume_preserving.comp pullback_volume_preserving
  have hae := Measure.ae_ae_of_ae_prod (hmp.quasiMeasurePreserving.ae hgood)
  filter_upwards [ae_restrict_of_ae hae,ae_restrict_mem (μ := volume)
    (measurableSet_Ioo (a := (1:ℝ)) (b := 2))] with t ht ht'
  have hall : ∀ᵐ z ∂GreavesQuadratic.plane.restrict (tri t),
      0 ≤ F 3 (sliceInput z t) ∧ packetMobius (kernelOnPacket F (sliceInput z t)) Finset.univ = 0 := by
    filter_upwards [ae_restrict_of_ae ht,
      ae_restrict_mem (μ := GreavesQuadratic.plane) (tri_measurable t)] with z hz hz'
    obtain ⟨hx,hy,hs⟩ := hz'
    have hmem : sliceInput z t ∈ cube := by
      rw [cube,Set.mem_univ_pi]
      intro i
      fin_cases i
      · change z.1 ∈ Ioo 0 2
        exact ⟨hx,by linarith [ht'.2]⟩
      · change z.2 ∈ Ioo 0 2
        exact ⟨hy,by linarith [ht'.2]⟩
      · change t-z.1-z.2 ∈ Ioo 0 2
        exact ⟨by linarith,by linarith [ht'.2]⟩
    have hsum : 1 < ∑ i, sliceInput z t i := by
      rw [Fin.sum_univ_three]
      change 1 < z.1 + z.2 + (t-z.1-z.2)
      linarith [ht'.1]
    exact ⟨(hz hmem).1,(hz hmem).2 hsum⟩
  constructor
  · filter_upwards [hall] with z hz
    exact kernel_degree_three hz.2
  · exact integral_nonneg_of_ae (hall.mono (fun _ hz => hz.1))

theorem slice_band_cost {F : Kernel} (hl : boxLevel F 2) (hn : boxNonneg F 2)
    (hi : boxIntegrable F 2)
    (hh : ∀ᵐ y ∂openWindowBase 2, 1/2 < y → kernelSingleton F y = F 0 Fin.elim0)
    {b ε : ℝ} (hb : 0 ≤ b) (hε : 0 ≤ ε) (hε' : ε ≤ 1/2)
    (hd : 0 ≤ F 0 Fin.elim0) (he : edgeIncome (kernelSingleton F) ≤ F 0 Fin.elim0*b) :
    F 0 Fin.elim0 * ε * ((1/2-ε)^2/2 - 3*b/2) ≤
      ∫ t in Ioo (1:ℝ) (1+ε), rawRealSlice (F 3) t := by
  have h := marked_low_of_box hi hl hh
  have hs := slice_level_of_box hl hn
  have heq : rawRealSlice (F 3) =ᵐ[volume.restrict (Ioo (1:ℝ) 2)]
      J (F 0 Fin.elim0) (kernelSingleton F) (kernelPair F) := by
    filter_upwards [hs,ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht ht'
    exact sliceJ_eq_J h ht'.2.le ht.1
  have hnn : ∀ᵐ t ∂volume.restrict (Ioo (1:ℝ) 2),
      0 ≤ J (F 0 Fin.elim0) (kernelSingleton F) (kernelPair F) t := by
    filter_upwards [heq,hs] with t ht ht'
    exact ht'.2.trans_eq ht
  have hsub : Ioo (1:ℝ) (1+ε) ⊆ Ioo 1 2 := Ioo_subset_Ioo_right (by linarith)
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub heq)]
  exact J_band_lower h hd hb he hnn hε hε'

#print axioms slice_level_of_box
#print axioms slice_band_cost
end GreavesQuadratic
