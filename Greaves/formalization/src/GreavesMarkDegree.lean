import GreavesMarkLevel
import GreavesThirdSlice
import GreavesMarkedReal

open Filter MeasureTheory Set GreavesSecondOrder
open scoped Topology
noncomputable section
namespace GreavesQuadratic

theorem box_one_preserving (L : ℝ) :
    MeasurePreserving (fun x => (fun _ : Fin 1 => x)) (openWindowBase L) (packetBox L 1) :=
  (measurePreserving_funUnique (openWindowBase L) (Fin 1)).symm

theorem box_two_preserving (L : ℝ) :
    MeasurePreserving (fun z : ℝ × ℝ => (fun i : Fin 2 => if i=0 then z.1 else z.2))
      (plane.restrict (box L)) (packetBox L 2) := by
  rw [box,plane,← Measure.prod_restrict]
  convert (measurePreserving_finTwoArrow (openWindowBase L)).symm using 1
  funext z i
  fin_cases i <;> rfl
  rfl

theorem pair_box_integrable {F : Kernel} (hi : boxIntegrable F 2) :
    IntegrableOn (fun z => kernelPair F z.1 z.2) (box 2) plane :=
  (box_two_preserving 2).integrable_comp_of_integrable (hi 2)

theorem single_box_integrable {F : Kernel} (hi : boxIntegrable F 2) :
    IntegrableOn (kernelSingleton F) (Ioo 0 2) :=
  (box_one_preserving 2).integrable_comp_of_integrable (hi 1)

theorem packet_singleton {ι : Type*} [DecidableEq ι] (C : Finset ι → ℝ) (i : ι) :
    packetMobius C {i} = C {i} - C ∅ := by
  rw [show ({i}:Finset ι) = insert i ∅ by rfl,
    packetMobius_insert C (by simp : i ∉ (∅:Finset ι))]
  simp [packetMobius]

theorem packet_pair {ι : Type*} [DecidableEq ι] (C : Finset ι → ℝ) {i j : ι} (hij : i ≠ j) :
    packetMobius C {i,j} = C {i,j} - C {i} - C {j} + C ∅ := by
  rw [packetMobius_insert C (by simpa using hij : i ∉ ({j}:Finset ι)),
    packet_singleton,packet_singleton]
  rw [show insert i (∅ : Finset ι) = {i} by rfl]
  ring

theorem marked_degree_two {F : Kernel} (hl : boxLevel F 2) :
    ∀ᵐ z ∂plane.restrict (tri 2), 1 < z.1+z.2 →
      kernelPair F z.1 z.2 = kernelSingleton F z.1 + kernelSingleton F z.2 - F 0 Fin.elim0 := by
  have h := (box_two_preserving 2).quasiMeasurePreserving.ae (hl 2)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (tri_subset_box le_rfl) h] with z hz
  intro hs
  let ω := fun i : Fin 2 => if i=0 then z.1 else z.2
  have hω : 1 < ∑ i : Fin 2, ω i := by rw [Fin.sum_univ_two]; exact hs
  have he : packetMobius (kernelOnPacket F ω) Finset.univ = 0 := hz hω
  have hu : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
  rw [hu, packet_pair _ (by decide : (0:Fin 2) ≠ 1),
    kernelOnPacket_pair F ω (by decide : (0:Fin 2)<1),
    kernelOnPacket_singleton,kernelOnPacket_singleton,kernelOnPacket_empty] at he
  change kernelPair F z.1 z.2 - kernelSingleton F z.1 - kernelSingleton F z.2 +
    F 0 Fin.elim0 = 0 at he
  linarith

theorem kernel_degree_three {F : Kernel} {ω : Fin 3 → ℝ}
    (he : packetMobius (kernelOnPacket F ω) Finset.univ = 0) :
    F 3 ω = F 0 Fin.elim0 -
      (kernelSingleton F (ω 0) + kernelSingleton F (ω 1) + kernelSingleton F (ω 2)) +
      (kernelPair F (ω 0) (ω 1) + kernelPair F (ω 0) (ω 2) + kernelPair F (ω 1) (ω 2)) := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0,1,2} := by decide
  rw [hu, packetMobius_insert _ (by decide : (0:Fin 3) ∉ ({1,2}:Finset (Fin 3))),
    packet_pair _ (by decide : (1:Fin 3) ≠ 2),packet_pair _ (by decide : (1:Fin 3) ≠ 2)] at he
  rw [show insert (0:Fin 3) (∅ : Finset (Fin 3)) = {0} by rfl] at he
  rw [← hu,kernelOnPacket_univ,kernelOnPacket_empty,
    kernelOnPacket_pair F ω (by decide : (0:Fin 3)<1),
    kernelOnPacket_pair F ω (by decide : (0:Fin 3)<2),
    kernelOnPacket_pair F ω (by decide : (1:Fin 3)<2),
    kernelOnPacket_singleton,kernelOnPacket_singleton,kernelOnPacket_singleton] at he
  linarith

theorem marked_low_of_box {F : Kernel} (hi : boxIntegrable F 2) (hl : boxLevel F 2)
    (hh : ∀ᵐ y ∂openWindowBase 2, 1/2 < y → kernelSingleton F y = F 0 Fin.elim0) :
    MarkedLow (F 0 Fin.elim0) (kernelSingleton F) (kernelPair F) :=
  ⟨single_box_integrable hi, (pair_box_integrable hi).mono_set (tri_subset_box le_rfl),
    hh,marked_degree_two hl⟩

#print axioms box_one_preserving
#print axioms box_two_preserving
#print axioms pair_box_integrable
#print axioms single_box_integrable
#print axioms packet_singleton
#print axioms packet_pair
#print axioms marked_degree_two
#print axioms kernel_degree_three
#print axioms marked_low_of_box
end GreavesQuadratic
