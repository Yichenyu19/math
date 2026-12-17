import GreavesSingleScaleExclusion

open Filter MeasureTheory GreavesSecondOrder GreavesMarkedBudget Finset
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

def markedSum {ι : Type*} [DecidableEq ι] (C : Finset ι → ℝ) (w : ι → ℝ) (S : Finset ι) :=
  ∑ i ∈ S, w i * C (S.erase i)

theorem single_marker_mobius {ι : Type*} [DecidableEq ι] (C : Finset ι → ℝ)
    (i : ι) (w : ℝ) {T : Finset ι} (hi : i ∈ T) :
    packetMobius (fun S => if i ∈ S then w * C (S.erase i) else 0) T =
      w * packetMobius C (T.erase i) := by
  let f := fun S : Finset ι => if i ∈ S then w * C (S.erase i) else 0
  have he := packetMobius_insert f (notMem_erase i T)
  rw [insert_erase hi] at he
  have hz : packetMobius f (T.erase i) = 0 := by
    apply Finset.sum_eq_zero
    intro S hS
    have hi' := notMem_mono (mem_powerset.mp hS) (notMem_erase i T)
    simp [f,hi']
  rw [hz,sub_zero] at he
  refine he.trans ?_
  unfold packetMobius
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have hi' := notMem_mono (mem_powerset.mp hS) (notMem_erase i T)
  simp only [f,mem_insert_self,ite_true,erase_insert hi']
  ring

theorem marker_mobius {ι : Type*} [DecidableEq ι] (C : Finset ι → ℝ) (w : ι → ℝ)
    (T : Finset ι) :
    packetMobius (markedSum C w) T = markedSum (packetMobius C) w T := by
  let f := fun i (S : Finset ι) => if i ∈ S then w i * C (S.erase i) else 0
  have hsub (S : Finset ι) (hS : S ∈ T.powerset) : markedSum C w S = ∑ i ∈ T, f i S := by
    unfold f
    rw [← Finset.sum_filter]
    have he : T.filter (fun i => i ∈ S) = S := by
      ext i
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hi => mem_powerset.mp hS hi)
    rw [he]
    rfl
  calc
    _ = ∑ S ∈ T.powerset, (-1:ℝ)^(T.card-S.card) * ∑ i ∈ T, f i S :=
      Finset.sum_congr rfl (fun S hS => by rw [hsub S hS])
    _ = ∑ i ∈ T, packetMobius (f i) T := by
      simp only [Finset.mul_sum,packetMobius]
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl (fun i hi => single_marker_mobius C i (w i) hi)

def marker (F : Kernel) (d : ℝ → ℝ) : Kernel :=
  fun _ z => markedSum (kernelOnPacket F z) (d ∘ z) univ

theorem marker_packet {n : ℕ} (F : Kernel) (d : ℝ → ℝ) (z : Fin n → ℝ) (S : Finset (Fin n)) :
    kernelOnPacket (marker F d) z S = markedSum (kernelOnPacket F z) (d ∘ z) S := by
  let e := packetOrderEmb S
  have he : univ.image e = S := Finset.image_orderEmbOfFin_univ S rfl
  unfold kernelOnPacket marker markedSum
  conv_rhs =>
    enter [1]
    rw [← he]
  rw [sum_image e.injective.injOn]
  apply Finset.sum_congr rfl
  intro i _
  have hu : (univ.erase i).image e = S.erase (e i) := by
    rw [image_erase e.injective,he]
  rw [← hu]
  exact congrArg (fun a => d (z (e i)) * a)
    (sortedPacket_ordered_image S (univ.erase i) z F).symm

theorem marker_level {F : Kernel} {d : ℝ → ℝ} (hF : positiveLevel F (1/2))
    (hd : ∀ x, 1/2 < x → d x = 0) : positiveLevel (marker F d) 1 := by
  intro n
  have hsub : ∀ᵐ z ∂positiveBox n, ∀ S : Finset (Fin n), 1/2 < ∑ i ∈ S, z i →
      packetMobius (kernelOnPacket F z) S = 0 := by
    rw [ae_all_iff]
    intro S
    filter_upwards [(sortedPacket_quasiMeasurePreserving_measure positiveAxis S).ae
      (hF S.card)] with z hz
    intro h
    rw [kernelMobius_sortedPacket]
    exact hz (by unfold total; rwa [sortedPacket_sum])
  filter_upwards [hsub] with z hz
  intro ht
  have he : kernelOnPacket (marker F d) z = markedSum (kernelOnPacket F z) (d ∘ z) :=
    funext (marker_packet _ _ _)
  rw [he,marker_mobius]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : 1/2 < z i
  · simp [hd _ h]
  · have hs := sum_erase_add _ z hi
    have hs' : 1/2 < ∑ j ∈ univ.erase i, z j := by unfold total at ht; linarith
    rw [hz _ hs',mul_zero]

theorem marker_measurable {F : Kernel} {d : ℝ → ℝ} (hm : ∀ n, Measurable (F n))
    (hd : Measurable d) (n : ℕ) : Measurable (marker F d n) := by
  unfold marker markedSum
  apply Finset.measurable_fun_sum
  intro i _
  exact (hd.comp (measurable_pi_apply i)).mul ((hm _).comp
    (sortedPacket_quasiMeasurePreserving_measure positiveAxis (univ.erase i)).measurable)

theorem marker_nonnegative {F : Kernel} {d : ℝ → ℝ} (hn : positiveNonneg F)
    (hd : ∀ x, 0 ≤ d x) : positiveNonneg (marker F d) := by
  intro n
  have hm : ∀ᵐ z ∂positiveBox n, ∀ S : Finset (Fin n), 0 ≤ kernelOnPacket F z S :=
    ae_all_iff.mpr (fun S => (sortedPacket_quasiMeasurePreserving_measure positiveAxis S).ae
      (hn S.card))
  filter_upwards [hm] with z hz
  unfold marker markedSum
  apply Finset.sum_nonneg
  exact fun i _ => mul_nonneg (hd (z i)) (hz (univ.erase i))

#print axioms single_marker_mobius
#print axioms marker_mobius
#print axioms marker_packet
#print axioms marker_level
#print axioms marker_measurable
#print axioms marker_nonnegative
end GreavesQuadratic
