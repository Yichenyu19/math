import GreavesPalmShrink

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

theorem order_two_le_even (K : Kernel) (I : Set ℝ) :
    bandOrder I 2 (ennKernel K 2) (undampedWeight 2) ≤
      evenBandMass I (ennKernel K) undampedWeight := by
  unfold evenBandMass
  exact (ENNReal.le_tsum (f := fun n =>
    if n%2=0 then bandOrder I n (ennKernel K n) (undampedWeight n) else 0) 2)

theorem order_zero_ae {K : Kernel} {n : ℕ} {I : Set ℝ} (hI : MeasurableSet I)
    (hm : Measurable (K n)) (hn : ∀ᵐ z ∂positiveBox n, 0 ≤ K n z)
    (h : bandOrder I n (ennKernel K n) (undampedWeight n) = 0) :
    ∀ᵐ z ∂positiveBox n, total z ∈ I → K n z = 0 := by
  have hc := measurable_bandOrderIntegrand hI hm.ennreal_ofReal
    (show Measurable (undampedWeight n) from measurable_const)
  unfold bandOrder at h
  have hf : ((n.factorial:ℝ≥0∞)⁻¹) ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
  have hv := (lintegral_eq_zero_iff hc).mp ((mul_eq_zero.mp h).resolve_left hf)
  filter_upwards [hv,positiveBox_ae n,hn] with z hz hp hnn
  intro hi
  rw [Set.indicator_of_mem hi,one_mul] at hz
  have hp' : (∏ i, ENNReal.ofReal (z i)⁻¹) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr (hp i)))
  by_contra hne
  have hpos := ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne hnn (Ne.symm hne))
  exact (mul_ne_zero (mul_ne_zero hpos hp') one_ne_zero) hz

theorem box_pair_dummy {K : Kernel} (hl : boxLevel K 2) :
    ∀ᵐ z ∂(openWindowBase 2).prod (openWindowBase 2),
      1 < z.2 → kernelPair K z.1 z.2 = kernelSingleton K z.1 := by
  have hsing : ∀ᵐ x ∂openWindowBase 2, 1 < x → kernelSingleton K x = K 0 Fin.elim0 := by
    filter_upwards [(box_one_preserving 2).quasiMeasurePreserving.ae (hl 1)] with x hx
    intro h
    let z : Fin 1 → ℝ := fun _ => x
    have he : packetMobius (kernelOnPacket K z) Finset.univ = 0 :=
      hx (by rw [Fin.sum_univ_one]; exact h)
    rw [show (Finset.univ:Finset (Fin 1)) = {0} by decide,packet_singleton,
      kernelOnPacket_singleton,kernelOnPacket_empty] at he
    exact sub_eq_zero.mp he
  have hpair := (box_two_preserving 2).quasiMeasurePreserving.ae (hl 2)
  rw [GreavesQuadratic.plane, GreavesQuadratic.box, ← Measure.prod_restrict] at hpair
  have hf : ∀ᵐ y ∂openWindowBase 2, 0 < y := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ioo (a := (0:ℝ)) (b := 2))] with y hy
    exact hy.1
  filter_upwards [hpair,Measure.quasiMeasurePreserving_fst.ae hf,
    Measure.quasiMeasurePreserving_snd.ae hsing] with z hz hf' hs'
  intro h
  let ω := fun i : Fin 2 => if i=0 then z.1 else z.2
  have hω : 1 < ∑ i : Fin 2, ω i := by
    rw [Fin.sum_univ_two]
    change 1 < z.1+z.2
    linarith
  have he : packetMobius (kernelOnPacket K ω) Finset.univ = 0 := hz hω
  rw [show (Finset.univ : Finset (Fin 2)) = {0,1} by decide, packet_pair _ (by decide : (0:Fin 2) ≠ 1),
    kernelOnPacket_pair K ω (by decide : (0:Fin 2)<1),
    kernelOnPacket_singleton,kernelOnPacket_singleton,kernelOnPacket_empty] at he
  change kernelPair K z.1 z.2 - kernelSingleton K z.1 - kernelSingleton K z.2 +
    K 0 Fin.elim0 = 0 at he
  rw [hs' h] at he
  linarith

theorem dummy_suppresses_increment {F : Kernel} {x : ℝ} (hx : x ∈ palmWindow)
    (hm : Measurable (F 2)) (hn : positiveNonneg F) (hl : positiveLevel F (1-x))
    (ht : evenBandMass (palmBandAt 4 x) (ennKernel F) undampedWeight = 0) :
    ∀ᵐ y ∂openWindowBase 2, kernelSingleton F y = 0 := by
  have hz := order_zero_ae (K := F) (n := 2) (I := palmBandAt 4 x) measurableSet_Ioo hm
    (hn 2) (le_antisymm ((order_two_le_even F _).trans_eq ht) bot_le)
  have hp := (box_two_preserving 2).quasiMeasurePreserving.ae
    (ae_mono (positive_box_restrict 2) hz)
  rw [GreavesQuadratic.plane, GreavesQuadratic.box, ← Measure.prod_restrict] at hp
  have hd := box_pair_dummy (hl.box_of_le (by linarith [hx.1]))
  filter_upwards [Measure.ae_ae_of_ae_prod hp,Measure.ae_ae_of_ae_prod hd,
    ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0:ℝ)) (b := 2))] with y hy hd' hy'
  have hμ : openWindowBase 2 (Ioo (1:ℝ) 2) ≠ 0 := by
    unfold openWindowBase
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr
      (Ioo_subset_Ioo_left (by norm_num : (0:ℝ) ≤ 1)),Real.volume_Ioo]
    norm_num
  obtain ⟨z,hz',hp',hd''⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμ
    (ae_restrict_of_ae (hy.and hd'))
  rw [← hd'' hz'.1]
  apply hp'
  unfold total
  rw [Fin.sum_univ_two]
  change 1-x < y+z ∧ y+z < 1+4-x
  constructor <;> linarith [hx.1,hx.2,hy'.1,hy'.2,hz'.1,hz'.2]

#print axioms order_two_le_even
#print axioms order_zero_ae
#print axioms box_pair_dummy
#print axioms dummy_suppresses_increment
end GreavesQuadratic
