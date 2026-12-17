import GreavesMarkSlice

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

def ennKernel (K : Kernel) (n : ℕ) (z : Fin n → ℝ) := ENNReal.ofReal (K n z)

def ignoreBigPair (K : Kernel) :=
  ∀ᵐ z ∂GreavesQuadratic.plane.restrict (GreavesQuadratic.box 2),
    1/2 < z.2 → kernelPair K z.1 z.2 = kernelSingleton K z.1

theorem weighted_single {K : Kernel} (h : weightedBoxIntegrable K 2) :
    IntegrableOn (fun x => kernelSingleton K x / x) oneWindow := by
  have hi := (box_one_preserving 1).integrable_comp_of_integrable
    ((h 1).mono_measure (packetBox_mono (by norm_num : (1:ℝ) ≤ 2) _))
  apply hi.congr
  filter_upwards with x
  simp only [Function.comp_apply,Fin.prod_univ_one,kernelSingleton]

theorem weighted_pair {K : Kernel} (h : weightedBoxIntegrable K 2) :
    IntegrableOn (fun z => kernelPair K z.1 z.2 / (z.1*z.2)) unitBox GreavesQuadratic.plane := by
  have hi := (box_two_preserving 1).integrable_comp_of_integrable
    ((h 2).mono_measure (packetBox_mono (by norm_num : (1:ℝ) ≤ 2) _))
  apply hi.congr
  filter_upwards with z
  simp only [Function.comp_apply,Fin.prod_univ_two]
  rfl

theorem marked_half {K : Kernel} {a b : ℝ} (hb : b ≤ 2) (hh : ignoreBigPair K) :
    ∀ᵐ y ∂openWindowBase 2, 1/2 < y →
      kernelSingleton (markedKernel K a b) y = markedKernel K a b 0 Fin.elim0 := by
  unfold ignoreBigPair at hh
  rw [GreavesQuadratic.plane, GreavesQuadratic.box, ← Measure.prod_restrict] at hh
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
  intro h
  rw [marked_one,marked_zero]
  apply integral_congr_ae
  filter_upwards [ae_mono (window_mono hb) hy] with x hx
  exact congrArg (fun u => W a x * u) (hx h)

theorem marked_depleted_ae {K : Kernel} {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2)
    (hi : weightedBoxIntegrable K 2) (hn : boxNonneg K 2) (n : ℕ) :
    ∀ᵐ z ∂packetBox 2 n,
      depletedKernel a b (ennKernel K (n+1)) z = ENNReal.ofReal (markedKernel K a b n z) := by
  have ht := (cons_preserving 2 n).quasiMeasurePreserving.ae (hn (n+1))
  have hsmall := ae_mono (Measure.prod_mono (window_mono hb) le_rfl) ht
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hsmall
  filter_upwards [(mark_integrand_integrable ha hb hi n).prod_left_ae,
    Measure.ae_ae_of_ae_prod hswap] with z hz hz'
  let f := fun x => W a x * withHead K x n z
  have hpos : ∀ᵐ x ∂openWindowBase b, 0 < x := by
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Ioo (a := (0:ℝ)) (b := b))] with x hx
    exact hx.1
  have hnn : 0 ≤ᵐ[openWindowBase b] f := by
    filter_upwards [hz',hpos] with x hx hx'
    exact mul_nonneg (W_nonneg ha hx'.le) hx
  change _ = ENNReal.ofReal (∫ x, f x ∂openWindowBase b)
  rw [ofReal_integral_eq_lintegral_ofReal hz hnn]
  apply lintegral_congr_ae
  filter_upwards [hpos] with x hx
  change singleMarkKernel a x * ennKernel K (n+1) (Fin.cons x z) =
    ENNReal.ofReal (W a x * withHead K x n z)
  rw [ENNReal.ofReal_mul (W_nonneg ha hx.le)]
  unfold singleMarkKernel W
  rw [show -a*x = -x*a by ring]
  rfl

theorem marked_depleted_one {K : Kernel} {a b ε : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2)
    (hε : ε < 1) (hi : weightedBoxIntegrable K 2) (hn : boxNonneg K 2) (hh : ignoreBigPair K) :
    ∀ᵐ y ∂volume.restrict (Ioo (1:ℝ) (1+ε)),
      depletedKernel a b (ennKernel K 2) (fun _ => y) =
        ENNReal.ofReal (dMass a b (kernelSingleton K)) := by
  have hs : Ioo (1:ℝ) (1+ε) ⊆ Ioo 0 2 := Ioo_subset_Ioo (by norm_num) (by linarith)
  have hd := (box_one_preserving 2).quasiMeasurePreserving.ae (marked_depleted_ae ha hb hi hn 1)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs hd,
    ae_restrict_of_ae_restrict_of_subset hs (marked_half (a := a) hb hh),
    ae_restrict_mem (μ := volume) measurableSet_Ioo] with y hy hy' hy0
  have he := (hy' (by linarith [hy0.1])).trans (marked_zero K a b)
  exact hy.trans (congrArg ENNReal.ofReal he)

#print axioms weighted_single
#print axioms weighted_pair
#print axioms marked_half
#print axioms marked_depleted_ae
#print axioms marked_depleted_one
end GreavesQuadratic
