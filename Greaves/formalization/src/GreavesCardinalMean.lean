import GreavesAffineSlice
import GreavesEventualMean

open Filter MeasureTheory Set GreavesSecondOrder
open scoped Topology
noncomputable section
namespace GreavesQuadratic

abbrev Kernel := (n : ℕ) → (Fin n → ℝ) → ℝ

def levelOneOnUnit (K : Kernel) :=
  ∀ n, ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => openWindowBase 1),
    1 < ∑ i, ω i → packetMobius (kernelOnPacket K ω) Finset.univ = 0

def nonnegativeOnUnit (K : Kernel) :=
  ∀ n, ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => openWindowBase 1), 0 ≤ K n ω

theorem pair_nonnegative {K : Kernel} (hn : nonnegativeOnUnit K) :
    ∀ᵐ z ∂plane.restrict unitBox, 0 ≤ kernelPair K z.1 z.2 := by
  rw [plane, unitBox, ← Measure.prod_restrict]
  have hp := (measurePreserving_finTwoArrow (openWindowBase 1)).symm
  filter_upwards [hp.quasiMeasurePreserving.ae (hn 2)] with z hz
  have h : MeasurableEquiv.finTwoArrow.symm z = (fun i : Fin 2 => if i=0 then z.1 else z.2) := by
    ext i
    fin_cases i <;> rfl
  rw [h] at hz
  exact hz

theorem pair_gap_measurable {K : Kernel} (hm : ∀ n, Measurable (K n)) :
    Measurable (pairGap (kernelSingleton K) (kernelPair K)) := by
  have hc : Measurable (kernelSingleton K) :=
    (hm 1).comp (measurable_pi_iff.mpr (fun _ => measurable_id))
  have hg : Measurable (fun z : ℝ × ℝ => kernelPair K (1/2-z.1) (1/2-z.2)) := by
    apply (hm 2).comp
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact measurable_const.sub measurable_fst
    · exact measurable_const.sub measurable_snd
  exact ((hg.sub (hc.comp (measurable_const.sub measurable_fst))).sub
    (hc.comp (measurable_const.sub measurable_snd))).add measurable_const

theorem level_three_slices {K : Kernel} (h0 : K 0 Fin.elim0 = 1)
    (hn : nonnegativeOnUnit K) (hl : levelOneOnUnit K) {b : ℝ} (hb : b ≤ 1/6) :
    ∀ᵐ h ∂volume.restrict (Ioo (0:ℝ) (1/2)),
      triLevelSquare (kernelSingleton K) (kernelPair K) (kernelTriple K) b h := by
  filter_upwards [cardinal_kernel_ae_affine_slice hb K h0 (hn 3) (hl 3)] with h hh
  unfold triLevelSquare
  rw [plane, box, ← Measure.prod_restrict]
  filter_upwards [hh] with z hz
  exact hz.1

theorem tests_of_cardinal_kernel {K : Kernel} (h0 : K 0 Fin.elim0 = 1)
    (hn : nonnegativeOnUnit K) (hl : levelOneOnUnit K)
    (hc : IntegrableOn (fun x => kernelSingleton K x / x) oneWindow)
    (hg : IntegrableOn (fun z => kernelPair K z.1 z.2/(z.1*z.2)) unitBox plane)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/6) :
    pairTests (kernelSingleton K) (kernelPair K) b := by
  intro s hs
  rw [plane, box, ← Measure.prod_restrict]
  rw [IntegrableOn, plane, unitBox, ← Measure.prod_restrict] at hg
  exact exponential_square_test_from_positive_cardinal_kernel hs hb hb' K h0 hn hl hc hg

/-- All noncritical slices and all signed tests have been discharged.
The inputs below are the remaining critical-density consequences to
be established separately from a hypothetical extremal kernel. -/
theorem cardinal_kernel_mean {K : Kernel} (h0 : K 0 Fin.elim0 = 1)
    (hm : ∀ n, Measurable (K n)) (hn : nonnegativeOnUnit K) (hl : levelOneOnUnit K)
    (hc : IntegrableOn (fun x => kernelSingleton K x / x) oneWindow)
    (hg : IntegrableOn (fun z => kernelPair K z.1 z.2/(z.1*z.2)) unitBox plane)
    (hsingle : ∀ᵐ x ∂volume.restrict oneWindow, x ≤ kernelSingleton K x)
    (hzero : ∀ᵐ z ∂plane.restrict unitBox, z.1+z.2 < 1/2 → kernelPair K z.1 z.2 = 0)
    (hod : ∀ᵐ t ∂volume.restrict (Ioo (1:ℝ) 2), oddSlice (kernelTriple K) t) :
    ∀ᶠ a : ℝ in atTop,
      0 < dMass a (width a) (kernelSingleton K) ∧
      1/2 ≤ edgeMean a (width a) (kernelSingleton K) (kernelPair K) ∧
      edgeMean a (width a) (kernelSingleton K) (kernelPair K) ≤ 1/2+width a :=
  eventually_edge_mean hc hg hsingle (pair_nonnegative hn) hzero
    (pair_gap_measurable hm) hod (fun _ _ hb => level_three_slices h0 hn hl hb)
    (fun _ hb hb' => tests_of_cardinal_kernel h0 hn hl hc hg hb hb')

#print axioms pair_nonnegative
#print axioms pair_gap_measurable
#print axioms level_three_slices
#print axioms tests_of_cardinal_kernel
#print axioms cardinal_kernel_mean
end GreavesQuadratic
