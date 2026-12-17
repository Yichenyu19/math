import GreavesPalmPositive
import GreavesTailReduction

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

local instance (n : ℕ) : SigmaFinite (positiveBox n) := by unfold positiveBox; infer_instance

def positiveLevel (K : Kernel) (b : ℝ) :=
  ∀ n, ∀ᵐ ω ∂positiveBox n, b < total ω →
    packetMobius (kernelOnPacket K ω) Finset.univ = 0

def positiveNonneg (K : Kernel) := ∀ n, ∀ᵐ ω ∂positiveBox n, 0 ≤ K n ω

def increment (K : Kernel) (x : ℝ) : Kernel :=
  fun n ω => withHead K x n ω - K n ω

theorem positive_cons (n : ℕ) :
    MeasurePreserving (fun z : ℝ × (Fin n → ℝ) => Fin.cons z.1 z.2)
      (positiveAxis.prod (positiveBox n)) (positiveBox (n+1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have hem : MeasurePreserving e.symm (positiveAxis.prod (positiveBox n)) (positiveBox (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ => positiveAxis) (0:Fin (n+1))).symm
  convert hem using 1
  funext z
  exact (Fin.insertNth_zero' _ _).symm

theorem positive_box_restrict (n : ℕ) :
    packetBox 2 n ≤ positiveBox n := box_le_positiveBox n

theorem positiveLevel.box_of_le {F : Kernel} {b : ℝ} (h : positiveLevel F b)
    (hb : b ≤ 1) : boxLevel F 2 := by
  intro n
  filter_upwards [ae_mono (positive_box_restrict n) (h n)] with z hz
  exact fun h' => hz (hb.trans_lt h')

theorem largeAxis_le : largeBase ≤ positiveAxis :=
  Measure.restrict_mono (fun _ h => (by norm_num : (0:ℝ)<1/2).trans h.1) le_rfl

theorem measurable_increment_joint {K : Kernel} (hm : ∀ n, Measurable (K n)) (n : ℕ) :
    Measurable (fun z : ℝ × (Fin n → ℝ) => increment K z.1 n z.2) :=
  ((hm _).comp (positive_cons n).measurable).sub ((hm _).comp measurable_snd)

theorem increment_mobius (K : Kernel) (x : ℝ) {n : ℕ} (ω : Fin n → ℝ) :
    packetMobius (kernelOnPacket (increment K x) ω) Finset.univ =
    packetMobius (kernelOnPacket K (Fin.cons x ω)) Finset.univ := by
  have he : packetMobius (kernelOnPacket (increment K x) ω) Finset.univ =
      packetMobius (kernelOnPacket (withHead K x) ω) Finset.univ -
      packetMobius (kernelOnPacket K ω) Finset.univ := by
    unfold packetMobius
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    rw [← mul_sub]
    rfl
  rw [he,packetMobius_withHead,add_sub_cancel_right]

theorem increment_level {K : Kernel} (hl : positiveLevel K 1) :
    ∀ᵐ x ∂largeBase, positiveLevel (increment K x) (1-x) := by
  unfold positiveLevel
  rw [ae_all_iff]
  intro n
  have hc := (positive_cons n).quasiMeasurePreserving.ae (hl (n+1))
  filter_upwards [ae_mono largeAxis_le (Measure.ae_ae_of_ae_prod hc)] with x hx
  filter_upwards [hx] with ω hω
  intro h
  rw [increment_mobius]
  apply hω
  change 1 < total (Fin.cons x ω)
  unfold total
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  unfold total at h
  linarith

theorem large_append_nonnegative {K : Kernel}
    (h0 : K 0 Fin.elim0 = 1) (hn : positiveNonneg K) (hl : positiveLevel K 1) (n k : ℕ) :
    ∀ᵐ ω ∂positiveBox k, ∀ᵐ y ∂Measure.pi (fun _ : Fin n => largeBase),
      0 ≤ K k ω + ∑ i : Fin n, increment K (y i) k ω := by
  have h' := cardinal_kernel_ae_packets_measure positiveAxis K h0 hn hl (n+k)
  have ha := (append_preserving positiveAxis n k).quasiMeasurePreserving.ae h'
  have he : Measure.pi (fun _ : Fin n => largeBase) ≤ positiveBox n := by
    have hsub : Ioo (1/2:ℝ) 1 ⊆ Ioi 0 := fun x hx => (by norm_num : (0:ℝ)<1/2).trans hx.1
    have hle := Measure.restrict_mono
      (μ := Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
      (ν := Measure.pi (fun _ : Fin n => (volume : Measure ℝ)))
      (show Set.univ.pi (fun _ : Fin n => Ioo (1/2:ℝ) 1) ⊆
        Set.univ.pi (fun _ : Fin n => Ioi (0:ℝ)) from Set.pi_mono (fun _ _ => hsub)) le_rfl
    rw [Measure.restrict_pi_pi,Measure.restrict_pi_pi] at hle
    exact hle
  have hw := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    (ae_mono (Measure.prod_mono he le_rfl) ha)
  have hmem : ∀ᵐ y ∂Measure.pi (fun _ : Fin n => largeBase), ∀ i, 1/2 < y i := by
    rw [ae_all_iff]
    intro i
    have hh : ∀ᵐ y ∂largeBase, 1/2 < y := by
      filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Ioo (a := (1/2:ℝ)) (b := 1))] with y hy
      exact hy.1
    exact Measure.tendsto_eval_ae_ae hh
  filter_upwards [Measure.ae_ae_of_ae_prod hw,positiveBox_ae k] with ω hω hm
  filter_upwards [hω,hmem] with y hy hy'
  unfold increment
  rw [← high_append_formula K y ω hy' hm hy.2.2.1, ← kernelOnPacket_univ K (Fin.append y ω)]
  exact hy.2.1

theorem increment_nonnegative {K : Kernel} (h0 : K 0 Fin.elim0 = 1)
    (hm : ∀ n, Measurable (K n)) (hn : positiveNonneg K) (hl : positiveLevel K 1) :
    ∀ᵐ x ∂largeBase, positiveNonneg (increment K x) := by
  unfold positiveNonneg
  rw [ae_all_iff]
  intro k
  refine (Measure.ae_ae_comm (p := fun x ω => 0 ≤ increment K x k ω)
    (measurableSet_le measurable_const (measurable_increment_joint hm k))).mpr ?_
  have hN := ae_all_iff.mpr (fun n => large_append_nonnegative h0 hn hl n k)
  filter_upwards [hN] with ω hω
  exact ae_nonnegative_of_iid_sums largeBase (K k ω) (fun x => increment K x k ω) hω

#print axioms positive_cons
#print axioms positive_box_restrict
#print axioms positiveLevel.box_of_le
#print axioms largeAxis_le
#print axioms measurable_increment_joint
#print axioms increment_mobius
#print axioms increment_level
#print axioms large_append_nonnegative
#print axioms increment_nonnegative
end GreavesQuadratic
