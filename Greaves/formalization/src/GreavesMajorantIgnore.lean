import GreavesMajorantMark
import GreavesCutoffIgnore

open Filter MeasureTheory GreavesSecondOrder GreavesMarkedBudget Finset
open scoped ENNReal
noncomputable section
namespace GreavesQuadratic

theorem marker_ignores {F : Kernel} {d : ℝ → ℝ} (hF : positiveLevel F (1/2))
    (hd : ∀ x, 1/2 < x → d x = 0) : ignoresLargeAE (marker F d) (1/2) := by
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
  filter_upwards [hsub,positiveBox_ae n] with z hz hp
  rw [← kernelOnPacket_univ (marker F d) z,packetMobius_inversion (kernelOnPacket (marker F d) z) univ,
      packetMobius_inversion (kernelOnPacket (marker F d) z) (smallLabels (1/2) z)]
  symm
  apply Finset.sum_subset (powerset_mono.mpr (Finset.subset_univ _))
  intro S _ hS
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp
    (show ¬ S ⊆ smallLabels (1/2) z from fun h => hS (mem_powerset.mpr h))
  have hlarge : 1/2 < z j := lt_of_not_ge
    (fun h => hj' (mem_filter.mpr ⟨mem_univ _,h⟩))
  have he : kernelOnPacket (marker F d) z = markedSum (kernelOnPacket F z) (d ∘ z) :=
    funext (marker_packet _ _ _)
  rw [he,marker_mobius]
  apply Finset.sum_eq_zero
  intro i hi
  by_cases h : j = i
  · subst i
    simp [hd _ hlarge]
  · have hs : 1/2 < ∑ l ∈ S.erase i, z l :=
      hlarge.trans_le (Finset.single_le_sum (fun l _ => (hp l).le)
        (show j ∈ S.erase i from mem_erase.mpr ⟨h,hj⟩))
    rw [hz _ hs,mul_zero]

def linearKernel (F G : Kernel) (a : ℝ) : Kernel :=
  fun n z => a * F n z + G n z

theorem linearKernel_measurable {F G : Kernel} (hf : ∀ n, Measurable (F n))
    (hg : ∀ n, Measurable (G n)) (a : ℝ) (n : ℕ) : Measurable (linearKernel F G a n) :=
  (measurable_const.mul (hf n)).add (hg n)

theorem linearKernel_ignores {F G : Kernel} {b : ℝ} (hf : ignoresLargeAE F b)
    (hg : ignoresLargeAE G b) (a : ℝ) : ignoresLargeAE (linearKernel F G a) b := by
  intro n
  filter_upwards [hf n,hg n] with z hf' hg'
  unfold linearKernel
  rw [hf',hg']
  rfl

theorem linearKernel_level {F G : Kernel} {b : ℝ} (hf : positiveLevel F b)
    (hg : positiveLevel G b) (a : ℝ) : positiveLevel (linearKernel F G a) b := by
  intro n
  filter_upwards [hf n,hg n] with z hf' hg'
  intro h
  have he : packetMobius (kernelOnPacket (linearKernel F G a) z) univ =
      a * packetMobius (kernelOnPacket F z) univ + packetMobius (kernelOnPacket G z) univ := by
    unfold packetMobius
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro S _
    unfold kernelOnPacket linearKernel
    ring
  rw [he,hf' h,hg' h,mul_zero,add_zero]

def positiveHead (D : Kernel) (r : ℝ) (x : ℝ) :=
  if x ≤ 1/2 then max (kernelSingleton D x) 0 / r else 0

def majorant (D F : Kernel) (r : ℝ) : Kernel :=
  linearKernel F (marker F (positiveHead D r)) (max (D 0 Fin.elim0) 0 / r)

theorem positiveHead_gt (D : Kernel) (r : ℝ) (x : ℝ) (hx : 1/2 < x) :
    positiveHead D r x = 0 := by simp only [positiveHead,not_le.mpr hx,ite_false]

theorem positiveHead_nonneg (D : Kernel) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    0 ≤ positiveHead D r x := by
  unfold positiveHead
  split_ifs
  · exact div_nonneg (le_max_right _ _) hr.le
  · exact le_rfl

theorem positiveHead_measurable {D : Kernel} (hm : ∀ n, Measurable (D n)) (r : ℝ) :
    Measurable (positiveHead D r) := by
  have h1 : Measurable (kernelSingleton D) :=
    (hm 1).comp (measurable_pi_iff.mpr (fun _ => measurable_id))
  unfold positiveHead
  apply Measurable.ite (show MeasurableSet (Set.Iic (1/2:ℝ)) from measurableSet_Iic)
  · exact (h1.max measurable_const).div_const r
  · exact measurable_const

theorem majorant_ignores {F : Kernel} (D : Kernel) (r : ℝ) (hl : positiveLevel F (1/2)) :
    ignoresLargeAE (majorant D F r) (1/2) :=
  linearKernel_ignores (ignoresLargeAE_of_level hl) (marker_ignores hl (positiveHead_gt D r)) _

theorem majorant_level {F : Kernel} (D : Kernel) (r : ℝ) (hl : positiveLevel F (1/2)) :
    positiveLevel (majorant D F r) 1 :=
  linearKernel_level (hl.mono (by norm_num)) (marker_level hl (positiveHead_gt D r)) _

theorem majorant_measurable {F D : Kernel} (hd : ∀ n, Measurable (D n))
    (hf : ∀ n, Measurable (F n)) (r : ℝ) (n : ℕ) : Measurable (majorant D F r n) :=
  linearKernel_measurable hf (marker_measurable hf (positiveHead_measurable hd r)) _ n

theorem majorant_nonneg {F : Kernel} (D : Kernel) {r : ℝ} (hr : 0 < r) (hn : positiveNonneg F) :
    positiveNonneg (majorant D F r) := by
  intro n
  filter_upwards [hn n,marker_nonnegative hn (positiveHead_nonneg D hr) n] with z hf hg
  exact add_nonneg (mul_nonneg (div_nonneg (le_max_right _ _) hr.le) hf) hg

#print axioms marker_ignores
#print axioms linearKernel_measurable
#print axioms linearKernel_ignores
#print axioms linearKernel_level
#print axioms positiveHead_gt
#print axioms positiveHead_nonneg
#print axioms positiveHead_measurable
#print axioms majorant_ignores
#print axioms majorant_level
#print axioms majorant_measurable
#print axioms majorant_nonneg
end GreavesQuadratic
