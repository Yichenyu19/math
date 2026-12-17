import GreavesCostNormalization
import GreavesSingleScale

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget GreavesSupport
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

def dilate (b : ℝ) {n : ℕ} (z : Fin n → ℝ) : Fin n → ℝ := fun i => b*z i

def scaledKernel (K : Kernel) (b g : ℝ) : Kernel := fun n z => K n (dilate b z) / g

theorem dilate_measurable (b : ℝ) (n : ℕ) :
    Measurable (fun z : Fin n → ℝ => dilate b z) :=
  .of_eval fun i => measurable_const.mul (measurable_pi_apply i)

theorem scale_axis {b : ℝ} (hb : 0 < b) {V T : Set ℝ} (ht : MeasurableSet T)
    (h : (fun x => b*x) ⁻¹' T = V) (S : Set ℝ) (hS : MeasurableSet S) :
    ENNReal.ofReal b * ((volume : Measure ℝ).restrict V) ((fun x => b*x) ⁻¹' S) =
      ((volume : Measure ℝ).restrict T) S := by
  have hm : Measurable (fun x => b*x) := measurable_const.mul measurable_id
  have he := congrArg (fun μ : Measure ℝ => μ (S ∩ T)) (Real.smul_map_volume_mul_left hb.ne')
  simp only [Measure.smul_apply,smul_eq_mul,abs_of_pos hb,Measure.map_apply hm (hS.inter ht)] at he
  rw [Measure.restrict_apply (hm hS), Measure.restrict_apply hS,← h,← Set.preimage_inter]
  exact he

theorem scale_pi {b : ℝ} (hb : 0 < b) {V T : Set ℝ} (ht : MeasurableSet T)
    (h : (fun x => b*x) ⁻¹' T = V) (n : ℕ) :
    tupleMeasure ((volume : Measure ℝ).restrict T) n =
    (ENNReal.ofReal b)^n • (tupleMeasure ((volume : Measure ℝ).restrict V) n).map (dilate b) := by
  unfold tupleMeasure
  apply Measure.pi_eq
  intro S hS
  have he : (@dilate b n) ⁻¹' (Set.univ.pi S) =
      Set.univ.pi (fun i => (fun x => b*x) ⁻¹' (S i)) := by
    ext z; simp only [mem_preimage,mem_univ_pi,dilate]
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (dilate_measurable b n)
    (MeasurableSet.univ_pi hS),he,Measure.pi_pi]
  conv_rhs =>
    enter [2,i]
    rw [← scale_axis hb ht h (S i) (hS i)]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem scale_pi_qmp {b : ℝ} (hb : 0 < b) {V T : Set ℝ} (ht : MeasurableSet T)
    (h : (fun x => b*x) ⁻¹' T = V) (n : ℕ) :
    Measure.QuasiMeasurePreserving (dilate b)
      (tupleMeasure ((volume : Measure ℝ).restrict V) n)
      (tupleMeasure ((volume : Measure ℝ).restrict T) n) := by
  refine ⟨dilate_measurable _ _,?_⟩
  conv_rhs => rw [scale_pi hb ht h n]
  exact Measure.absolutelyContinuous_smul (pow_ne_zero n (ENNReal.ofReal_ne_zero_iff.mpr hb))

theorem scale_positive_qmp {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Measure.QuasiMeasurePreserving (dilate b) (positiveBox n) (positiveBox n) := by
  apply scale_pi_qmp hb measurableSet_Ioi
  ext x
  exact mul_pos_iff_of_pos_left hb

theorem scale_openAxis_qmp {b : ℝ} (hb : 0 < b) :
    Measure.QuasiMeasurePreserving (fun x => b*x) (openWindowBase 1) (openWindowBase b) := by
  have hm : Measurable (fun x => b*x) := measurable_const.mul measurable_id
  have ht : (fun x => b*x) ⁻¹' Ioo 0 b = Ioo 0 1 := by
    ext x
    change 0 < b*x ∧ b*x < b ↔ 0 < x ∧ x < 1
    rw [mul_pos_iff_of_pos_left hb,mul_lt_iff_lt_one_right hb]
  have he : openWindowBase b = ENNReal.ofReal b • (openWindowBase 1).map (fun x => b*x) := by
    ext S hS
    rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply hm hS]
    exact (scale_axis hb measurableSet_Ioo ht S hS).symm
  refine ⟨hm,?_⟩
  conv_rhs => rw [he]
  exact Measure.absolutelyContinuous_smul (ENNReal.ofReal_ne_zero_iff.mpr hb)

theorem scaled_mobius {n : ℕ} (K : Kernel) (b g : ℝ) (z : Fin n → ℝ) :
    packetMobius (kernelOnPacket (scaledKernel K b g) z) Finset.univ =
      packetMobius (kernelOnPacket K (dilate b z)) Finset.univ / g := by
  unfold packetMobius
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S _
  rw [mul_div_assoc]
  rfl

theorem scaled_level {K : Kernel} {b : ℝ} (hb : 0 < b) (g : ℝ)
    (hl : positiveLevel K b) : positiveLevel (scaledKernel K b g) 1 := by
  intro n
  filter_upwards [(scale_positive_qmp hb n).ae (hl n)] with z hz
  intro ht
  have hs : b < total (dilate b z) := by
    simp only [total,dilate,← Finset.mul_sum]
    exact (lt_mul_iff_one_lt_right hb).mpr ht
  rw [scaled_mobius,hz hs,zero_div]

theorem scaled_nonneg {K : Kernel} {b g : ℝ} (hb : 0 < b) (hg : 0 < g) (hn : positiveNonneg K) :
    positiveNonneg (scaledKernel K b g) := by
  intro n
  filter_upwards [(scale_positive_qmp hb n).ae (hn n)] with z hz
  exact div_nonneg hz hg.le

theorem scaled_measurable {K : Kernel} (hm : ∀ n, Measurable (K n)) (b g : ℝ) :
    ∀ n, Measurable (scaledKernel K b g n) :=
  fun n => ((hm n).comp (dilate_measurable _ _)).div_const _

theorem scaled_symm {K : Kernel} (hs : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z)
    (b g : ℝ) :
    ∀ n (e : Equiv.Perm (Fin n)) z, scaledKernel K b g n (z ∘ e) = scaledKernel K b g n z :=
  fun n e z => congrArg (fun r => r/g) (hs n e (dilate b z))

#print axioms dilate_measurable
#print axioms scale_axis
#print axioms scale_pi
#print axioms scale_pi_qmp
#print axioms scale_positive_qmp
#print axioms scale_openAxis_qmp
#print axioms scaled_mobius
#print axioms scaled_level
#print axioms scaled_nonneg
#print axioms scaled_measurable
#print axioms scaled_symm
end GreavesQuadratic
