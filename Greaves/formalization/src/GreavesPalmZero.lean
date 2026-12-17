import GreavesPalmDummy

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic
local instance (n : ℕ) : SigmaFinite (positiveBox n) := by unfold positiveBox; infer_instance

def plainPiece {n : ℕ} (I : Set ℝ) (C : (Fin n → ℝ) → ℝ≥0∞) (z : Fin n → ℝ) :=
  I.indicator (fun _ => (1:ℝ≥0∞)) (total z) * (C z * ∏ i, ENNReal.ofReal (z i)⁻¹) *
    undampedWeight n z

theorem shifted_piece_measurable {n : ℕ} {C : (Fin n → ℝ) → ℝ≥0∞}
    (hC : Measurable C) (h : ℝ) :
    Measurable (fun q : ℝ × (Fin n → ℝ) => plainPiece (palmBandAt h q.1) C q.2) := by
  let T := {q : ℝ × (Fin n → ℝ) | total q.2 ∈ palmBandAt h q.1}
  have hm : Measurable (fun q : ℝ × (Fin n → ℝ) => total q.2) :=
    measurable_total.comp measurable_snd
  have hT : MeasurableSet T :=
    (measurableSet_lt (measurable_const.sub measurable_fst) hm).inter
      (measurableSet_lt hm (measurable_const.sub measurable_fst))
  have hind : Measurable (fun q : ℝ × (Fin n → ℝ) =>
      (palmBandAt h q.1).indicator (fun _ => (1:ℝ≥0∞)) (total q.2)) :=
    Measurable.ite hT measurable_const measurable_const
  exact (hind.mul ((hC.comp measurable_snd).mul (by fun_prop))).mul measurable_const

theorem single_window_length {t h : ℝ} (hh : h < t) (ht : t < 1/2) :
    largeBase (Ioo (1-t) (1+h-t)) = ENNReal.ofReal h := by
  have hs : Ioo (1-t) (1+h-t) ⊆ Ioo (1/2:ℝ) 1 := Ioo_subset_Ioo (by linarith) (by linarith)
  rw [largeBase,Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr hs,Real.volume_Ioo]
  congr 1
  ring

theorem single_window_lower {n : ℕ} (C : (Fin n → ℝ) → ℝ≥0∞)
    {h r : ℝ} (hh : h < r) (z : Fin n → ℝ) :
    ENNReal.ofReal h * plainPiece (Ioo r (1/2)) C z ≤
      ∫⁻ x, plainPiece (palmBandAt h x) C z ∂largeBase := by
  by_cases hz : total z ∈ Ioo r (1/2)
  · let S := Ioo (1-total z) (1+h-total z)
    let v := C z * ∏ i, ENNReal.ofReal (z i)⁻¹
    have he : (fun x => plainPiece (palmBandAt h x) C z) = S.indicator (fun _ => v) := by
      funext x
      have hi : total z ∈ palmBandAt h x ↔ x ∈ S := by
        change 1-x < total z ∧ total z < 1+h-x ↔ 1-total z < x ∧ x < 1+h-total z
        constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
      unfold plainPiece undampedWeight
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem (hi.mpr hx),Set.indicator_of_mem hx,one_mul,mul_one]
      · rw [Set.indicator_of_notMem (mt hi.mp hx),Set.indicator_of_notMem hx,zero_mul,zero_mul]
    rw [he,lintegral_indicator_const measurableSet_Ioo,
      single_window_length (hh.trans hz.1) hz.2]
    unfold plainPiece undampedWeight
    rw [Set.indicator_of_mem hz,one_mul,mul_one,mul_comm]
  · unfold plainPiece
    rw [Set.indicator_of_notMem hz,zero_mul,zero_mul,mul_zero]
    exact bot_le

theorem order_shift_lower {n : ℕ} {C : (Fin n → ℝ) → ℝ≥0∞}
    (hC : Measurable C) {h r : ℝ} (hh : h < r) :
    ENNReal.ofReal h * bandOrder (Ioo r (1/2)) n C (undampedWeight n) ≤
      ∫⁻ x, bandOrder (palmBandAt h x) n C (undampedWeight n) ∂largeBase := by
  let v := ((n.factorial:ℝ≥0∞)⁻¹)
  have hv : v ≠ ∞ := by unfold v; simp [Nat.factorial_ne_zero]
  change ENNReal.ofReal h * (v * ∫⁻ z, plainPiece (Ioo r (1/2)) C z ∂positiveBox n) ≤
    ∫⁻ x, v * ∫⁻ z, plainPiece (palmBandAt h x) C z ∂positiveBox n ∂largeBase
  rw [mul_left_comm,lintegral_const_mul' _ _ hv,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply mul_le_mul_right
  rw [lintegral_lintegral_swap (f := fun x z => plainPiece (palmBandAt h x) C z)
    (shifted_piece_measurable hC h).aemeasurable]
  exact lintegral_mono (single_window_lower C hh)

theorem pair_lower_band_zero {K : Kernel} (hcore : KernelCore K) (hn : positiveNonneg K)
    (hl : positiveLevel K 1) (hO : oddTailUnit K) {r : ℝ} (hr : 0 < r) :
    bandOrder (Ioo r (1/2)) 2 (ennKernel K 2) (undampedWeight 2) = 0 := by
  apply vanishes_of_linear_estimate (b := min r 1) (C := 1) (lt_min hr zero_lt_one) zero_le_one
  intro h hh hh'
  rw [ENNReal.ofReal_one,one_mul]
  refine (order_shift_lower (n := 2) (C := ennKernel K 2)
    (hcore.measurable 2).ennreal_ofReal (lt_min_iff.mp hh').1).trans ?_
  refine le_trans ?_ (shift_budget hcore hO hh (lt_min_iff.mp hh').2)
  apply lintegral_mono_ae
  filter_upwards [increment_nonnegative hcore.empty hcore.measurable hn hl] with x hx
  refine (order_two_le_even K _).trans ?_
  apply even_mono_of_ae
  intro n
  filter_upwards [hx n] with z hz
  exact sub_nonneg.mp hz

theorem palm_zero_half_pair {K : Kernel} (hcore : KernelCore K) (hn : positiveNonneg K)
    (hl : positiveLevel K 1) (hO : oddTailUnit K) :
    ∀ᵐ z ∂GreavesQuadratic.plane.restrict unitBox,
      z.1+z.2 < 1/2 → kernelPair K z.1 z.2 = 0 := by
  have hall : ∀ᵐ z ∂positiveBox 2, ∀ m : ℕ, total z ∈ Ioo (1/((m:ℝ)+1)) (1/2) → K 2 z = 0 := by
    rw [ae_all_iff]
    intro m
    exact order_zero_ae measurableSet_Ioo (hcore.measurable 2) (hn 2)
      (pair_lower_band_zero hcore hn hl hO (by positivity))
  have hz : ∀ᵐ z ∂positiveBox 2, total z < 1/2 → K 2 z = 0 := by
    filter_upwards [hall,positiveBox_ae 2] with z hz hp
    intro h
    have ht : 0 < total z := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
    obtain ⟨m,hm⟩ := exists_nat_gt (1 / total z)
    have hm' : 1 / ((m:ℝ)+1) < total z := by
      rw [div_lt_iff₀ (by positivity : 0 < (m:ℝ)+1)]
      nlinarith [(div_lt_iff₀ ht).mp hm]
    exact hz m ⟨hm',h⟩
  have hv := (box_two_preserving 1).quasiMeasurePreserving.ae
    (ae_mono ((packetBox_mono (by norm_num : (1:ℝ) ≤ 2) 2).trans (positive_box_restrict 2)) hz)
  filter_upwards [hv] with z hz
  intro h
  apply hz
  rw [total,Fin.sum_univ_two]
  exact h

#print axioms shifted_piece_measurable
#print axioms single_window_length
#print axioms single_window_lower
#print axioms order_shift_lower
#print axioms pair_lower_band_zero
#print axioms palm_zero_half_pair
end GreavesQuadratic
