import GreavesMarkedSpectrum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.OpenPos

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace GreavesMarkedBudget
noncomputable section

def evenTail (A B a t : ℝ) := (A+B*Real.exp (-a*(t-1)))/2

def oddTail (A B a t : ℝ) := (A-B*Real.exp (-a*(t-1)))/2

def oddSingleton (a t : ℝ) := (1-Real.exp (-a*t))/t

def oddRemainder (A B a t : ℝ) := oddTail A B a t - oddSingleton a t

lemma right_closed_le_of_ae {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 1)) (hg : ContinuousOn g (Ici 1))
    (h : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), f t ≤ g t) :
    ∀ t ∈ Ici 1, f t ≤ g t := by
  have hs : Ioi (1 : ℝ) ⊆ Ici 1 := Ioi_subset_Ici_self
  have hEq : (fun t => max (f t) (g t)) =ᵐ[(volume : Measure ℝ).restrict (Ioi 1)] g := by
    filter_upwards [h] with t ht
    exact max_eq_right ht
  have hOpen := Measure.eqOn_open_of_ae_eq hEq isOpen_Ioi ((hf.sup hg).mono hs) (hg.mono hs)
  have hClosure : Ici (1:ℝ) ⊆ closure (Ioi 1) := by rw [closure_Ioi]
  have hClosed := hOpen.of_subset_closure (hf.sup hg) hg hs hClosure
  intro t ht
  exact max_eq_right_iff.mp (hClosed ht)

lemma oddRemainder_continuous (A B a : ℝ) : ContinuousOn (oddRemainder A B a) (Ici 1) := by
  unfold oddRemainder oddTail oddSingleton
  have h1 : Continuous (fun t : ℝ => (A - B * Real.exp (-a * (t-1))) / 2) := by fun_prop
  have h2 : Continuous (fun t : ℝ => 1 - Real.exp (-a*t)) := by fun_prop
  exact h1.continuousOn.sub (h2.continuousOn.div continuousOn_id (fun t ht => by
    change t ≠ 0
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht)))

lemma remainder_upper_continuous : ContinuousOn (fun t : ℝ => 1-1/t) (Ici 1) := by
  exact continuousOn_const.sub (continuousOn_const.div continuousOn_id
    (fun t ht => by change t ≠ 0; exact ne_of_gt (lt_of_lt_of_le zero_lt_one ht)))

lemma oddRemainder_hasDerivAt (A B a : ℝ) :
    HasDerivAt (oddRemainder A B a)
      (a*B/2 - (a*Real.exp (-a)-(1-Real.exp (-a)))) 1 := by
  unfold oddRemainder oddTail oddSingleton
  have hExp : HasDerivAt (fun t : ℝ => Real.exp (-a*(t-1))) (-a) 1 := by
    have h := (((hasDerivAt_id (1:ℝ)).sub_const 1).const_mul (-a)).exp
    simpa only [id_eq, sub_self, mul_zero, Real.exp_zero, mul_one, one_mul] using h
  have he : HasDerivAt (fun t : ℝ => Real.exp (-a*t)) ((-a)*Real.exp (-a)) 1 := by
    have h := ((hasDerivAt_id (1:ℝ)).const_mul (-a)).exp
    simpa only [id_eq, mul_one, mul_comm] using h
  have hOdd := ((hExp.const_mul B).const_sub A).div_const 2
  have hSing := (he.const_sub 1).div (hasDerivAt_id (1:ℝ)) (by norm_num : id (1:ℝ) ≠ 0)
  convert hOdd.sub hSing using 1
  · rfl
  · simp only [id_eq, mul_one, one_pow, div_one]
    ring

lemma oddRemainder_boundary {A B a : ℝ}
    (h : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)),
      0 ≤ oddRemainder A B a t ∧ oddRemainder A B a t ≤ 1-1/t) :
    oddRemainder A B a 1 = 0 ∧
      (∀ t ∈ Ici 1, 0 ≤ oddRemainder A B a t) := by
  have hLow := right_closed_le_of_ae continuousOn_const (oddRemainder_continuous A B a)
    (h.mono (fun _ ht => ht.1))
  have hUp := right_closed_le_of_ae (oddRemainder_continuous A B a) remainder_upper_continuous
    (h.mono (fun _ ht => ht.2))
  exact ⟨le_antisymm (by simpa using hUp 1 (by simp)) (hLow 1 (by simp)), hLow⟩

lemma oddRemainder_right_deriv {A B a : ℝ}
    (h : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)),
      0 ≤ oddRemainder A B a t ∧ oddRemainder A B a t ≤ 1-1/t) :
    0 ≤ 1-Real.exp (-a)-a*(2-A)/2 := by
  obtain ⟨hzero,hpos⟩ := oddRemainder_boundary h
  have hcoef : B = A-2+2*Real.exp (-a) := by
    unfold oddRemainder oddTail oddSingleton at hzero
    norm_num at hzero
    linarith
  have hd := oddRemainder_hasDerivAt A B a
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (1:ℝ)) (by simp)).mp
    hd.hasDerivWithinAt
  have hderiv : 0 ≤ a*B/2 - (a*Real.exp (-a)-(1-Real.exp (-a))) := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_field, hzero, sub_zero]
    change 1 < t at ht
    exact div_nonneg (hpos t (show t ∈ Ici 1 from ht.le)) (sub_nonneg.mpr ht.le)
  rw [hcoef] at hderiv
  linarith

theorem r36_loss_envelope_above_one {a A B : ℝ} (ha : 0 ≤ a)
    (h : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)),
      0 ≤ oddRemainder A B a t ∧ oddRemainder A B a t ≤ 1-1/t) :
    (∀ t : ℝ, 1-evenTail A B a t =
      ((2-A)/2)*(1+Real.exp (-a*(t-1)))-Real.exp (-a)*Real.exp (-a*(t-1))) ∧
      (∀ t : ℝ, a * (1-evenTail A B a t) ≤ 1+Real.exp (-a*(t-1))) := by
  obtain ⟨hzero,_⟩ := oddRemainder_boundary h
  have hcoef : B = A-2+2*Real.exp (-a) := by
    unfold oddRemainder oddTail oddSingleton at hzero
    norm_num at hzero
    linarith
  have hIdentity (t : ℝ) : 1-evenTail A B a t =
    ((2-A)/2)*(1+Real.exp (-a*(t-1)))-Real.exp (-a)*Real.exp (-a*(t-1)) := by
    unfold evenTail
    rw [hcoef]; ring
  refine ⟨hIdentity, fun t => ?_⟩
  have hd := oddRemainder_right_deriv h
  have hcoefle : a*((2-A)/2) ≤ 1 := by linarith only [hd,Real.exp_nonneg (-a)]
  rw [hIdentity, mul_sub, ← mul_assoc]
  have hMain := mul_le_mul_of_nonneg_right hcoefle
    (by positivity : 0 ≤ 1+Real.exp (-a*(t-1)))
  have hTiny : 0 ≤ a*(Real.exp (-a)*Real.exp (-a*(t-1))) := by positivity
  simpa only [one_mul] using sub_le_self _ hTiny |>.trans hMain

theorem r36_loss_envelope_from_ae_tails {a A B : ℝ} (ha : 0 ≤ a)
    {ea oa : ℝ → ℝ}
    (hT : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)),
      ea t + oa t = A ∧ ea t - oa t = B*Real.exp (-a*(t-1)))
    (hOdd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)),
      0 ≤ oa t - oddSingleton a t ∧ oa t - oddSingleton a t ≤ 1-1/t) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)), a*(1-ea t) ≤ 1+Real.exp (-a*(t-1)) := by
  have h : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)),
      0 ≤ oddRemainder A B a t ∧ oddRemainder A B a t ≤ 1-1/t := by
    filter_upwards [hT,hOdd] with t ht ho
    have hEq : oddTail A B a t = oa t := by unfold oddTail; linarith [ht.1,ht.2]
    simpa only [oddRemainder,hEq] using ho
  have hBound := (r36_loss_envelope_above_one ha h).2
  filter_upwards [hT] with t ht
  have hEq : ea t = evenTail A B a t := by unfold evenTail; linarith [ht.1,ht.2]
  rw [hEq]
  exact hBound t

theorem r36_loss_envelope_on_band_from_ae_tails {a A B b ε : ℝ} (ha : 0 ≤ a)
    {ea oa : ℝ → ℝ}
    (hT : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)),
      ea t + oa t = A ∧ ea t - oa t = B*Real.exp (-a*(t-1)))
    (hOdd : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioi 1)),
      0 ≤ oa t - oddSingleton a t ∧ oa t - oddSingleton a t ≤ 1-1/t) :
    ∀ᵐ t ∂((volume : Measure ℝ).restrict (band b ε)), a*(1-ea t) ≤ 1+Real.exp (-a*(t-1)) :=
  ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)
    (r36_loss_envelope_from_ae_tails ha hT hOdd)

#print axioms r36_loss_envelope_on_band_from_ae_tails
#print axioms right_closed_le_of_ae
#print axioms oddRemainder_continuous
#print axioms remainder_upper_continuous
#print axioms oddRemainder_hasDerivAt
#print axioms oddRemainder_boundary
#print axioms oddRemainder_right_deriv
#print axioms r36_loss_envelope_above_one
#print axioms r36_loss_envelope_from_ae_tails

end
end GreavesMarkedBudget
