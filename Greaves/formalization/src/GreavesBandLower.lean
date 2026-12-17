import GreavesParabola
import GreavesEventualMean

open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace GreavesQuadratic

theorem parabola_short_lower {d e c t ε b : ℝ}
    (hd : 0 ≤ d) (hb : 0 ≤ b) (he : e ≤ d*b)
    (hn : 0 ≤ parabola d e c (3/2))
    (ht : 1 ≤ t) (ht' : t ≤ 1+ε) (hε : ε ≤ 1/2) :
    d*((1/2-ε)^2/2 - 3*b/2) ≤ parabola d e c t := by
  have he0 := mul_le_mul_of_nonneg_right he (show 0 ≤ 3/2-t by linarith)
  have heu := mul_le_mul_of_nonneg_left (show 3/2-t ≤ 1/2 by linarith) (mul_nonneg hd hb)
  have hs := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 1/2-ε)
      (show 1/2-ε ≤ 3/2-t by linarith) 2) hd
  unfold parabola at hn ⊢
  nlinarith only [hn,he0,heu,hs]

theorem J_band_lower {d b ε : ℝ} {p : ℝ → ℝ} {q : ℝ → ℝ → ℝ}
    (h : MarkedLow d p q) (hd : 0 ≤ d) (hb : 0 ≤ b)
    (he : edgeIncome p ≤ d*b)
    (hn : ∀ᵐ t ∂volume.restrict (Ioo (1:ℝ) 2), 0 ≤ J d p q t)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1/2) :
    d*ε*((1/2-ε)^2/2 - 3*b/2) ≤ ∫ t in Ioo (1:ℝ) (1+ε), J d p q t := by
  let P := parabola d (edgeIncome p) (intercept d p q)
  let C := d*((1/2-ε)^2/2 - 3*b/2)
  have hc : Continuous P := by unfold P parabola; fun_prop
  have heq : (∫ t in Ioo (1:ℝ) (1+ε), J d p q t) = ∫ t in Ioo 1 (1+ε), P t := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    exact J_eq_parabola h ht.1 (by linarith [ht.2])
  rw [heq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (show (1:ℝ) ≤ 1+ε by linarith)]
  have hlo : (∫ _ in (1:ℝ)..1+ε, C) ≤ ∫ t in (1:ℝ)..1+ε, P t :=
    intervalIntegral.integral_mono_on_of_le_Ioo (by linarith : (1:ℝ) ≤ 1+ε)
      intervalIntegrable_const (hc.intervalIntegrable _ _)
      (fun _ ht => parabola_short_lower hd hb he (parabola_nonnegative h hn) ht.1.le ht.2.le hε')
  rw [intervalIntegral.integral_const,smul_eq_mul,add_sub_cancel_left] at hlo
  unfold C at hlo
  convert hlo using 1
  ring

def markedSingleton (a b : ℝ) (g : ℝ → ℝ → ℝ) (y : ℝ) :=
  ∫ x in Ioo 0 b, Wpair a g (x,y)

theorem edgeIncome_markedSingleton {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1/6)
    {g : ℝ → ℝ → ℝ}
    (hg : IntegrableOn (fun z => g z.1 z.2/(z.1*z.2)) unitBox plane) :
    edgeIncome (markedSingleton a b g) = edgeMass a b g := by
  have hi := (Wpair_integrable ha hg).mono_set (window_unit hb)
  rw [IntegrableOn,plane,window,← Measure.prod_restrict] at hi
  unfold edgeIncome markedSingleton edgeMass plane window
  rw [← Measure.prod_restrict,integral_prod_symm _ hi]

theorem edgeIncome_le {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1/6)
    {c : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (hg : IntegrableOn (fun z => g z.1 z.2/(z.1*z.2)) unitBox plane)
    (hd : 0 < dMass a b c) (he : edgeMean a b c g ≤ 1/2+b) :
    edgeIncome (markedSingleton a b g) ≤ dMass a b c * b := by
  rw [edgeIncome_markedSingleton ha hb hg, mul_comm]
  exact (div_le_iff₀ hd).mp (le_of_add_le_add_left he)

#print axioms parabola_short_lower
#print axioms J_band_lower
#print axioms edgeIncome_markedSingleton
#print axioms edgeIncome_le
end GreavesQuadratic
