import GreavesOddSpectrum
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Exp

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators
noncomputable section
namespace GreavesMarkedBudget

theorem dampedWeight_mono_positive {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i, 0 ≤ z i) :
    Monotone (fun a : ℕ => dampedWeight (a : ℝ) z) := by
  intro a b hab
  unfold dampedWeight
  apply ENNReal.ofReal_le_ofReal
  apply Finset.prod_le_prod₀ (fun i _ => keep_nonneg (Nat.cast_nonneg a) (hz i))
  intro i _
  unfold keep
  apply sub_le_sub_left
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr hab)) (hz i))

theorem keep_tendsto_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun a : ℕ => keep (a : ℝ) x) atTop (𝓝 1) := by
  have he : Tendsto (fun a : ℕ => Real.exp (-(a : ℝ)*x)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp
      ((tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hx)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ)))).congr
        (fun a => congrArg Real.exp (by change -x * (a : ℝ) = -(a : ℝ)*x; ring))
  simpa only [keep, sub_zero] using he.const_sub (1 : ℝ)

theorem dampedWeight_tendsto_one_positive {n : ℕ} {z : Fin n → ℝ} (hz : ∀ i, 0 < z i) :
    Tendsto (fun a : ℕ => dampedWeight (a : ℝ) z) atTop (𝓝 1) := by
  have hprod := tendsto_finsetProd (s := (Finset.univ : Finset (Fin n)))
    (fun i _ => keep_tendsto_one (hz i))
  have hp : Tendsto (fun a : ℕ => ∏ i, keep (a : ℝ) (z i)) atTop (𝓝 (1 : ℝ)) := by
    simpa using hprod
  simpa [dampedWeight, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto (1 : ℝ)).comp hp

theorem bandOrder_damped_mono (I : Set ℝ) (n : ℕ) (C : (Fin n → ℝ) → ℝ≥0∞) :
    Monotone (fun a : ℕ => bandOrder I n C (dampedWeight (a : ℝ))) := by
  intro a b hab
  unfold bandOrder
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [positiveBox_ae n] with z hz
  exact mul_le_mul_right (dampedWeight_mono_positive (fun i => (hz i).le) hab) _

theorem bandOrder_damped_tendsto (I : Set ℝ) (hI : MeasurableSet I)
    (n : ℕ) (C : (Fin n → ℝ) → ℝ≥0∞) (hC : Measurable C) :
    Tendsto (fun a : ℕ => bandOrder I n C (dampedWeight (a : ℝ))) atTop
      (𝓝 (bandOrder I n C (undampedWeight n))) := by
  let G (z : Fin n → ℝ) : ℝ≥0∞ :=
    I.indicator (fun _ => (1:ℝ≥0∞)) (total z) * (C z * ∏ i, ENNReal.ofReal (z i)⁻¹)
  let F (a : ℕ) (z : Fin n → ℝ) : ℝ≥0∞ := G z * dampedWeight (a : ℝ) z
  have hFm (a : ℕ) : AEMeasurable (F a) (positiveBox n) :=
    (measurable_bandOrderIntegrand hI hC (by unfold dampedWeight keep; fun_prop)).aemeasurable
  have hmono : ∀ᵐ z ∂positiveBox n, Monotone fun a => F a z := by
    filter_upwards [positiveBox_ae n] with z hz
    intro a b hab
    exact mul_le_mul_right (dampedWeight_mono_positive (fun i => (hz i).le) hab) _
  have hpt : ∀ᵐ z ∂positiveBox n, Tendsto (fun a => F a z) atTop (𝓝 (G z)) := by
    filter_upwards [positiveBox_ae n] with z hz
    simpa [F, Function.comp_def] using
      (ENNReal.continuousAt_const_mul (a := G z) (b := 1) (Or.inr one_ne_zero)).tendsto.comp
        (dampedWeight_tendsto_one_positive hz)
  have hlim := lintegral_tendsto_of_tendsto_of_monotone hFm hmono hpt
  have hscale := (ENNReal.continuousAt_const_mul (a := (↑n.factorial : ℝ≥0∞)⁻¹)
    (b := ∫⁻ z, G z ∂positiveBox n) (Or.inl (by simp [Nat.factorial_ne_zero]))).tendsto.comp hlim
  simpa only [bandOrder, F, G, undampedWeight, mul_one, Function.comp_def] using hscale

def parityBandMass (parity : ℕ) (I : Set ℝ) (C W : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) :=
  ∑' n, if n % 2 = parity then bandOrder I n (C n) (W n) else 0

/-- Actual monotone convergence for the full even/odd spectrum, including the
infinite cardinality sum; no domination of signed radial measures is assumed. -/
theorem parityBandMass_damped_tendsto (parity : ℕ) (I : Set ℝ) (hI : MeasurableSet I)
    (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) (hC : ∀ n, Measurable (C n)) :
    Tendsto (fun a : ℕ => parityBandMass parity I C (fun _ => dampedWeight (a : ℝ))) atTop
      (𝓝 (parityBandMass parity I C undampedWeight)) := by
  let F (a n : ℕ) : ℝ≥0∞ :=
    if n % 2 = parity then bandOrder I n (C n) (dampedWeight (a : ℝ)) else 0
  let G (n : ℕ) : ℝ≥0∞ :=
    if n % 2 = parity then bandOrder I n (C n) (undampedWeight n) else 0
  have hmono : ∀ᵐ n ∂(Measure.count : Measure ℕ), Monotone fun a => F a n := by
    filter_upwards with n
    unfold F
    split_ifs
    · exact bandOrder_damped_mono I n (C n)
    · exact monotone_const
  have ht : ∀ᵐ n ∂(Measure.count : Measure ℕ), Tendsto (fun a => F a n) atTop (𝓝 (G n)) := by
    filter_upwards with n
    unfold F G
    split_ifs
    · exact bandOrder_damped_tendsto I hI n (C n) (hC n)
    · exact tendsto_const_nhds
  have h := lintegral_tendsto_of_tendsto_of_monotone
    (μ := (Measure.count : Measure ℕ)) (fun a => (measurable_of_countable (F a)).aemeasurable) hmono ht
  simpa only [lintegral_count, F, G, parityBandMass] using h

theorem evenBandMass_damped_tendsto (I : Set ℝ) (hI : MeasurableSet I)
    (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) (hC : ∀ n, Measurable (C n)) :
    Tendsto (fun a : ℕ => evenBandMass I C (fun _ => dampedWeight (a : ℝ))) atTop
      (𝓝 (evenBandMass I C undampedWeight)) :=
  parityBandMass_damped_tendsto 0 I hI C hC

theorem oddBandMass_damped_tendsto (I : Set ℝ) (hI : MeasurableSet I)
    (C : (n : ℕ) → (Fin n → ℝ) → ℝ≥0∞) (hC : ∀ n, Measurable (C n)) :
    Tendsto (fun a : ℕ => oddBandMass I C (fun _ => dampedWeight (a : ℝ))) atTop
      (𝓝 (oddBandMass I C undampedWeight)) :=
  parityBandMass_damped_tendsto 1 I hI C hC

#print axioms bandOrder_damped_tendsto
#print axioms evenBandMass_damped_tendsto
#print axioms oddBandMass_damped_tendsto

end GreavesMarkedBudget
