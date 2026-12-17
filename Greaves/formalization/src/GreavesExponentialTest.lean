import GreavesWindowAC
import GreavesPacketMobius
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! Exponentially weighted square tests without a three-coordinate law. -/
namespace GreavesSecondOrder
open Finset MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable def openWindowBase (b : ℝ) : Measure ℝ := volume.restrict (Ioo 0 b)

instance openWindowBase_finite (b : ℝ) : IsFiniteMeasure (openWindowBase b) := by
  refine ⟨?_⟩
  rw [openWindowBase, Measure.restrict_apply_univ, Real.volume_Ioo]
  exact ENNReal.ofReal_lt_top

noncomputable def windowExp (s u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-u*s))

private theorem windowExp_measurable (s : ℝ) : Measurable (windowExp s) := by
  unfold windowExp
  fun_prop

noncomputable def expWindowRaw (s b : ℝ) : Measure ℝ :=
  (openWindowBase b).withDensity (windowExp s)

noncomputable def expWindow (s b : ℝ) : Measure ℝ :=
  ((expWindowRaw s b) Set.univ)⁻¹ • expWindowRaw s b

private theorem expWindowRaw_le {s : ℝ} (hs : 0 < s) (b : ℝ) :
    expWindowRaw s b ≤ openWindowBase b := by
  unfold expWindowRaw
  calc
    _ ≤ (openWindowBase b).withDensity (fun _ => 1) := by
      apply withDensity_mono
      have h : ∀ᵐ u ∂openWindowBase b, u ∈ Ioo 0 b :=
        ae_restrict_mem measurableSet_Ioo
      filter_upwards [h] with u hu
      change ENNReal.ofReal (Real.exp (-u*s)) ≤ 1
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu.1.le) hs.le))
    _ = _ := by simp

private theorem expWindowRaw_mass_pos {b : ℝ} (hb : 0 < b) (s : ℝ) :
    0 < (expWindowRaw s b) Set.univ := by
  have hν : 0 < (openWindowBase b) Set.univ := by
    rw [openWindowBase, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_pos.mpr hb
  have hSupp : Function.support (windowExp s) = Set.univ := by
    ext u
    simp [windowExp, Real.exp_pos]
  rw [expWindowRaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_pos_iff_support (windowExp_measurable s), hSupp]
  exact hν

private theorem expWindowRaw_mass_ne_top {s : ℝ} (hs : 0 < s) (b : ℝ) :
    (expWindowRaw s b) Set.univ ≠ ∞ := by
  have h := Measure.le_iff'.mp (expWindowRaw_le hs b) Set.univ
  rw [openWindowBase, Measure.restrict_apply_univ, Real.volume_Ioo] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

theorem expWindow_probability {s b : ℝ} (hs : 0 < s) (hb : 0 < b) :
    IsProbabilityMeasure (expWindow s b) := by
  constructor
  rw [expWindow, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (expWindowRaw_mass_pos hb s).ne' (expWindowRaw_mass_ne_top hs b)

private theorem expWindow_dom {s : ℝ} (hs : 0 < s) (b : ℝ) :
    expWindow s b ≤ ((expWindowRaw s b) Set.univ)⁻¹ • openWindowBase b := by
  apply Measure.le_iff'.mpr
  intro S
  simp only [expWindow, Measure.smul_apply, smul_eq_mul]
  gcongr
  exact expWindowRaw_le hs b

private theorem pi_measure_mono {ι U : Type*} [Fintype ι] [MeasurableSpace U]
    {μ ν : Measure U} (h : μ ≤ ν) :
    Measure.pi (fun _ : ι => μ) ≤ Measure.pi (fun _ : ι => ν) := by
  have hO : MeasureTheory.OuterMeasure.pi (fun _ : ι => μ.toOuterMeasure) ≤
      MeasureTheory.OuterMeasure.pi (fun _ : ι => ν.toOuterMeasure) := by
    refine MeasureTheory.OuterMeasure.le_pi.mpr ?_
    intro S _
    exact (MeasureTheory.OuterMeasure.pi_pi_le _ S).trans
      (Finset.prod_le_prod fun i _ => Measure.le_iff'.mp h (S i))
  apply Measure.le_iff.mpr
  intro S hS
  simp only [Measure.pi, toMeasure_apply _ _ hS]
  exact hO S

private theorem pi_same_smul {U : Type*} [MeasurableSpace U] (ν : Measure U)
    [IsFiniteMeasure ν] (k : ℝ≥0∞) (hk : k ≠ ∞) (n : Nat) :
    Measure.pi (fun _ : Fin n => k • ν) = k^n • Measure.pi (fun _ : Fin n => ν) := by
  let hfin := ν.smul_finite hk
  apply Measure.pi_eq
  intro S _
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem iid_expWindow_absolutelyContinuous_restrict {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    (n : Nat) : iidLaw (expWindow s b) n ≪ Measure.pi (fun _ : Fin n => openWindowBase b) := by
  let k : ℝ≥0∞ := ((expWindowRaw s b) Set.univ)⁻¹
  have hk : k ≠ ∞ := ENNReal.inv_ne_top.mpr (expWindowRaw_mass_pos hb s).ne'
  have hdom := pi_measure_mono (ι := Fin n) (expWindow_dom hs b)
  rw [pi_same_smul (openWindowBase b) k hk n] at hdom
  exact Measure.absolutelyContinuous_of_le_smul hdom

theorem iid_expWindow_absolutelyContinuous {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    (n : Nat) : iidLaw (expWindow s b) n ≪ Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) :=
  (iid_expWindow_absolutelyContinuous_restrict hs hb n).trans
    (pi_measure_mono (ι := Fin n) (Measure.restrict_le_self :
      openWindowBase b ≤ (volume : Measure ℝ))).absolutelyContinuous

private theorem expWindow_joint_formula (s b : ℝ) (hs : 0 < s) (hb : 0 < b) :
    (expWindow s b).prod (expWindow s b) =
      (((expWindowRaw s b) Set.univ)⁻¹ * ((expWindowRaw s b) Set.univ)⁻¹) •
        ((openWindowBase b).prod (openWindowBase b)).withDensity
          (fun z => ENNReal.ofReal (Real.exp (-(z.1+z.2)*s))) := by
  have hRaw : IsFiniteMeasure ((openWindowBase b).withDensity (windowExp s)) :=
    ⟨lt_top_iff_ne_top.mpr (expWindowRaw_mass_ne_top hs b)⟩
  have hScaled : IsFiniteMeasure (((expWindowRaw s b) Set.univ)⁻¹ •
      (openWindowBase b).withDensity (windowExp s)) :=
    ((openWindowBase b).withDensity (windowExp s)).smul_finite
      (ENNReal.inv_ne_top.mpr (expWindowRaw_mass_pos hb s).ne')
  unfold expWindow expWindowRaw
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    prod_withDensity (windowExp_measurable s) (windowExp_measurable s)]
  congr 2 with z
  unfold windowExp
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

private theorem window_integrable_comps (b : ℝ) {c : ℝ → ℝ}
    (hc : Integrable c (openWindowBase b)) :
    Integrable (fun z : ℝ × ℝ => c z.1) ((openWindowBase b).prod (openWindowBase b)) ∧
    Integrable (fun z : ℝ × ℝ => c z.2) ((openWindowBase b).prod (openWindowBase b)) := by
  let ν := openWindowBase b
  have h₁ : Integrable c ((ν.prod ν).map Prod.fst) := by
    rw [Measure.map_fst_prod]
    exact hc.smul_measure (measure_ne_top ν _)
  have h₂ : Integrable c ((ν.prod ν).map Prod.snd) := by
    rw [Measure.map_snd_prod]
    exact hc.smul_measure (measure_ne_top ν _)
  exact ⟨(integrable_map_measure h₁.aestronglyMeasurable measurable_fst.aemeasurable).mp h₁,
    (integrable_map_measure h₂.aestronglyMeasurable measurable_snd.aemeasurable).mp h₂⟩

/-- The exponentially weighted real test from the unweighted local
integrability and the Lebesgue-a.e. level-one packet hypotheses. -/
theorem exponential_square_test_nonnegative_on_box {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hb₆ : b ≤ 1/6) (c : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (C : (n : Nat) → (Fin n → ℝ) → Finset (Fin n) → ℝ)
    (hc : Integrable (fun u => c (1/2-u)) (openWindowBase b))
    (hg : Integrable (fun z => g (1/2-z.1) (1/2-z.2))
      ((openWindowBase b).prod (openWindowBase b)))
    (hLeb : ∀ n, ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => openWindowBase b),
      C n ω ∅ = 1 ∧ 0 ≤ C n ω univ ∧
      (∀ S : Finset (Fin n), 1 < ∑ i ∈ S, (1/2-ω i) → packetMobius (C n ω) S = 0) ∧
      (∀ i, C n ω {i} = c (1/2-ω i)) ∧
      (∀ i j, i < j → C n ω {i,j} = g (1/2-ω i) (1/2-ω j))) :
    0 ≤ ∫ z, Real.exp (-(z.1+z.2)*s) *
      (g (1/2-z.1) (1/2-z.2)-c (1/2-z.1)-c (1/2-z.2)+1) ∂
      ((openWindowBase b).prod (openWindowBase b)) := by
  let ν := openWindowBase b
  let μ := expWindow s b
  let k : ℝ≥0∞ := ((expWindowRaw s b) Set.univ)⁻¹
  let L : ℝ × ℝ → ℝ := fun z => g (1/2-z.1) (1/2-z.2)-c (1/2-z.1)-c (1/2-z.2)+1
  let f : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.exp (-(z.1+z.2)*s))
  let hProb := expWindow_probability hs hb
  have hk : k ≠ ∞ := ENNReal.inv_ne_top.mpr (expWindowRaw_mass_pos hb s).ne'
  have hk0 : k ≠ 0 := ENNReal.inv_ne_zero.mpr (expWindowRaw_mass_ne_top hs b)
  have hμ : μ ≤ k • ν := expWindow_dom hs b
  have hfin := ν.smul_finite hk
  have hProd : μ.prod μ ≤ (k*k) • ν.prod ν := by
    have hh := Measure.prod_mono hμ hμ
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hh
    exact hh
  have hSup : ∀ᵐ u ∂μ, 0 < u ∧ u < b :=
    (Measure.absolutelyContinuous_of_le_smul hμ).ae_le (ae_restrict_mem measurableSet_Ioo)
  have hA : Integrable (fun u => c (1/2-u)-1) μ :=
    ((hc.sub (integrable_const 1)).smul_measure hk).mono_measure hμ
  obtain ⟨hc₁,hc₂⟩ := window_integrable_comps b hc
  have hL : Integrable L (ν.prod ν) := ((hg.sub hc₁).sub hc₂).add (integrable_const 1)
  have hB : Integrable L (μ.prod μ) :=
    (hL.smul_measure (ENNReal.mul_ne_top hk hk)).mono_measure hProd
  have hGood : ∀ n, ∀ᵐ ω ∂iidLaw μ n, C n ω ∅ = 1 ∧ 0 ≤ C n ω univ ∧
      (∀ S : Finset (Fin n), C n ω S = ∑ V ∈ S.powerset, packetMobius (C n ω) V) ∧
      (∀ S : Finset (Fin n), 1 < ∑ i ∈ S, (1/2-ω i) → packetMobius (C n ω) S = 0) ∧
      (∀ i, C n ω {i} = c (1/2-ω i)) ∧
      (∀ i j, i < j → C n ω {i,j} = g (1/2-ω i) (1/2-ω j)) := by
    intro n
    filter_upwards [(iid_expWindow_absolutelyContinuous_restrict hs hb n).ae_le (hLeb n)] with ω h
    exact ⟨h.1,h.2.1,packetMobius_inversion (C n ω),h.2.2.1,h.2.2.2⟩
  have hNonneg := (half_window_iid_polynomial μ b hb₆ hSup c g C
    (fun n ω => packetMobius (C n ω)) hA hB hGood).2
  change 0 ≤ ∫ z, L z ∂μ.prod μ at hNonneg
  have hP : μ.prod μ = (k*k) • (ν.prod ν).withDensity f := expWindow_joint_formula s b hs hb
  have hf : Measurable f := by
    unfold f
    fun_prop
  rw [hP, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul hf
    (by exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at hNonneg
  simp only [f, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul] at hNonneg
  have hp : 0 < (k*k).toReal := ENNReal.toReal_pos (mul_ne_zero hk0 hk0) (ENNReal.mul_ne_top hk hk)
  exact nonneg_of_mul_nonneg_right hNonneg hp

/-- Version taking the almost-everywhere hypotheses on the entire
Lebesgue product space. The boxed version above is strictly more local. -/
theorem exponential_square_test_nonnegative {s b : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hb₆ : b ≤ 1/6) (c : ℝ → ℝ) (g : ℝ → ℝ → ℝ)
    (C : (n : Nat) → (Fin n → ℝ) → Finset (Fin n) → ℝ)
    (hc : Integrable (fun u => c (1/2-u)) (openWindowBase b))
    (hg : Integrable (fun z => g (1/2-z.1) (1/2-z.2))
      ((openWindowBase b).prod (openWindowBase b)))
    (hLeb : ∀ n, ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)),
      C n ω ∅ = 1 ∧ 0 ≤ C n ω univ ∧
      (∀ S : Finset (Fin n), 1 < ∑ i ∈ S, (1/2-ω i) → packetMobius (C n ω) S = 0) ∧
      (∀ i, C n ω {i} = c (1/2-ω i)) ∧
      (∀ i j, i < j → C n ω {i,j} = g (1/2-ω i) (1/2-ω j))) :
    0 ≤ ∫ z, Real.exp (-(z.1+z.2)*s) *
      (g (1/2-z.1) (1/2-z.2)-c (1/2-z.1)-c (1/2-z.2)+1) ∂
      ((openWindowBase b).prod (openWindowBase b)) := by
  apply exponential_square_test_nonnegative_on_box hs hb hb₆ c g C hc hg
  intro n
  have hVol : Measure.pi (fun _ : Fin n => openWindowBase b) ≤
      Measure.pi (fun _ : Fin n => (volume : Measure ℝ)) :=
    pi_measure_mono (ι := Fin n) (Measure.restrict_le_self :
      openWindowBase b ≤ (volume : Measure ℝ))
  exact (hVol.absolutelyContinuous.ae_le (hLeb n))

#print axioms openWindowBase_finite
#print axioms windowExp_measurable
#print axioms expWindowRaw_le
#print axioms expWindowRaw_mass_pos
#print axioms expWindowRaw_mass_ne_top
#print axioms expWindow_probability
#print axioms expWindow_dom
#print axioms pi_measure_mono
#print axioms pi_same_smul
#print axioms iid_expWindow_absolutelyContinuous_restrict
#print axioms iid_expWindow_absolutelyContinuous
#print axioms expWindow_joint_formula
#print axioms window_integrable_comps
#print axioms exponential_square_test_nonnegative_on_box
#print axioms exponential_square_test_nonnegative
end GreavesSecondOrder

#print axioms GreavesSecondOrder.windowExp_measurable

#print axioms GreavesSecondOrder.expWindowRaw_le

#print axioms GreavesSecondOrder.expWindowRaw_mass_pos

#print axioms GreavesSecondOrder.expWindowRaw_mass_ne_top

#print axioms GreavesSecondOrder.expWindow_dom

#print axioms GreavesSecondOrder.pi_measure_mono

#print axioms GreavesSecondOrder.pi_same_smul

#print axioms GreavesSecondOrder.expWindow_joint_formula

#print axioms GreavesSecondOrder.window_integrable_comps
