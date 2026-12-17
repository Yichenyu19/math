import GreavesTailRenewal
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

open Filter MeasureTheory Set
open scoped Topology ENNReal BigOperators
noncomputable section
namespace GreavesSupport

def sumDiffProfile (a A B : ℝ) (t : ℝ) : ℝ := (A+B*Real.exp (-a*t))/2

lemma measure_profile_nonneg_and_identify (μ : Measure ℝ)
    (b R : ℝ) (hf : ∀ I, MeasurableSet I → I ⊆ Ioc b R → μ I ≠ ∞)
    (f : ℝ → ℝ) (hcont : Continuous f)
    (h : ∀ I, MeasurableSet I → I ⊆ Ioc b R → μ.real I = ∫ t in I, f t) :
    (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc b R), 0 ≤ f t) ∧
      ∀ I, MeasurableSet I → I ⊆ Ioc b R → μ I = ∫⁻ t in I, ENNReal.ofReal (f t) := by
  have hint : IntegrableOn f (Ioc b R) := hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hnn : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc b R), 0 ≤ f t :=
    ae_nonneg_restrict_of_forall_setIntegral_nonneg_inter hint fun J hJ _ => by
      rw [← h _ (hJ.inter measurableSet_Ioc) inter_subset_right]
      exact ENNReal.toReal_nonneg
  refine ⟨hnn, ?_⟩
  intro I hI hs
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.mono_set hs)
    (ae_restrict_of_ae_restrict_of_subset hs hnn), ← h I hI hs, measureReal_def,
    ENNReal.ofReal_toReal (hf I hI hs)]

lemma integral_sumDiffProfile (a A B b R : ℝ) (I : Set ℝ) (hs : I ⊆ Ioc b R) :
    (∫ t in I, sumDiffProfile a A B t) =
      (A * (volume : Measure ℝ).real I + B * (∫ t in I, Real.exp (-a*t))) / 2 := by
  have hc : Continuous (fun t : ℝ => Real.exp (-a*t)) := by fun_prop
  have he : IntegrableOn (fun t : ℝ => Real.exp (-a*t)) I :=
    hc.integrableOn_Icc.mono_set (fun x hx => Ioc_subset_Icc_self (hs hx))
  have hA : IntegrableOn (fun _ : ℝ => A) I := integrableOn_const
    ((measure_mono hs).trans_lt (by simp [Real.volume_Ioc])).ne
  unfold sumDiffProfile
  rw [integral_div, integral_add hA (he.const_mul B), setIntegral_const, smul_eq_mul, mul_comm _ A,
    integral_const_mul]

/-- Produces genuine nonnegative density representatives for E and O
on a general bounded high window. The preceding renewal support equalities
are the only nontrivial analytic inputs. -/
theorem nonnegative_spectra_from_renewals
    (E O : Measure ℝ) [SFinite E] [SFinite O] (a b R : ℝ) (ha : 0 ≤ a)
    (hEpos : ∀ᵐ t ∂E, 0 ≤ t) (hOpos : ∀ᵐ t ∂O, 0 ≤ t)
    (hEfin : locallyFiniteBelow E R) (hOfin : locallyFiniteBelow O R)
    (hPlus : ((E+O) ∗ expSeedTail a a).restrict (Ioc b R) = (E+O).restrict (Ioc b R))
    (hMinus : (E + E ∗ expSeedTail a 0).restrict (Ioc b R) =
      (O + O ∗ expSeedTail a 0).restrict (Ioc b R)) :
    let A := plusTailCoeff (E+O) a b
    let B := minusTailCoeff E O a b
    (∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc b R),
      0 ≤ sumDiffProfile a A B t ∧ 0 ≤ sumDiffProfile a A (-B) t) ∧
    (∀ I, MeasurableSet I → I ⊆ Ioc b R → E I = ∫⁻ t in I, ENNReal.ofReal (sumDiffProfile a A B t)) ∧
    (∀ I, MeasurableSet I → I ⊆ Ioc b R → O I = ∫⁻ t in I, ENNReal.ofReal (sumDiffProfile a A (-B) t)) := by
  let A := plusTailCoeff (E+O) a b
  let B := minusTailCoeff E O a b
  have hPos : ∀ᵐ t ∂E+O, 0 ≤ t := ae_add_measure_iff.mpr ⟨hEpos,hOpos⟩
  have hFin : locallyFiniteBelow (E+O) R := localBelow_add hEfin hOfin
  have hPlusI (I : Set ℝ) (hI : MeasurableSet I) (hs : I ⊆ Ioc b R) :
      E.real I + O.real I = A * (volume : Measure ℝ).real I := by
    have h := plus_tail_from_renewal (E+O) a b R ha hPos hFin hPlus I hI hs
    simpa only [A, measureReal_def, Measure.add_apply,
      ENNReal.toReal_add (localBelow_on hEfin (fun _ ht => (hs ht).2))
        (localBelow_on hOfin (fun _ ht => (hs ht).2))] using h
  have hMinusI (I : Set ℝ) (hI : MeasurableSet I) (hs : I ⊆ Ioc b R) :
      E.real I - O.real I = B * ∫ t in I, Real.exp (-a*t) :=
    minus_tail_from_renewal E O a b R ha hEpos hOpos hEfin hOfin hMinus I hI hs
  have hEI (I : Set ℝ) (hI : MeasurableSet I) (hs : I ⊆ Ioc b R) :
      E.real I = ∫ t in I, sumDiffProfile a A B t := by
    rw [integral_sumDiffProfile a A B b R I hs, ← hPlusI I hI hs, ← hMinusI I hI hs]
    ring
  have hOI (I : Set ℝ) (hI : MeasurableSet I) (hs : I ⊆ Ioc b R) :
      O.real I = ∫ t in I, sumDiffProfile a A (-B) t := by
    rw [integral_sumDiffProfile a A (-B) b R I hs, ← hPlusI I hI hs, neg_mul, ← hMinusI I hI hs]
    ring
  have hEr := measure_profile_nonneg_and_identify E b R
    (fun I _ hs => localBelow_on hEfin (fun _ ht => (hs ht).2))
    (sumDiffProfile a A B) (by unfold sumDiffProfile; fun_prop) hEI
  have hOr := measure_profile_nonneg_and_identify O b R
    (fun I _ hs => localBelow_on hOfin (fun _ ht => (hs ht).2))
    (sumDiffProfile a A (-B)) (by unfold sumDiffProfile; fun_prop) hOI
  exact ⟨hEr.1.and hOr.1,hEr.2,hOr.2⟩

#print axioms measure_profile_nonneg_and_identify
#print axioms nonnegative_spectra_from_renewals

end GreavesSupport
