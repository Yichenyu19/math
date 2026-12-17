import GreavesRelaxedUpper
import GreavesOddRightLoss
import GreavesOddCubic

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

structure KernelCore (K : Kernel) : Prop where
  empty : K 0 Fin.elim0 = 1
  measurable : ∀ n, Measurable (K n)
  symm : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z
  nonneg : boxNonneg K 2
  level : boxLevel K 2
  integrable : weightedBoxIntegrable K 2
  first : ∀ᵐ x ∂volume.restrict oneWindow, slope*x ≤ kernelSingleton K x

def evenTailUnit (K : Kernel) :=
  ∀ I, MeasurableSet I → I ⊆ oddWindow →
    evenBandMass I (ennKernel K) undampedWeight = (volume : Measure ℝ) I

def oddTailUnit (K : Kernel) :=
  ∀ I, MeasurableSet I → I ⊆ oddWindow →
    oddBandMass I (ennKernel K) undampedWeight = (volume : Measure ℝ) I

def evenExp (a A B t : ℝ) := (A + B*Real.exp (-a*(t-1)))/2
def oddExp (a A B t : ℝ) := (A - B*Real.exp (-a*(t-1)))/2

def dampedTails (K : Kernel) (a : ℝ) :=
  ∃ A B : ℝ, (∀ᵐ t ∂oddMeasure, 0 ≤ evenExp a A B t ∧ 0 ≤ oddExp a A B t) ∧
    (∀ I, MeasurableSet I → I ⊆ oddWindow →
      evenBandMass I (ennKernel K) (fun _ => dampedWeight a) =
        ∫⁻ t in I, ENNReal.ofReal (evenExp a A B t)) ∧
    (∀ I, MeasurableSet I → I ⊆ oddWindow →
      oddBandMass I (ennKernel K) (fun _ => dampedWeight a) =
        ∫⁻ t in I, ENNReal.ofReal (oddExp a A B t))

theorem KernelCore.toRelaxedUpper {K : Kernel} (h : KernelCore K) (ho : oddTailUnit K)
    (hhalf : ignoreBigPair K)
    (hzero : ∀ᵐ z ∂GreavesQuadratic.plane.restrict unitBox,
      z.1+z.2 < 1/2 → kernelPair K z.1 z.2 = 0) : RelaxedUpper K :=
  ⟨h.empty,h.measurable,h.symm,h.nonneg,h.level,h.integrable,h.first,hhalf,hzero,
    oddSlice_ae_from_odd_spectrum h.empty h.level h.symm h.integrable h.nonneg ho⟩

theorem window_from_ordinary_spectra {K : Kernel} {a b ε : ℝ} (ha : 0 ≤ a) (hb : ε+b ≤ 1)
    (h : KernelCore K) (hE : evenTailUnit K) (hO : oddTailUnit K) (ht : dampedTails K a) :
    spectralWindow K a b ε := by
  obtain ⟨A,B,hn,he,ho⟩ := ht
  have hs : band b ε ⊆ oddWindow := Ioo_subset_Ioo_right (by linarith)
  have hnn : ∀ᵐ t ∂volume.restrict (band b ε), 0 ≤ evenExp a A B t :=
    ae_restrict_of_ae_restrict_of_subset hs (hn.mono (fun _ ht => ht.1))
  have hc : Continuous (evenExp a A B) := by unfold evenExp; fun_prop
  have hi : IntegrableOn (evenExp a A B) (band b ε) :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ht' : ∀ᵐ t ∂oddMeasure, evenExp a A B t + oddExp a A B t = A ∧
      evenExp a A B t - oddExp a A B t = B*Real.exp (-a*(t-1)) := by
    filter_upwards with t
    unfold evenExp oddExp
    constructor <;> ring
  refine ⟨hE _ measurableSet_Ioo hs,evenExp a A B,hi,hnn,?_,?_⟩
  · exact (he (band b ε) measurableSet_Ioo hs).trans (ofReal_integral_eq_lintegral_ofReal hi.integrable hnn).symm
  · exact loss_envelope_on_small_band_from_odd_spectrum ha hb h.empty h.level
      (by unfold oddExp; fun_prop) (hn.mono (fun _ hx => hx.2)) hO ho ht'

theorem impossible_regular_spectra {K : Kernel}
    (h : KernelCore K) (hE : evenTailUnit K) (hO : oddTailUnit K)
    (hd : ∀ᶠ a : ℝ in atTop, dampedTails K a)
    (hhalf : ignoreBigPair K)
    (hzero : ∀ᵐ z ∂GreavesQuadratic.plane.restrict unitBox,
      z.1+z.2 < 1/2 → kernelPair K z.1 z.2 = 0) : False := by
  apply impossible_relaxed_upper (h.toRelaxedUpper hO hhalf hzero)
  filter_upwards [hd,eventually_width] with a ht ha
  exact window_from_ordinary_spectra ha.1.le
    (by unfold marginWidth; linarith [ha.2.2.1]) h hE hO ht

#print axioms KernelCore.toRelaxedUpper
#print axioms window_from_ordinary_spectra
#print axioms impossible_regular_spectra
end GreavesQuadratic
