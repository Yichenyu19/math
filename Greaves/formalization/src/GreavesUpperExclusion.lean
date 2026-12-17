import GreavesMarkRealBridge
import GreavesMarkedSpectrum

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget
open scoped Topology ENNReal
noncomputable section
namespace GreavesQuadratic

def marginWidth : ℝ := 1/10000

/-- The inputs retained by the new reduction. These are hypotheses, not
new axioms. The mark, quadratic tests, boundary and budget are not inputs. -/
structure UpperData (K : Kernel) : Prop where
  empty : K 0 Fin.elim0 = 1
  measurable : ∀ n, Measurable (K n)
  symm : ∀ n (e : Equiv.Perm (Fin n)) z, K n (z ∘ e) = K n z
  nonneg : boxNonneg K 2
  level : boxLevel K 2
  integrable : weightedBoxIntegrable K 2
  first : ∀ᵐ x ∂volume.restrict oneWindow, x ≤ kernelSingleton K x
  half : ignoreBigPair K
  vanishing : ∀ᵐ z ∂GreavesQuadratic.plane.restrict unitBox,
    z.1+z.2 < 1/2 → kernelPair K z.1 z.2 = 0
  odd : ∀ᵐ t ∂volume.restrict (Ioo (1:ℝ) 2), oddSlice (kernelTriple K) t

def spectralWindow (K : Kernel) (a b ε : ℝ) :=
  evenBandMass (band b ε) (ennKernel K) undampedWeight = (volume : Measure ℝ) (band b ε) ∧
  ∃ ea : ℝ → ℝ, IntegrableOn ea (band b ε) ∧
    (∀ᵐ t ∂volume.restrict (band b ε), 0 ≤ ea t) ∧
    evenBandMass (band b ε) (ennKernel K) (fun _ => dampedWeight a) =
      ENNReal.ofReal (∫ t in band b ε, ea t) ∧
    (∀ᵐ t ∂volume.restrict (band b ε), a * (1-ea t) ≤ 1+Real.exp (-a*(t-1)))

theorem UpperData.marked_mean {K : Kernel} (h : UpperData K) :
    ∀ᶠ a : ℝ in atTop, 0 < dMass a (width a) (kernelSingleton K) ∧
      edgeIncome (kernelSingleton (markedKernel K a (width a))) ≤
        dMass a (width a) (kernelSingleton K) * width a := by
  have hm := cardinal_kernel_mean h.empty h.measurable
    (fun n => (h.nonneg n).filter_mono (ae_mono (packetBox_mono (by norm_num) _)))
    (fun n => (h.level n).filter_mono (ae_mono (packetBox_mono (by norm_num) _)))
    (weighted_single h.integrable) (weighted_pair h.integrable) h.first h.vanishing h.odd
  filter_upwards [eventually_width,hm] with a ha hh
  rw [marked_one]
  exact ⟨hh.1,edgeIncome_le ha.1.le ha.2.2.1 (weighted_pair h.integrable) hh.1 hh.2.2⟩

theorem UpperData.scalar_budget {K : Kernel} (h : UpperData K) {a b ε : ℝ}
    (ha : 2 ≤ a) (hb : 0 < b) (hb' : b ≤ 1/6)
    (hε : 0 < ε) (hε' : ε ≤ 1/2)
    (hd : 0 < dMass a b (kernelSingleton K))
    (he : edgeIncome (kernelSingleton (markedKernel K a b)) ≤ dMass a b (kernelSingleton K) * b)
    (hs : spectralWindow K a b ε) :
    dMass a b (kernelSingleton K) * (1 - Real.exp (-a)) * Real.log (1+ε) +
      dMass a b (kernelSingleton K)*ε*((1/2-ε)^2/2 - 3*b/2)/162 ≤ ε+b+1/a := by
  have ha₀ : 0 ≤ a := by linarith
  have hb₂ : b ≤ 2 := by linarith
  have hε₁ : ε < 1 := by linarith
  obtain ⟨hE, ea, hi, hn, hEa, henv⟩ := hs
  have hmi := marked_integrable ha₀ hb₂ h.integrable
  have hmn := marked_nonneg ha₀ hb₂ h.nonneg
  have hml := marked_level ha₀ hb₂ h.integrable h.level
  have hmh := marked_half (a := a) hb₂ h.half
  have hD₁ := marked_depleted_one ha₀ hb₂ hε₁ h.integrable h.nonneg h.half
  have hD₃ := marked_depleted_ae ha₀ hb₂ h.integrable h.nonneg 3
  have hB := r36_marked_budget_from_spectrum ha hb₂ hε hε₁ (add_nonneg hε.le hb.le) hd.le
    (ennKernel K) (fun n => (h.measurable n).ennreal_ofReal)
    (fun n e z => congrArg ENNReal.ofReal (h.symm n e z)) ea hi hn hE hEa henv hD₁
    (markedKernel K a b 3) (hmi 3) (hmn 3) hD₃
  have h0 := marked_zero K a b
  have hL := slice_band_cost hml hmn hmi hmh hb.le hε.le hε'
    (h0.symm ▸ hd.le) (by rw [h0]; exact he)
  rw [h0] at hL
  simp only [keep,mul_one] at hB
  linarith only [hL,hB]

/-- Conditional exclusion of the critical kernel: no pre-assumed
absolute continuity, marked level, singular wall, mean or marked budget. -/
theorem impossible_upper_data {K : Kernel} (h : UpperData K)
    (hs : ∀ᶠ a : ℝ in atTop, spectralWindow K a (width a) marginWidth) :
    False := by
  apply GreavesR36Mark.incompatible_marked_budget
    (fun a => dMass a (width a) (kernelSingleton K)) (eventually_lower (weighted_single h.integrable) h.first)
  filter_upwards [hs,h.marked_mean,eventually_width,eventually_ge_atTop (2:ℝ)] with a hS hM hA ha
  exact h.scalar_budget ha hA.2.1 hA.2.2.1
    (by norm_num) (by norm_num) hM.1 hM.2 hS

#print axioms UpperData.marked_mean
#print axioms UpperData.scalar_budget
#print axioms impossible_upper_data
end GreavesQuadratic
