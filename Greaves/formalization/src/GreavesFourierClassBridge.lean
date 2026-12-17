import GreavesClassSupport
import GreavesFourierBoundary

/-! The concrete class tests and the Fourier theorem use exactly the
same polynomial coefficients and the same quotient interval. -/
noncomputable section
namespace GreavesFinite
open Finset
open scoped BigOperators

theorem fourierTest_eq_divisorTest (cfs : TestCoeffs) (M v : ℕ)
    (hS : cfs.support ⊆ Icc 1 M) :
    shortFourierTestValue (fun i => (cfs i : ℂ)) M v = (divisorTest cfs v : ℂ) := by
  classical
  unfold shortFourierTestValue divisorTest weightEval Finsupp.sum
  rw [Complex.ofReal_sum,← sum_subset hS]
  · apply sum_congr rfl
    intro r hr
    by_cases h : r ∣ v <;> simp [h]
  · intro r hr hn
    by_cases h : r ∣ v <;> simp [h,Finsupp.notMem_support_iff.mp hn]

theorem fourierMean_eq_testMean (cfs : TestCoeffs) (M : ℕ)
    (hS : cfs.support ⊆ Icc 1 M) :
    shortFourierZeroMode (fun i => (cfs i : ℂ)) M = (testMean cfs : ℂ) := by
  classical
  unfold shortFourierZeroMode testMean weightEval Finsupp.sum
  rw [Complex.ofReal_sum, ← sum_subset hS]
  · apply sum_congr rfl
    intro r hr
    simp [div_eq_mul_inv]
  · intro r hr hn
    simp [Finsupp.notMem_support_iff.mp hn]

theorem actualQuotient_eq_actualTestErr (cfs : TestCoeffs) (M X u d Y : ℕ)
    (hS : cfs.support ⊆ Icc 1 M) :
    actualQuotientTest
      (shortFourierTestValue (fun i => (cfs i : ℂ)) M)
      (shortFourierZeroMode (fun i => (cfs i : ℂ)) M) X (u*d) Y =
      (actualTestErr X u d cfs Y : ℂ) := by
  simp [actualQuotientTest,actualTestErr,stepScale,quotientInterval,
    fourierTest_eq_divisorTest cfs M _ hS,fourierMean_eq_testMean cfs M hS]

end GreavesFinite
#print axioms GreavesFinite.actualQuotient_eq_actualTestErr
