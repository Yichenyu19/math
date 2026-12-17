import GreavesR36PreSampling
import GreavesV2GuardSchedule
import GreavesV2Padding

open Filter GreavesFinite
open scoped BigOperators

namespace GreavesV2

/-- The finite probability law needed by the R36 realization. Only atoms
    of strictly positive mass must satisfy the support constraints. -/
structure FiniteR36Law (D : ℕ) (B δ c : ℝ) {Ω : Type} [Fintype Ω]
    (q : Ω → ℝ) (a : Ω → ℕ) : Prop where
  nonneg : ∀ w, 0 ≤ q w
  mass : ∑ w, q w = 1
  short : ∀ d : ℕ, 0 < d → d ≤ D →
    (∑ w ∈ (Finset.univ : Finset Ω).filter (fun w => d ∣ a w), q w) = 1 / (d : ℝ)
  guard : ∀ l u v, GreavesSampling.GoodGuard D (guardScale D) l u v →
    c / ((l*u*v : ℕ) : ℝ) / (Real.log (D : ℝ))^2 ≤
      ∑ w ∈ (Finset.univ : Finset Ω).filter (fun w => a w = l*u*v), q w
  support : ∀ w, 0 < q w → 0 < a w ∧ (a w : ℝ) ≤ (D : ℝ)^B ∧
    1 + δ < (distinctPrimeCount (a w) : ℝ) - baseHeight D (a w) ∧
    ∀ p : ℕ, p.Prime → p ∣ a w → p ≤ D

def EventuallyFiniteR36Law : Prop :=
  ∃ B δ c : ℝ, 0 < δ ∧ δ < 1/20 ∧ 0 < c ∧
    ∀ᶠ D : ℕ in atTop,
      ∃ (Ω : Type) (_ : Fintype Ω) (q : Ω → ℝ) (a : Ω → ℕ),
        FiniteR36Law D B δ c q a

end GreavesV2
