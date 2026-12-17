import GreavesPrimeSupply
import GreavesFactorList

namespace GreavesFinite

/-- Finite prime supply, before any choices are made.  The common pool can
be truncated to X * max 1 R. The last candidate list may depend on the row
and on every common-pool prefix selected for that row. -/
def TerminalSupply (xs : List α) (m : α → Nat) (X U R : Nat) : Prop :=
  ∃ (pool : List Nat) (cand : α → List Nat → List Nat),
    pool.Nodup ∧ (∀ p ∈ pool, IsPrime p ∧ X < p) ∧
    xs.length * max 1 R ≤ pool.length ∧
    (∀ i ∈ xs, ∀ pre : List Nat,
      pre.Nodup → pre.length = paddingPrefixLength R (distinctPrimeCount (m i)) →
      pre ⊆ pool →
      (cand i pre).Nodup ∧ pool.length + xs.length ≤ (cand i pre).length ∧
      ∀ p ∈ cand i pre, IsPrime p ∧ X < p ∧
        U < 2 * ((m i * natProduct pre) * p) ∧ ((m i * natProduct pre) * p) ≤ U)

end GreavesFinite
