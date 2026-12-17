import GreavesFinite

namespace GreavesFinite

/-- A finite, fully quantified version of the output. Use U = floor of the
real upper endpoint, T = floor of the real repair threshold, and N = the
total number of repair labels. The analytic choice of the parameters is
not part of this structure. -/
structure FiniteR37Data (ys : List Nat) (Y X T U R C N : Nat) : Prop where
  nodup : ys.Nodup
  card : ys.length = X
  rows : ∀ n ∈ ys, U < 2*n ∧ n ≤ U ∧ ManyPrimeFactors R n ∧
    ∀ p k : Nat, IsPrime p → 2 ≤ k → p^k ∣ n → p^k ≤ X
  discrepancy_all : ∀ d : Nat, 0 < d → discrepancy X d (divisorCount ys id d) C
  short : ∃ e : Nat → Nat, (∀ d : Nat, 0 < d → d ≤ X → e d ≤ 1 ∧ (d ≤ T → e d = 0) ∧
    divisorCount ys id d = (Y+X)/d - Y/d + e d) ∧
    ∃ ms : List Nat, ms.Nodup ∧ ms.length ≤ N * (X/(T+1)) ∧
      ∀ d : Nat, d ∈ ms ↔ 0 < d ∧ d ≤ X ∧ e d ≠ 0

end GreavesFinite
