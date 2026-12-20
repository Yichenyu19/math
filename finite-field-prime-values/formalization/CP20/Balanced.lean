import CP20.Spectrum
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Frobenius component counts and the two trace estimates

This file verifies the finite implication at the end of Proposition 3.1
with its spectral hypotheses visible. No cohomological theorem is
postulated. The hypotheses on a class of polynomials remain to be derived.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Divisor

/-- Divisibility obstruction on degrees of the distinct prime factors.
No geometric hypotheses, just the stated condition on Y. -/
theorem B_vanish_of_degrees {K : Type} [Field K] {Y : K[X]} (hY : Y.Monic) {δ j : ℕ}
    (h : ∀ P ∈ primes Y, δ ∣ P.natDegree) (hj : ¬δ ∣ j) : B Y j = 0 := by
  rw [B_eq hY]
  refine Finset.sum_eq_zero fun S hs => ?_
  obtain ⟨hS,he⟩ := Finset.mem_filter.mp hs
  exact (hj (he ▸ Finset.dvd_sum (fun P hp => h P (Finset.mem_powerset.mp hS hp)))).elim

end CP20.Divisor
namespace CP20.Trace
open Divisor
variable {δ : ℕ} [NeZero δ]

/-- Frobenius increments the geometric-component index. -/
theorem fixed_distribution (v : ZMod δ → ℕ) (h : ∀ j, v (j+1) = v j) :
    ∀ j, v j = v 0 := by
  have he : ∀ n : ℕ, v (n : ZMod δ) = v 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,h,ih]
  intro j
  simpa using he j.val

theorem fixed_divisible (v : ZMod δ → ℕ) (h : ∀ j, v (j+1) = v j) :
    δ ∣ ∑ j, v j := by
  simp_rw [fixed_distribution v h]
  rw [Finset.sum_const, Finset.card_univ,ZMod.card,smul_eq_mul]
  exact dvd_mul_right _ _

variable {ι : Type} [Fintype ι]

/-- On a basis adapted to the degree decomposition the matrix is zero
unless its row profile is the rotation of its column profile. Therefore
only the balanced part contributes to the first trace. -/
theorem balanced_first_trace (v : ι → ZMod δ → ℕ) (A : Matrix ι ι ℂ)
    (hA : ∀ i j, A i j ≠ 0 → ∀ k, v i (k+1) = v j k) :
    A.trace = ∑ i ∈ Finset.univ.filter (fun i => ∀ k, v i k = v i 0), A i i := by
  symm
  change _ = ∑ i, A i i
  refine Finset.sum_subset (Finset.filter_subset _ _) ?_
  intro i hi h
  exact by_contra fun hn => h (Finset.mem_filter.mpr ⟨hi,fixed_distribution _ (hA i i hn)⟩)

theorem unbalanced_trace (v : ι → ZMod δ → ℕ) (A : Matrix ι ι ℂ)
    (hA : ∀ i j, A i j ≠ 0 → ∀ k, v i (k+1) = v j k)
    {J : ℕ} (hv : ∀ i, ∑ k, v i k = J) (hj : ¬δ ∣ J) : A.trace = 0 := by
  change (∑ i, A i i) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  exact by_contra fun hn => hj ((hv i) ▸ fixed_divisible _ (hA i i hn))

variable {K α : Type} [Field K]

/-- In this notation sqrt(q^(2D-I)) is q^(D-I/2) when I≤2D. -/
def radius (K : Type) [Fintype K] (D I : ℕ) := Real.sqrt ((Fintype.card K:ℝ)^(2*D-I))

/-- Conditional separable implication. Only the small-mass representation
needs a virtual multiplicity bound. The second one provides the weights. -/
theorem separable_transfer [Fintype K] (C : Finset α) (Y : α → ι → K[X]) (j : ι → ℕ)
    {S : Finset ℂ} {a b : ℂ → ℂ} {D I n : ℕ} {c : ℝ}
    (h1 : ((∑ F ∈ C, profileB (Y F) j : ℤ) : ℂ) = moment S a 1)
    (hmass : ∑ z ∈ S, ‖a z‖ ≤ c^n)
    (hmatch : ∀ t : ℕ, 0 < t → t ≤ S.card → moment S a t = moment S b t)
    (hweight : ∀ z ∈ S, b z ≠ 0 → ∃ k ≤ 2*D-I, ‖z‖^2 ≤ (Fintype.card K:ℝ)^k) :
    |((∑ F ∈ C, profileB (Y F) j : ℤ) : ℝ)| ≤ c^n * radius K D I := by
  rw [← Complex.norm_intCast,h1]
  exact virtual_bound (Nat.one_le_cast.mpr Fintype.card_pos) hmass hmatch hweight

/-- Conditional inseparable implication. No agreement at higher powers
is required. The cardinality bound is for the full ambient Betti slots,
not for a representation with cancellations already taken. -/
theorem inseparable_transfer [Fintype K] (C : Finset α) (Y : α → ι → K[X]) (j : ι → ℕ)
    {τ : Type} (U V : Finset τ) (hu : U ⊆ V) (z σ : τ → ℂ)
    {D I n : ℕ} {c : ℝ} (h1 : ((∑ F ∈ C, profileB (Y F) j : ℤ) : ℂ) =
      ∑ i ∈ U, σ i * z i)
    (hmass : (V.card:ℝ) ≤ c^n) (hs : ∀ i ∈ U, ‖σ i‖ = 1)
    (hweight : ∀ i ∈ U, ∃ k ≤ 2*D-I, ‖z i‖^2 ≤ (Fintype.card K:ℝ)^k) :
    |((∑ F ∈ C, profileB (Y F) j : ℤ) : ℝ)| ≤ c^n * radius K D I := by
  rw [← Complex.norm_intCast,h1]
  exact balanced_bound U V hu z σ (Nat.one_le_cast.mpr Fintype.card_pos) hmass hs hweight

end CP20.Trace
