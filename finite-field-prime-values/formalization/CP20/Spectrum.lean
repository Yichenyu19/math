import CP20.Corners
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# The finite spectral argument of §§3 and 11

A finite set of nonzero eigenvalues is determined, coefficient by
coefficient, by as many positive power sums as the cardinality of the
set. This deliberately does not apply to equality at only t=1.

No assertion of existence of the cohomological data is made here.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Trace
variable {K : Type} [Field K]

def moment (S : Finset K) (a : K → K) (t : ℕ) : K := ∑ z ∈ S, a z * z^t

theorem test_polynomial (S : Finset K) (a : K → K) (P : K[X]) :
    ∑ z ∈ S, a z * z * P.eval z =
      ∑ j ∈ Finset.range (P.natDegree+1), P.coeff j * moment S a (j+1) := by
  simp_rw [eval_eq_sum_range, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [moment,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem isolate {S : Finset K} (a : K → K) {x : K} (hx : x ∈ S) :
    ∑ z ∈ S, a z * z * (Lagrange.basis S id x).eval z = a x * x := by
  rw [Finset.sum_eq_single_of_mem x hx,show (Lagrange.basis S id x).eval x = 1 from
    Lagrange.eval_basis_self (v := id) (Set.injOn_id _) hx,mul_one]
  intro y hy hne
  rw [show (Lagrange.basis S id x).eval y = 0 from
    Lagrange.eval_basis_of_ne (v := id) hne.symm hy,mul_zero]

/-- Vandermonde uniqueness, starting at *positive* powers. -/
theorem moment_unique {S : Finset K} {a b : K → K}
    (h : ∀ t : ℕ, 0 < t → t ≤ S.card → moment S a t = moment S b t)
    {x : K} (hx : x ∈ S) (h0 : x ≠ 0) : a x = b x := by
  apply mul_right_cancel₀ h0
  rw [← isolate a hx,← isolate b hx,test_polynomial,test_polynomial]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range,Lagrange.natDegree_basis (Set.injOn_id _) hx] at hj
  have : 0 < S.card := Finset.card_pos.mpr ⟨x,hx⟩
  rw [h (j+1) (by omega) (by omega)]

/-- An explicit obstruction to using one trace for coefficient transfer:
virtual mass can disappear completely at t=1 but not t=2. -/
theorem one_power_is_not_enough :
    ∃ (S : Finset ℚ) (a b : ℚ → ℚ), 0 ∉ S ∧ moment S a 1 = moment S b 1 ∧
      moment S a 2 ≠ moment S b 2 := by
  refine ⟨{1,2},fun z => if z = 1 then 2 else -1,fun _ => 0,?_⟩
  norm_num [moment]

theorem spectral_radius {q : ℝ} (hq : 1 ≤ q) {m k : ℕ} (hk : k ≤ m) {z : ℂ}
    (hw : ‖z‖^2 ≤ q^k) : ‖z‖ ≤ Real.sqrt (q^m) :=
  Real.le_sqrt_of_sq_le (hw.trans (pow_le_pow_right₀ hq hk))

/-- The virtual multiplicity bound is needed only for a, and the weight
bound only for b, once enough powers agree. -/
theorem virtual_bound {S : Finset ℂ} {a b : ℂ → ℂ} {q M : ℝ} {m : ℕ}
    (hq : 1 ≤ q) (hmass : ∑ z ∈ S, ‖a z‖ ≤ M)
    (h : ∀ t : ℕ, 0 < t → t ≤ S.card → moment S a t = moment S b t)
    (hw : ∀ z ∈ S, b z ≠ 0 → ∃ k ≤ m, ‖z‖^2 ≤ q^k) :
    ‖moment S a 1‖ ≤ M * Real.sqrt (q^m) := by
  calc
    _ ≤ ∑ z ∈ S, ‖a z‖ * Real.sqrt (q^m) := by
      refine norm_sum_le_of_le _ fun z hz => ?_
      rw [pow_one,norm_mul]
      by_cases hzero : z = 0
      · simp [hzero, mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)]
      by_cases ha : a z = 0
      · simp [ha]
      have hb : b z ≠ 0 := (moment_unique h hz hzero) ▸ ha
      obtain ⟨k,hk,he⟩ := hw z hz hb
      exact mul_le_mul_of_nonneg_left (spectral_radius hq hk he) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hmass (Real.sqrt_nonneg _)

/-- Actual Betti multiplicity version: the index is an eigenvalue slot,
so equal eigenvalues are allowed. Only the chosen direct summand enters. -/
theorem balanced_bound {ι : Type} (U V : Finset ι) (hu : U ⊆ V)
    (z σ : ι → ℂ) {q M : ℝ} {m : ℕ} (hq : 1 ≤ q) (hmass : (V.card:ℝ) ≤ M)
    (hs : ∀ i ∈ U, ‖σ i‖ = 1)
    (hw : ∀ i ∈ U, ∃ k ≤ m, ‖z i‖^2 ≤ q^k) :
    ‖∑ i ∈ U, σ i * z i‖ ≤ M * Real.sqrt (q^m) := by
  calc
    _ ≤ ∑ _i ∈ U, Real.sqrt (q^m) := by
      refine norm_sum_le_of_le _ fun i hi => ?_
      obtain ⟨k,hk,he⟩ := hw i hi
      rw [norm_mul, hs i hi, one_mul]
      exact spectral_radius hq hk he
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hu)).trans hmass)
        (Real.sqrt_nonneg _)

end CP20.Trace
