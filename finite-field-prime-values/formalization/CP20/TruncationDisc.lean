import CP20.PolynomialDisc
import CP20.DiscPreferred
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
# Restricted fourth-power series and the exact polynomial truncations
-/
noncomputable section
open scoped Classical
open Polynomial Finset IsUltrametricDist Filter Topology
namespace CP20.Disc
variable {K : Type} [NormedField K] [CharP K 2]
variable {a : ℕ → K} {c : K} {d N : ℕ} {η : ℝ}

structure Restricted (a : ℕ → K) (c : K) (d : ℕ) (η : ℝ) : Prop where
  degree : 0 < d
  even : 2 ∣ d
  unit : ‖a d‖ = 1
  integral : ∀ k, ‖a k‖ ≤ 1
  tail : ∀ k, d < k → ‖a k‖ ≤ η
  nonneg : 0 ≤ η
  small : η < 1
  nonzero : c ≠ 0
  cle : ‖c‖ ≤ 1
  vanish : Tendsto a atTop (𝓝 0)

def truncation (a : ℕ → K) (c : K) (N : ℕ) : K[X] :=
  (∑ k ∈ range N, C (a k) * X^(4*k)) - C c*X

def DiscZero (a : ℕ → K) (c z : K) : Prop :=
  ‖z‖ ≤ 1 ∧ HasSum (fun k => a k * z^(4*k)) (c*z)

omit [CharP K 2] in
theorem truncation_root (z : K) :
    (truncation a c N).IsRoot z ↔ (∑ k ∈ range N, a k * z^(4*k)) = c*z := by
  simp only [IsRoot,truncation,eval_sub,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    sub_eq_zero]

theorem truncation_separable (h : Restricted a c d η) (N : ℕ) :
    (truncation a c N).Separable := by
  have he : derivative (truncation a c N) = -C c := by
    rw [truncation,Polynomial.derivative_sub,derivative_sum,derivative_C_mul_X,
      Finset.sum_eq_zero,zero_sub]
    intro k _
    rw [derivative_C_mul,derivative_X_pow,(CharP.cast_eq_zero_iff K 2 _).mpr
      (show 2 ∣ 4*k from dvd_mul_of_dvd_left (by decide) k),map_zero,zero_mul,mul_zero]
  rw [separable_def,he]
  exact (isCoprime_zero_left.mpr (IsUnit.neg (isUnit_C.mpr ((isUnit_iff_ne_zero).mpr
    h.nonzero)))).of_isCoprime_of_dvd_left (dvd_zero _)

variable [IsUltrametricDist K]

omit [CharP K 2] in
theorem truncation_peak (h : Restricted a c d η) (hN : d < N) :
    Peak (truncation a c N) (4*d) 1 := by
  have hd := h.degree
  rw [truncation,sub_eq_add_neg]
  refine Peak.add ⟨zero_lt_one,?_,?_,?_⟩ ?_ ?_
  · rw [finsetSum_coeff,Finset.sum_eq_single_of_mem d (mem_range.mpr hN)]
    · rw [coeff_C_mul_X_pow,ite_eq_left rfl,h.unit]
    intro k _ hk
    rw [coeff_C_mul_X_pow,ite_eq_right (by omega)]
  · intro j
    rw [finsetSum_coeff]
    apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
    intro k _
    rw [coeff_C_mul_X_pow]
    split
    · exact h.integral k
    simp
  · intro j hj
    rw [finsetSum_coeff]
    refine lt_of_le_of_lt (norm_sum_le_of_forall_le_of_nonneg h.nonneg ?_) h.small
    intro k _
    rw [coeff_C_mul_X_pow]
    split
    · exact h.tail _ (by omega)
    rw [norm_zero];exact h.nonneg
  · intro j
    rw [coeff_neg,norm_neg,coeff_C_mul_X]
    split
    · exact h.cle
    simp
  intro i hi
  rw [coeff_neg,norm_neg,coeff_C_mul_X,ite_eq_right (by omega),norm_zero]
  exact zero_lt_one

theorem truncation_roots [IsAlgClosed K] (h : Restricted a c d η) (hN : d < N) :
    ∃ S : Finset K, S.card = 4*d ∧ ∀ z, z ∈ S ↔ ‖z‖ ≤ 1 ∧
      (∑ k ∈ range N, a k * z^(4*k)) = c*z := by
  simpa only [truncation_root] using polynomial_count (truncation_peak h hN)
    (truncation_separable h N)

end CP20.Disc
