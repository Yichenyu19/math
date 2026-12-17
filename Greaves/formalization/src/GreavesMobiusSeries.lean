import GreavesGroupedMobiusSupport
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Ring

open MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace GreavesSupport

theorem tsum_prod_eq_tsum_group_degree (B : ℕ → ℕ → ℝ)
    (h : Summable (fun p : ℕ × ℕ => B p.1 p.2)) :
    (∑' p : ℕ × ℕ, B p.1 p.2) =
      ∑' n, ∑ k ∈ range (n+1), B k (n-k) := by
  let E := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have h' : Summable (fun p : Σ n : ℕ, Finset.antidiagonal n =>
    B p.2.val.1 p.2.val.2) := E.summable_iff.mpr h
  calc
    _ = ∑' p : Σ n : ℕ, Finset.antidiagonal n, B p.2.val.1 p.2.val.2 :=
      (E.tsum_eq (fun p => B p.1 p.2)).symm
    _ = ∑' n, ∑' p : Finset.antidiagonal n, B p.val.1 p.val.2 := h'.tsum_sigma
    _ = _ := by
      congr 1
      funext n
      rw [tsum_fintype (L := .unconditional _)]
      calc
        _ = ∑ p ∈ Finset.antidiagonal n, B p.1 p.2 :=
          Finset.sum_finset_coe (fun p : ℕ × ℕ => B p.1 p.2) (Finset.antidiagonal n)
        _ = _ := Nat.sum_antidiagonal_eq_sum_range_succ B n

def reverseConvolutionTerm (ν : Measure ℝ) (K : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (φ : ℝ → ℝ) (k j : ℕ) : ℝ :=
  ((-1 : ℝ) ^ j * splitConvolution ν K φ k j) /
    ((k.factorial : ℝ) * (j.factorial : ℝ))

/-- With an actual summable product majorant, the tested signed
reverse-convolution vanishes; no merely formal rearrangement of a
conditionally convergent series is used. -/
theorem reverse_convolution_series_support
    (ν : Measure ℝ) [SigmaFinite ν]
    (K : (n : ℕ) → (Fin n → ℝ) → ℝ) (φ : ℝ → ℝ) (b : ℝ)
    (hInt : ∀ (n : ℕ) (S : Finset (Fin n)), Integrable (splitTest K φ S)
      ((Measure.pi (fun _ => ν)).prod (Measure.pi (fun _ => ν))))
    (hlevel : ∀ n, ∀ᵐ ω : Fin n → ℝ ∂Measure.pi (fun _ => ν),
      b < (∑ i, ω i) →
        GreavesSecondOrder.packetMobius (GreavesSecondOrder.kernelOnPacket K ω) univ = 0)
    (htest : ∀ t ≤ b, φ t = 0)
    (U V : ℕ → ℝ) (hU : Summable U) (hV : Summable V)
    (hUn : 0 ≤ U) (hVn : 0 ≤ V)
    (hmajor : ∀ k j, ‖reverseConvolutionTerm ν K φ k j‖ ≤ U k * V j) :
    (∑' k, ∑' j, reverseConvolutionTerm ν K φ k j) = 0 := by
  have hs : Summable (fun p : ℕ × ℕ => reverseConvolutionTerm ν K φ p.1 p.2) :=
    (hU.mul_of_nonneg hV hUn hVn).of_norm_bounded fun p => hmajor p.1 p.2
  rw [← hs.tsum_prod, tsum_prod_eq_tsum_group_degree _ hs]
  have hz (n : ℕ) : (∑ k ∈ range (n+1), reverseConvolutionTerm ν K φ k (n-k)) = 0 :=
    grouped_reverse_convolution_order_support ν K φ n b (hInt n) (hlevel n) htest
  simp_rw [hz, tsum_zero]

#print axioms tsum_prod_eq_tsum_group_degree
#print axioms reverse_convolution_series_support

end GreavesSupport
