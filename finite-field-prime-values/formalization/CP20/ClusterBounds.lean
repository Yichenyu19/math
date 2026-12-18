import CP20.SeparatedSign
import CP20.FirstJump

/-!
# Bounds and exact vanishing of the initial separated trace coefficients
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NontriviallyNormedField K] {F : K[X]} {y τ : K}
variable {Y : ι → PowerSeries K} {H : Finset ι} {i m j : ℕ}

theorem jump_as_sheet (F : K[X]) (Y : ι → PowerSeries K) (H : Finset ι) (j : ℕ) :
    jumpTrace F Y H j = sheetTrace F j (J Y 0) (J Y 1) H := by
  rw [jumpTrace,sheetTrace]
  refine Finset.sum_congr rfl ?_
  intro b _
  conv_lhs => rw [Tjump,← Multiset.coe_toList (F-Polynomial.C (J Y 0 b)).roots,Multiset.map_coe,Multiset.sum_coe]

theorem prejump [IsAlgClosed K] [CharP K 2] (hf : PeakLevel F m) (he : 2 ∣ m)
    (hi : First (J Y 0) (J Y 1) H i) (hj : j < jump m i) : jumpTrace F Y H j = 0 := by
  rw [jump_as_sheet]
  exact trace_prejump hf.degree hf.positive he hi hj

variable [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

theorem Tjump_bound (hf : PeakLevel F m) (hy : ‖y‖ ≤ 1) (j : ℕ) :
    ‖Tjump F y j‖ ≤ 1 := by
  let Z : K[X] := Polynomial.X^(2^j)
  have hX : Cap (Z:PowerSeries K) 1 := by
    unfold Z
    rw [Polynomial.coe_pow,Polynomial.coe_X];exact (X_distinguished K _).bounded
  have hh := (hf.fiber hy).shape.response_bound (fades_poly _) hX
  rw [(hf.fiber hy).disc_response,Polynomial.derivative_sub,Polynomial.derivative_C,sub_zero] at hh
  simpa only [Tjump,Z,Polynomial.eval_pow,Polynomial.eval_X] using hh

theorem jump_bound (hf : PeakLevel F m)
    (hy : ∀ a ∈ H, Cap (Y a) 1) (hc : ∀ a ∈ H, ‖coeff 1 (Y a)‖ = 1) (j : ℕ) :
    ‖jumpTrace F Y H j‖ ≤ 1 := by
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro a ha
  rw [J,J,norm_div,hc a ha,div_one];exact Tjump_bound hf (hy a ha 0) _

theorem cluster_remainder (hf : PeakLevel F m)
    (hy : ∀ a ∈ H, Cap (Y a) 1) (hc : ∀ a ∈ H, ‖coeff 1 (Y a)‖ = 1)
    (ht : ‖τ‖ < 1) (n : ℕ) :
    Near (‖τ‖^(expQ n)) (clusterTrace F Y H τ)
      (∑ j ∈ range n, τ^(expQ j)*jumpTrace F Y H j) := by
  have hs := (hasSum_nat_add_iff' (f:=fun j => τ^(expQ j)*jumpTrace F Y H j)
    (g:=clusterTrace F Y H τ) n).mpr (cluster_series hf hy ht)
  apply Disc.norm_hasSum hs (pow_nonneg (norm_nonneg _) _)
  intro j
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (jump_bound hf hy hc _)).trans
    (pow_le_pow_of_le_one (norm_nonneg _) ht.le (expQ_strict.monotone (Nat.le_add_left _ _)))

theorem cluster_small (hf : PeakLevel F m)
    (hy : ∀ a ∈ H, Cap (Y a) 1) (hc : ∀ a ∈ H, ‖coeff 1 (Y a)‖ = 1)
    (ht : ‖τ‖ < 1) : ‖clusterTrace F Y H τ‖ ≤ ‖τ‖ := by
  have h := cluster_remainder hf hy hc ht 0
  rwa [Near,sum_range_zero,sub_zero,show expQ 0 = 1 from rfl,pow_one] at h

theorem cluster_jump [CharP K 2] (hf : PeakLevel F m) (he : 2 ∣ m)
    (hy : ∀ a ∈ H, Cap (Y a) 1) (hc : ∀ a ∈ H, ‖coeff 1 (Y a)‖ = 1)
    (ht : ‖τ‖ < 1) (hi : First (J Y 0) (J Y 1) H i) :
    let j := jump m i
    ‖clusterTrace F Y H τ‖ ≤ ‖τ‖^(expQ j) ∧
      Near (‖τ‖^(expQ (j+1))) (clusterTrace F Y H τ) (τ^(expQ j)*jumpTrace F Y H j) := by
  have hz : ∑ j ∈ range (jump m i), τ^(expQ j)*jumpTrace F Y H j = 0 :=
    sum_eq_zero (fun j hj => by rw [prejump hf he hi (mem_range.mp hj),mul_zero])
  have h1 := cluster_remainder hf hy hc ht (jump m i)
  have h2 := cluster_remainder hf hy hc ht (jump m i+1)
  rw [Near,hz,sub_zero] at h1
  rw [sum_range_succ,hz,zero_add] at h2
  exact ⟨h1,h2⟩

end CP20.Tate
