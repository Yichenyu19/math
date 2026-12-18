import CP20.TubeOrigin

/-!
# The full v²g⁴ and vg² estimates of the common-reduction tube
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
namespace CP20.Tate
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [CharP K 2] [IsAlgClosed K] {H : Finset ι} {v : K}
variable {G : PowerSeries K} {U A E : ι → PowerSeries K} {d : ℕ} {η δ : ℝ}

theorem tube_estimates (hg : Shape G d η)
    (hm : ∀ i ∈ H, Nonempty (TubeApprox (A i) (E i) d δ))
    (hu : ∀ i ∈ H, Fades (U i)) (h : ∀ i ∈ H, A i = G*U i)
    (hd : ∑ i ∈ H, U i = 0) (hz : ∑ i ∈ H, E i * U i = 0)
    (hδ : 0 ≤ δ) (hv : ‖v‖ ≤ 1) :
    ‖∑ i ∈ H, discP (A i + C v*E i) d‖ ≤ δ^2*‖v‖^2 ∧
    ‖∑ i ∈ H, discS (A i + C v*E i) d‖ ≤ δ*‖v‖ := by
  let M := fun i hi => Classical.choice (hm i hi)
  obtain ⟨hP,hL,hS⟩ := origin_zero hg (θ:=δ) (fun i hi => (M i hi).origin) hu
    (fun i hi => (M i hi).direction) h hd hz
  constructor
  · have h1 : ‖∑ i ∈ H, (discP (A i+C v*E i) d-discP (A i) d-v*discResponse (A i) (E i) d)‖
        ≤ δ^2*‖v‖^2 :=
      norm_sum_le_of_forall_le_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (fun i hi => ((M i hi).sharp hv).1)
    rwa [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hP,hL,mul_zero,sub_zero,
      sub_zero] at h1
  have h2 : ‖∑ i ∈ H, (discS (A i+C v*E i) d-discS (A i) d)‖ ≤ δ*‖v‖ :=
    norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hδ (norm_nonneg _))
      (fun i hi => ((M i hi).sharp hv).2)
  rwa [Finset.sum_sub_distrib,hS,sub_zero] at h2

end CP20.Tate
