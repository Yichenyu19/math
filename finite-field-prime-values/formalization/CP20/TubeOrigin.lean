import CP20.SharedRoots

/-!
# Exact cancellation of both origin values and the first variation
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
variable {K ι : Type} [NormedField K] {H : Finset ι}

theorem finite_root_zero {u : ι → K} {r : K → K} {w : ι → K → K} {l : List K}
    (hu : ∀ i ∈ H, u i = (l.map fun x => r x*w i x).sum)
    (hz : ∀ x ∈ l, ∑ i ∈ H, w i x = 0) : ∑ i ∈ H, u i = 0 := by
  rw [Finset.sum_congr rfl hu,list_finite_exchange (fun i x => r x*w i x)]
  have hh : (l.map fun x => ∑ i ∈ H, r x*w i x) = (l.map fun _ => (0:K)) := by
    apply List.map_congr_left
    intro x hx
    rw [← Finset.mul_sum,hz _ hx,mul_zero]
  rw [hh,List.sum_map_zero]

variable [IsUltrametricDist K] [CompleteSpace K] [CharP K 2] [IsAlgClosed K]
variable {G : PowerSeries K} {U A E : ι → PowerSeries K} {d : ℕ} {η θ : ℝ}

theorem origin_zero (hg : Shape G d η) (ha : ∀ i ∈ H, Shape (A i) d θ)
    (hu : ∀ i ∈ H, Fades (U i)) (he : ∀ i ∈ H, Fades (E i))
    (h : ∀ i ∈ H, A i = G*U i)
    (hd : ∑ i ∈ H, U i = 0) (hv : ∑ i ∈ H, E i * U i = 0) :
    (∑ i ∈ H, discP (A i) d) = 0 ∧ (∑ i ∈ H, discResponse (A i) (E i) d) = 0 ∧
    (∑ i ∈ H, discS (A i) d) = 0 := by
  obtain ⟨p⟩ := hg.factor
  have h1 (x : K) (hx : x ∈ discRoots G d) : ∑ i ∈ H, value (U i) x = 0 := by
    rw [← Fades.sum_value hu (p.root_unit hx),hd,zero_value]
  have h2 (x : K) (hx : x ∈ discRoots G d) :
      ∑ i ∈ H, value (E i) x * value (U i) x = 0 := by
    rw [← zero_value x,← hv,Fades.sum_value (fun i hi => (he i hi).mul (hu i hi)) (p.root_unit hx)]
    exact Finset.sum_congr rfl (fun i hi => ((he i hi).mul_value (hu i hi) (p.root_unit hx)).symm)
  have h3 (x : K) (hx : x ∈ discRoots G d) : ∑ i ∈ H, (value (U i) x)^2 = 0 := by
    have hh := congrArg (frobenius K 2) (h1 x hx)
    rw [map_sum,map_zero] at hh
    exact hh
  exact ⟨finite_root_zero (r:=fun x => x*value (derivative G) x^2)
      (w:=fun i x => value (U i) x^2)
      (fun i hi => p.shared_P (ha i hi) (hu i hi) (h i hi)) h3,
    finite_root_zero (r:=value (derivative G)) (w:=fun i x => value (E i) x*value (U i) x)
      (fun i hi => p.shared_L (ha i hi) (hu i hi) (h i hi) _) h2,
    finite_root_zero (r:=value (derivative G)) (w:=fun i x => value (U i) x)
      (fun i hi => p.shared_S (ha i hi) (hu i hi) (h i hi)) h1⟩

end CP20.Tate
