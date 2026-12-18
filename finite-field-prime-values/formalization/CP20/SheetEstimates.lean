import CP20.TubeEstimates

/-!
# Lifting the quantitative trace bounds to a sum of orientation statistics
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
namespace CP20.Tate
open CP20.Roots
open CP20.Disc (theta)
variable {K ι : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [CharP K 2] [IsAlgClosed K] {H : Finset ι} {c : K}
variable {A : PowerSeries K} {d : ℕ} {δ : ℝ}

theorem Shape.disc_sign (ha : Shape A d δ) (hd : 0 < d) (he : 4 ∣ d)
    (hc : 0 < ‖c‖) (hc' : ‖c‖ ≤ 1) :
    let R := (↑(discRoots (wild A c) (2*d)) : Multiset K)
    R.card = 2*d ∧ R.Nodup ∧
    (∀ x, x ∈ R ↔ ‖x‖ ≤ 1 ∧ HasSum (fun n => coeff n A*x^(2*n)) (c*x)) ∧
    ∀ l : List K, ↑l = R →
      Near δ (orient l^2+orient l) ((c⁻¹)^2*discP A d) ∧
      Near δ (theta l) (c⁻¹*discS A d) := by
  obtain ⟨p,g,_,hg,hn,_,hr,_⟩ := ha.wild_factors hd hc hc'
  dsimp only
  rw [g.disc_roots]
  refine ⟨hg,hn,hr,?_⟩
  intro l hl
  have hh := p.sign_bounds g ha hd he hc hc' hl p.disc_roots
  exact ⟨hh.1,hh.2.trans (mul_le_of_le_one_left ha.nonneg hc')⟩

omit [CompleteSpace K] [CharP K 2] [IsAlgClosed K] in
theorem near_sum {a b : ι → K} (hδ : 0 ≤ δ) (h : ∀ i ∈ H, Near δ (a i) (b i)) :
    Near δ (∑ i ∈ H, a i) (∑ i ∈ H, b i) := by
  rw [Near,← Finset.sum_sub_distrib]
  exact norm_sum_le_of_forall_le_of_nonneg hδ h

theorem sheet_total {L : ι → PowerSeries K} {l : ι → List K}
    (ha : ∀ i ∈ H, Shape (L i) d δ) (hd : 0 < d) (he : 4 ∣ d)
    (hc : 0 < ‖c‖) (hc' : ‖c‖ ≤ 1) (hδ : 0 ≤ δ)
    (hl : ∀ i ∈ H, (↑(l i) : Multiset K) = ↑(discRoots (wild (L i) c) (2*d))) :
    Near δ ((∑ i ∈ H, orient (l i))^2 + ∑ i ∈ H, orient (l i))
      ((c⁻¹)^2*∑ i ∈ H, discP (L i) d) ∧
    Near δ (∑ i ∈ H, theta (l i)) (c⁻¹*∑ i ∈ H, discS (L i) d) := by
  have h (i) (hi : i ∈ H) := ((ha i hi).disc_sign hd he hc hc').2.2.2 _ (hl i hi)
  have h2 : (∑ i ∈ H, orient (l i))^2 = ∑ i ∈ H, orient (l i)^2 :=
    map_sum (frobenius K 2) _ _
  rw [h2,← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  exact ⟨near_sum hδ (fun i hi => (h i hi).1),near_sum hδ (fun i hi => (h i hi).2)⟩

end CP20.Tate
