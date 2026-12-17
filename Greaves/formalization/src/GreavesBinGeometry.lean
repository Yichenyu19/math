import GreavesResamplingBounds

/-!
# Geometry of bin profiles

The exact short-moment hypothesis after resampling can be verified by
the size slack from replacing a packet by any other packet with the
same profile. No ordering of atoms within bins is used.
-/

open scoped BigOperators
open GreavesPacketLaw

namespace GreavesResampling

variable {I P : Type*} [Fintype I] [DecidableEq I] [DecidableEq P]

omit [DecidableEq I] in
theorem merge_inter_bin (bins C : I → Finset P)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    (hsub : ∀ i, C i ⊆ bins i) (i : I) :
    merge C ∩ bins i = C i := by
  ext p
  constructor
  · intro hp
    obtain ⟨hm, hi⟩ := Finset.mem_inter.mp hp
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hm
    by_cases hij : i=j
    · simpa [hij] using hj
    · exact False.elim (Finset.disjoint_left.mp (hdis hij) hi (hsub j hj))
  · intro hp
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hp⟩, hsub i hp⟩

omit [DecidableEq I] in
theorem packetSize_merge (bins C : I → Finset P) (x : P → ℝ)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    (hsub : ∀ i, C i ⊆ bins i) :
    packetSize x (merge C) = ∑ i, packetSize x (C i) := by
  unfold packetSize merge
  exact Finset.sum_biUnion fun i _ j _ hn =>
    Finset.disjoint_of_subset_left (hsub i) (Finset.disjoint_of_subset_right (hsub j) (hdis hn))

/-- Replacing a packet by another with the same occupancy changes the
total exponent by at most width times the number of its atoms. -/
theorem profile_packet_size_upper
    (bins A C : I → Finset P) (x : P → ℝ) (left : I → ℝ) (ξ : ℝ)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    (hA : ∀ i, A i ⊆ bins i) (hC : C ∈ profileChoices bins (fun i => (A i).card))
    (hlo : ∀ i p, p ∈ bins i → left i ≤ x p)
    (hhi : ∀ i p, p ∈ bins i → x p ≤ left i + ξ) :
    packetSize x (merge C) ≤ packetSize x (merge A) + ξ * ∑ i, ((A i).card : ℝ) := by
  have hc (i : I) : C i ⊆ bins i ∧ (C i).card = (A i).card :=
    Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hC i)
  rw [packetSize_merge bins C x hdis (fun i => (hc i).1), packetSize_merge bins A x hdis hA,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hl : ((A i).card : ℝ) * left i ≤ packetSize x (A i) := by
    change ((A i).card : ℝ) * left i ≤ ∑ p ∈ A i, x p
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp => hlo i p (hA i hp)
  have hh : packetSize x (C i) ≤ ((A i).card : ℝ) * (left i+ξ) := by
    change ∑ p ∈ C i, x p ≤ _
    rw [← (hc i).2, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp => hhi i p ((hc i).1 hp)
  linarith only [hl, hh]

/-- A packet of size ≤1 in base X is short in the larger-base model
after any redraw of the same bin occupancy whenever Mξ≤c. -/
theorem profiles_short_after_rescale
    (bins A C : I → Finset P) (x : P → ℝ) (left : I → ℝ) (ξ c : ℝ) (M : ℕ)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    (hA : ∀ i, A i ⊆ bins i) (hC : C ∈ profileChoices bins (fun i => (A i).card))
    (hlo : ∀ i p, p ∈ bins i → left i ≤ x p)
    (hhi : ∀ i p, p ∈ bins i → x p ≤ left i + ξ)
    (hξ : 0 ≤ ξ) (hc : 0 ≤ c) (hSlack : ξ * (M : ℝ) ≤ c)
    (hA₀ : packetSize x (merge A) ≤ 1) (hcard : (∑ i, ((A i).card : ℝ)) ≤ M) :
    packetSize (fun p => x p / (1+c)) (merge C) ≤ 1 := by
  have h := profile_packet_size_upper bins A C x left ξ hdis hA hC hlo hhi
  have hw := (mul_le_mul_of_nonneg_left hcard hξ).trans hSlack
  have hh : packetSize x (merge C) ≤ 1+c := by linarith only [h, hw, hA₀]
  unfold packetSize
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr hh

#print axioms merge_inter_bin
#print axioms packetSize_merge
#print axioms profile_packet_size_upper
#print axioms profiles_short_after_rescale

end GreavesResampling

