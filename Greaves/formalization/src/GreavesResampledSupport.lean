import GreavesBinGeometry

/-!
# Size and excess of the support of the resampled law

Only the guarded part of R37 is covered: the input packets must already
lie in the union of the kept bins. Removing atoms beyond X and choosing
the analytic cutoff are separate steps.
-/

open scoped BigOperators
open GreavesPacketLaw

namespace GreavesResampling

variable {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]

private theorem exists_nonzero_term {α : Type*} (s : Finset α) (f : α → ℝ)
    (h : ∑ x ∈ s, f x ≠ 0) : ∃ x ∈ s, f x ≠ 0 := by
  classical
  by_contra! hn
  exact h (Finset.sum_eq_zero hn)

/-- A nonzero new letter comes from a nonzero old packet and a concrete
choice of disjoint bin outputs with the prescribed old occupancy. -/
theorem resampledLaw_nonzero_witness (bins : I → Finset P) (ν : Finset P → ℝ)
    (w : P → ℝ) {U : Finset P} (h : resampledLaw bins ν w U ≠ 0) :
    ∃ T : Finset P, ν T ≠ 0 ∧
      ∃ C ∈ profileChoices bins (occupancy bins T), merge C = U := by
  unfold resampledLaw at h
  obtain ⟨T,_,hT⟩ := exists_nonzero_term _ _ h
  obtain ⟨hν,hC⟩ := mul_ne_zero_iff.mp hT
  obtain ⟨C,hC₁,hC₂⟩ := exists_nonzero_term _ _ hC
  exact ⟨T,hν,C,hC₁, Classical.byContradiction (fun H => hC₂ (ite_eq_right H))⟩

omit [Fintype P] [DecidableEq I] in
/-- Reassembling the intersection with each bin recovers the old packet
when it lies in the union of the bins. -/
theorem merge_old_profile (bins : I → Finset P) (T : Finset P) (hT : T ⊆ merge bins) :
    merge (fun i => T ∩ bins i) = T := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_inter.mp hi).1
  · intro hp
    obtain ⟨i,hi,hbin⟩ := Finset.mem_biUnion.mp (hT hp)
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_inter.mpr ⟨hp,hbin⟩⟩

omit [Fintype P] [DecidableEq I] in
/-- Cardinality is additive under merging disjoint bin subsets. -/
theorem card_merge_cast (bins C : I → Finset P)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    (hC : ∀ i, C i ⊆ bins i) :
    ((merge C).card : ℝ) = ∑ i, ((C i).card : ℝ) := by
  simpa only [packetSize, Finset.sum_const, nsmul_eq_mul, mul_one] using
    packetSize_merge bins C (fun _ => (1:ℝ)) hdis hC

/-- Size and excess margin are preserved up to the same width×occupancy
error, and distinct-factor count itself is unchanged. -/
theorem resampledLaw_size_and_excess
    (bins : I → Finset P) (ν : Finset P → ℝ) (w x : P → ℝ) (left : I → ℝ)
    (ξ B δ : ℝ) (M : ℕ)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j)))
    (hlo : ∀ i p, p ∈ bins i → left i ≤ x p)
    (hhi : ∀ i p, p ∈ bins i → x p ≤ left i+ξ)
    (hξ : 0 ≤ ξ)
    (hν : ∀ T : Finset P, ν T ≠ 0 → T ⊆ merge bins ∧ T.card ≤ M ∧
      packetSize x T ≤ B ∧ 1+δ < (T.card : ℝ)-packetSize x T)
    {U : Finset P} (hU : resampledLaw bins ν w U ≠ 0) :
    U.card ≤ M ∧ packetSize x U ≤ B+ξ*(M : ℝ) ∧
      1+δ-ξ*(M : ℝ) < (U.card : ℝ)-packetSize x U := by
  obtain ⟨T,hνT,C,hC,rfl⟩ := resampledLaw_nonzero_witness bins ν w hU
  obtain ⟨hcover,hM,hB,hD⟩ := hν T hνT
  let A (i : I) := T ∩ bins i
  have hAt : merge A = T := merge_old_profile bins T hcover
  have hAsub (i : I) : A i ⊆ bins i := Finset.inter_subset_right
  have hcp (i : I) : C i ⊆ bins i ∧ (C i).card = (A i).card :=
    Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hC i)
  have hcs : ∑ i, ((A i).card : ℝ) = (T.card : ℝ) := by
    rw [← card_merge_cast bins A hdis hAsub, hAt]
  have hcard : ((merge C).card : ℝ) = (T.card : ℝ) := by
    rw [card_merge_cast bins C hdis (fun i => (hcp i).1)]
    simp only [(hcp _).2]
    exact hcs
  have hCsz := profile_packet_size_upper bins A C x left ξ hdis hAsub hC hlo hhi
  rw [hAt,hcs] at hCsz
  have hm : ξ*(T.card : ℝ) ≤ ξ*(M : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hM) hξ
  have hNat : (merge C).card = T.card := by exact_mod_cast hcard
  refine ⟨hNat.trans_le hM, ?_, ?_⟩
  · linarith only [hCsz,hB,hm]
  · linarith only [hCsz,hD,hm,hcard]

#print axioms resampledLaw_nonzero_witness
#print axioms merge_old_profile
#print axioms card_merge_cast
#print axioms resampledLaw_size_and_excess

end GreavesResampling


#print axioms GreavesResampling.exists_nonzero_term
