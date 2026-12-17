import GreavesRationalDiagonal

namespace GreavesFinite

open Finset

/-- At most one representative of a residue class per quotient block.
    This estimate holds for signed numerators on an arbitrary closed
    interval, including the case where the interval straddles zero. -/
theorem int_residue_card_Icc_bound (a b e r : ℤ) (he : 0 < e) :
    ((Finset.Icc a b).filter (fun z => z % e = r)).card ≤
      ((b - a) / e + 1).toNat := by
  let S := (Finset.Icc a b).filter (fun z => z % e = r)
  let T := Finset.Icc (0 : ℤ) ((b-a)/e)
  have hST : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun z => (z-a) / e)
    · intro z hz
      change z ∈ S at hz
      change (z-a)/e ∈ T
      obtain ⟨hza, hzb⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
      exact Finset.mem_Icc.mpr ⟨Int.ediv_nonneg (by omega) he.le,
        Int.ediv_le_ediv he (by omega)⟩
    · intro z₁ hz₁ z₂ hz₂ hq
      change z₁ ∈ S at hz₁
      change z₂ ∈ S at hz₂
      change (z₁-a)/e = (z₂-a)/e at hq
      have hrem := (Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm
      have hRem' : (z₁-a)%e = (z₂-a)%e := by
        refine Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr ?_
        rw [show (z₁-a) - (z₂-a) = z₁-z₂ by omega]
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hrem
      have hEq := Int.ext_ediv_emod hq hRem'
      omega
  simpa [S, T, Int.card_Icc] using hST

/-- If the preceding rational prefix is fixed, a current numerator can
    take at most one residue class, so its choices in an interval obey
    the arithmetic-progression cardinality bound. -/
theorem candidate_numerators_card_of_one_residue (ns : Finset ℤ)
    (a b e : ℤ) (he : 0 < e) (hRange : ns ⊆ Finset.Icc a b)
    (hResidue : ∀ u ∈ ns, ∀ v ∈ ns, u % e = v % e) :
    ns.card ≤ ((b-a)/e + 1).toNat := by
  by_cases h : ns.Nonempty
  · obtain ⟨r, hr⟩ := h
    apply le_trans _ (int_residue_card_Icc_bound a b e (r % e) he)
    apply Finset.card_le_card
    intro n hn
    exact Finset.mem_filter.mpr ⟨hRange hn, hResidue n hn r hr⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

#print axioms int_residue_card_Icc_bound
#print axioms candidate_numerators_card_of_one_residue

/-- Iterating a cardinality bound on prefix-tree fibres gives a product,
    with no independence hypothesis and no need to assume all partial
    prefixes can be completed. -/
theorem prefix_tree_card_bound [DecidableEq σ] (level : ℕ → Finset σ) (parent : ℕ → σ → σ)
    (bound : ℕ → ℕ) (hBase : (level 0).card ≤ 1)
    (hParent : ∀ i, ∀ y ∈ level (i + 1), parent i y ∈ level i)
    (hFibre : ∀ i, ∀ x ∈ level i,
      ((level (i + 1)).filter (fun y => parent i y = x)).card ≤ bound i)
    (n : ℕ) :
    (level n).card ≤ ∏ i ∈ Finset.range n, bound i := by
  classical
  induction n with
  | zero => simpa using hBase
  | succ i ih =>
    have hSub : level (i + 1) ⊆ (level i).biUnion
        (fun x => (level (i + 1)).filter (fun y => parent i y = x)) := by
      intro y hy
      exact Finset.mem_biUnion.mpr ⟨parent i y, hParent i y hy,
        Finset.mem_filter.mpr ⟨hy, rfl⟩⟩
    calc
      _ ≤ ∑ x ∈ level i, ((level (i + 1)).filter (fun y => parent i y = x)).card :=
        (Finset.card_le_card hSub).trans Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ level i, bound i := Finset.sum_le_sum (hFibre i)
      _ = (level i).card * bound i := by simp
      _ ≤ (∏ j ∈ Finset.range i, bound j) * bound i := Nat.mul_le_mul_right _ ih
      _ = _ := (Finset.prod_range_succ ..).symm

/-- If only one residue class can occur for the next numerator after
    fixing a prefix, the product of per-slot residue budgets bounds the
    number of full leaves. The same lemma may be applied in reverse order. -/
theorem prefix_tree_signed_residue_card_bound (level : ℕ → Finset σ)
    (parent : ℕ → σ → σ) (nextValue : ℕ → σ → ℤ) (a b e : ℕ → ℤ)
    (he : ∀ i, 0 < e i) (hBase : (level 0).card ≤ 1)
    (hParent : ∀ i, ∀ y ∈ level (i+1), parent i y ∈ level i)
    (hRange : ∀ i, ∀ y ∈ level (i+1), nextValue i y ∈ Finset.Icc (a i) (b i))
    (hNextInj : ∀ i, ∀ y ∈ level (i+1), ∀ z ∈ level (i+1),
      parent i y = parent i z → nextValue i y = nextValue i z → y = z)
    (hSameResidue : ∀ i, ∀ y ∈ level (i+1), ∀ z ∈ level (i+1),
      parent i y = parent i z → nextValue i y % e i = nextValue i z % e i)
    (n : ℕ) :
    (level n).card ≤ ∏ i ∈ Finset.range n, ((b i - a i) / e i + 1).toNat := by
  classical
  apply prefix_tree_card_bound level parent _ hBase hParent _ n
  intro i x hx
  let fibre := (level (i+1)).filter (fun y => parent i y = x)
  let vals := fibre.image (nextValue i)
  have hValRange : vals ⊆ Finset.Icc (a i) (b i) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact hRange i z (Finset.mem_filter.mp hz).1
  have hValResidue : ∀ u ∈ vals, ∀ v ∈ vals, u % e i = v % e i := by
    intro u hu v hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hu₁, hu₂⟩ := Finset.mem_filter.mp hu'
    obtain ⟨hv₁, hv₂⟩ := Finset.mem_filter.mp hv'
    exact hSameResidue i u' hu₁ v' hv₁ (hu₂.trans hv₂.symm)
  have hC : fibre.card ≤ vals.card := by
    apply Finset.card_le_card_of_injOn (nextValue i)
    · exact fun y hy => Finset.mem_image_of_mem (nextValue i) hy
    · intro y hy z hz heq
      obtain ⟨hy₁, hy₂⟩ := Finset.mem_filter.mp hy
      obtain ⟨hz₁, hz₂⟩ := Finset.mem_filter.mp hz
      exact hNextInj i y hy₁ z hz₁ (hy₂.trans hz₂.symm) heq
  exact hC.trans (candidate_numerators_card_of_one_residue vals (a i) (b i) (e i)
    (he i) hValRange hValResidue)

#print axioms prefix_tree_card_bound
#print axioms prefix_tree_signed_residue_card_bound

end GreavesFinite
