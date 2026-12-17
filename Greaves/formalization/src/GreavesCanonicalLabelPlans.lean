import GreavesCanonicalBases

/-! A complete bridge from the true bottom/top reserve tables to
actual prime products. Neither the row bases nor the short modulus
classification is an input hypothesis. -/
noncomputable section
namespace GreavesReserves
open GreavesLabels Finset
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

abbrev ActualReserveRows (P F : Finset ℕ) (Dst X : ℕ) (ξ M : γ → ℕ → ℕ) :=
  fun g : γ => NewRows (lowerRough P F Dst) (topRough P Dst X) (ξ g) (M g)

theorem label_canonical_reserve_plans
    (P F : Finset ℕ) (Dst X : ℕ) (ξ M B : γ → ℕ → ℕ) (m : γ → ↥F → ℕ)
    (k : (g : γ) → ActualReserveRows P F Dst X ξ M g → ℕ)
    (Bmax D Mmax : ℕ) (hDst : Dst ≤ X) (hOne : 1 ≤ Dst)
    (hBmax : 1 ≤ Bmax) (hMmax : 1 ≤ Mmax) (hDM : D ≤ Mmax)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X) (hF : F ⊆ P) (hFdst : ∀ p ∈ F, p ≤ Dst)
    (hSep : ∀ p ∈ F, ∀ q ∈ P, p ≠ q → X < p*q) (hGap : ∀ p ∈ P, X ≤ Dst*p)
    (hRow : ∀ g (i : ActualReserveRows P F Dst X ξ M g),
      (baseValue (lowerRough P F Dst) (topRough P Dst X) (ξ g) (M g) i).primeFactors.card + k g i ≤ Bmax)
    (hD : ∀ p : ↥F, (∑ g, m g p) ≤ D)
    (hM : ∀ p ∈ P, (∑ g, divisorCountOn univ
      (baseValue (lowerRough P F Dst) (topRough P Dst X) (ξ g) (M g)) p) ≤ Mmax)
    (hEq : ∀ g, (∑ i : ActualReserveRows P F Dst X ξ M g, k g i) = ∑ p, m g p)
    (hTot : ∀ g, 2*Bmax^2*D*Mmax < ∑ p, m g p)
    (hTopBulk : ∀ g d, d ∈ topRough P Dst X → B g d = 0)
    (hBot : ∀ g d, d ∈ lowerRough P F Dst →
      B g d + divisorCountOn univ
        (baseValue (lowerRough P F Dst) (topRough P Dst X) (ξ g) (M g)) d = M g d)
    (hFree : ∀ g (p : ↥F), B g p.val + m g p = M g p.val) :
    ∃ A : (Σ g : γ, ActualReserveRows P F Dst X ξ M g) → Finset ↥P,
      (∀ i, A i \ alphabetLift P F = canonicalReserveBase P (lowerRough P F Dst) (topRough P Dst X) ξ M i ∧
        (A i ∩ alphabetLift P F).card = k i.1 i.2) ∧
      (∀ g d, d ≤ X → Rough P d →
        B g d + divisorCountOn (classRows Sigma.fst g) (fun i => rowProduct (primeAlphabet P) (A i)) d = M g d) ∧
      (∀ d, X < d → divisorCountOn univ (fun i => rowProduct (primeAlphabet P) (A i)) d ≤ 1) := by
  classical
  let S := lowerRough P F Dst
  let H := topRough P Dst X
  let e := alphabetFreeEquiv P F hF
  let val := primeAlphabet P
  let base := canonicalReserveBase P S H ξ M
  let m' : γ → ↥(alphabetLift P F) → ℕ := fun g p => m g (e p)
  have hFA : ∀ p ∈ F, p.Prime ∧ p ≤ Dst := fun p hp => ⟨(hP p (hF hp)).1,hFdst p hp⟩
  have hShape (i : Σ g : γ, ActualReserveRows P F Dst X ξ M g) :=
    canonical_base_shape P F Dst X hFA hSep hGap hDst ξ M i
  have hR (i : Σ g : γ, ActualReserveRows P F Dst X ξ M g) :
      Rough P (baseValue S H (ξ i.1) (M i.1) i.2) :=
    ⟨(hShape i).1,(hShape i).2.1.trans Finset.sdiff_subset⟩
  have hmSum (g : γ) : (∑ p, m' g p) = ∑ p, m g p :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  obtain ⟨hTopNo,hAnti,hPartition⟩ := rough_partition_geometry P F Dst X hFA hSep hGap
  obtain ⟨_,_,hLowerBounds,hLowerNo⟩ := lower_geometry P F Dst hOne
  obtain ⟨A,hAssigned,hMatch,hLong⟩ := label_reserve_plans S H M B ξ (alphabetLift P F) val m' k base
    Dst X Bmax D Mmax hDst hBmax hMmax hDM (fun p => hP p.val p.property)
    (fun p hp q hn => hSep p.val ((mem_alphabetLift P F p).mp hp) q.val q.property (fun he => hn (Subtype.ext he)))
    (fun i => canonicalBase_product P (hR i))
    (fun i => canonicalBase_disjoint P F (hShape i).2.1)
    (fun i => by change (canonicalBase P _).card + k i.1 i.2 ≤ _; rw [canonicalBase_card P (hR i)]; exact hRow i.1 i.2)
    (fun p => hD (e p))
    (fun p => by
      change (appear (canonicalReserveBase P S H ξ M) p).card ≤ Mmax
      rw [canonical_base_global_degree P S H ξ M p (fun p hp => (hP p hp).1)
        (fun i => (hShape i).2.2.1)]
      exact hM p.val p.property)
    (fun g => (hEq g).trans (hmSum g).symm)
    (fun i => (hTot i.1).trans_le (by rw [thresholdClassTotal,hmSum]))
    (fun l hl => (hLowerBounds l hl).1) (fun l hl => (hLowerBounds l hl).2)
    (fun r hr => (mem_topRough.mp hr).1) hAnti (fun r hr => (mem_topRough.mp hr).2.1)
    (fun p l hl => hLowerNo (e p).val (e p).property (hFA (e p) (e p).property).1 l hl)
    (fun p r hr => hTopNo (e p).val (e p).property r hr)
    hTopBulk hBot (fun g p => hFree g (e p))
  refine ⟨A,hAssigned,?_,hLong⟩
  intro g d hdX hd
  apply hMatch g d (Nat.pos_of_ne_zero hd.1.ne_zero) hdX
  rcases hPartition d hdX hd with hs|hh|hf
  · exact Or.inl hs
  · exact Or.inr (Or.inl hh)
  · exact Or.inr (Or.inr ⟨e.symm ⟨d,hf⟩,rfl⟩)

end GreavesReserves
#print axioms GreavesReserves.label_canonical_reserve_plans
