import GreavesCanonicalScaleBounds
import GreavesCanonicalLabelPlans
import GreavesReserveDegree

/-! Actual prime-label realization from reserve plans for one true
threshold. Global degree bounds and the switching budget are derived. -/
noncomputable section
namespace GreavesFinite
open Finset Filter GreavesReserves GreavesLabels
open scoped BigOperators

theorem actual_base_hits_le {γ : Type*} [Fintype γ] [DecidableEq γ]
    (P F : Finset ℕ) (Dst X : ℕ) (ξ M B : γ → ℕ → ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X) (hFD : ∀ p ∈ F, p.Prime ∧ p ≤ Dst)
    (hSep : ∀ p ∈ F, ∀ q ∈ P, p ≠ q → X < p*q) (hGap : ∀ p ∈ P, X ≤ Dst*p)
    (hOne : 1 ≤ Dst)
    (hBottom : ∀ g d, d ∈ lowerRough P F Dst →
      B g d + divisorCountOn univ
        (baseValue (lowerRough P F Dst) (topRough P Dst X) (ξ g) (M g)) d = M g d)
    (g : γ) (p : ℕ) (hp : p ∈ P) :
    divisorCountOn univ (baseValue (lowerRough P F Dst) (topRough P Dst X) (ξ g) (M g)) p ≤ M g p := by
  classical
  let S := lowerRough P F Dst
  let H := topRough P Dst X
  have pp := (hP p hp).1
  have hpR : Rough P p := ⟨pp.squarefree,by simpa [pp.primeFactors] using hp⟩
  obtain ⟨hNo,hAnti,hPart⟩ := rough_partition_geometry P F Dst X hFD hSep hGap
  obtain ⟨_,_,hS,hNoS⟩ := lower_geometry P F Dst hOne
  rcases hPart p (hP p hp).2 hpR with hs|hh|hf
  · have he := hBottom g p hs
    omega
  · exact (top_base_count S H (ξ g) (M g) Dst p (fun l hl => (hS l hl).1)
      (fun l hl => (hS l hl).2) (fun r hr => (mem_topRough.mp hr).1) hAnti hh).le
  · rw [free_base_count_zero S H (ξ g) (M g) p (hNoS p hf pp) (hNo p hf)]
    exact Nat.zero_le _

theorem R37_assign_actual_reserves
    (t a ε ρ : ℝ) (K : ℕ) (ht : 0 < t) (htmax : t ≤ 2/3) (ha : a < t/2)
    (hε : 0 < ε) (hgap : ε < t/3) (hρ : 0 < ρ) :
    let Ω : ℕ := ⌈1/t⌉₊
    let Bmax := Ω+K+1
    ∀ᶠ X : ℕ in atTop, ∀ (beta tau U Y : ℕ) (tag : Bool) (classes F : Finset ℕ),
      let P := actualRoughPrimes X t
      let Dst := actualDst X ε
      let S := lowerRough P F Dst
      let H := actualRoughTop X t ε
      let M : ↥classes → ℕ → ℕ := fun g => actualClassM beta tau U X Y tag g.val
      let T : ↥classes → ℝ := fun g => classScale X g.val (GreavesMertens.smallPrimeProduct ((X : ℝ)^t))
      (∀ p ∈ F, ActualFreeBand X t p) →
      ∀ (ξ B : ↥classes → ℕ → ℕ) (m : ↥classes → ↥F → ℕ)
        (k : (g : ↥classes) → ActualReserveRows P F Dst X ξ M g → ℕ),
        (∀ g : ↥classes, 0 < g.val ∧ (g.val : ℝ) ≤ (X : ℝ)^a ∧
          ρ*T g/2 ≤ ((∑ p, m g p : ℕ) : ℝ)) →
        (∀ g i, k g i ≤ K+1) →
        (∀ g, (∑ i : ActualReserveRows P F Dst X ξ M g, k g i) = ∑ p, m g p) →
        (∀ g d, d ∈ H → B g d = 0) →
        (∀ g d, d ∈ S → B g d + divisorCountOn univ (baseValue S H (ξ g) (M g)) d = M g d) →
        (∀ g (p : ↥F), B g p.val + m g p = M g p.val) →
        ∃ A : (Σ g : ↥classes, ActualReserveRows P F Dst X ξ M g) → Finset ↥P,
          (∀ i, A i \ alphabetLift P F = canonicalReserveBase P S H ξ M i ∧
            (A i ∩ alphabetLift P F).card = k i.1 i.2) ∧
          (∀ g d, d ≤ X → Rough P d →
            B g d + divisorCountOn (classRows Sigma.fst g)
              (fun i => rowProduct (primeAlphabet P) (A i)) d = M g d) ∧
          (∀ d, X < d → divisorCountOn univ
            (fun i => rowProduct (primeAlphabet P) (A i)) d ≤ 1) := by
  classical
  let Ω : ℕ := ⌈1/t⌉₊
  let Bmax := Ω+K+1
  let c := lowerMertensFactor/t
  have hc : 0 < c := div_pos (Real.exp_pos _) ht
  have hXt : ∀ᶠ X : ℕ in atTop, 2 ≤ (X : ℝ)^t :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop ht).eventually (eventually_ge_atTop 2))
  dsimp only
  filter_upwards [eventually_gt_atTop (1 : ℕ),hXt,
    eventual_actual_rough_geometry t ε ht htmax hε hgap,
    R37_dependent_label_budget Bmax ht htmax ha hρ hc] with X hX hXt hGeometry hBudget
  intro beta tau U Y tag classes F hF ξ B m k hT hK hEq hTop hBot hFree
  let P := actualRoughPrimes X t
  let Dst := actualDst X ε
  let S := lowerRough P F Dst
  let H := actualRoughTop X t ε
  let M : ↥classes → ℕ → ℕ := fun g => actualClassM beta tau U X Y tag g.val
  let V := GreavesMertens.smallPrimeProduct ((X : ℝ)^t)
  let fx := alphabetLift P F
  let val := primeAlphabet P
  let b := canonicalReserveBase P S H ξ M
  obtain ⟨hDst1,hDstX,hTopGap,hFreeGeo⟩ := hGeometry
  have hFP : F ⊆ P := fun p hp => (hFreeGeo p (hF p hp)).1
  have hFD (p : ℕ) (hp : p ∈ F) : p ≤ Dst := (hFreeGeo p (hF p hp)).2.1
  have hSep (p : ℕ) (hp : p ∈ F) (q : ℕ) (hq : q ∈ P) (hne : p ≠ q) : X < p*q :=
    (hFreeGeo p (hF p hp)).2.2 q hq hne
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ X := let h := mem_actualRoughPrimes.mp hp; ⟨h.2.2,h.2.1⟩
  have hFD' (p : ℕ) (hp : p ∈ F) : p.Prime ∧ p ≤ Dst := ⟨(hF p hp).1,hFD p hp⟩
  let e := alphabetFreeEquiv P F hFP
  let m' : ↥classes → ↥fx → ℕ := fun g p => m g (e p)
  have hmSum (g : ↥classes) : (∑ p, m' g p) = ∑ p, m g p :=
    Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hV : c/Real.log (X:ℝ) ≤ V := by
    have hlow : lowerMertensFactor/(t*Real.log (X : ℝ)) ≤ V :=
      (GreavesMertens.smallPrimeProduct_power (show (1:ℝ) < X by exact_mod_cast hX) hXt).1
    dsimp [c]
    rw [div_div]
    exact hlow
  have hShape (i : Σ g, ActualReserveRows P F Dst X ξ M g) :=
    canonical_base_shape P F Dst X hFD' hSep hTopGap hDstX ξ M i
  obtain ⟨D,Mmax,hMmax,hDM,hD,hM,hTot⟩ := hBudget beta tau U Y tag classes fx val m' b
      (fun g => baseValue S H (ξ g) (M g)) V
    (fun p hp => by
      have h := hF p.val ((mem_alphabetLift P F p).mp hp)
      exact ⟨h.1.pos,h.2.1.le⟩)
    (fun p => ⟨(hP p.val p.property).1.pos,(actualRoughPrime_gt_pow p.property).le⟩)
    (fun g p => by have h := hFree g (e p); exact Nat.le_of_add_left_le h.le)
    (fun g p => actual_base_hits_le P F Dst X ξ M B hP hFD' hSep hTopGap hDst1 hBot g p.val p.property)
    (fun g i p => canonicalBase_mem_dvd P (hShape ⟨g,i⟩).2.2.1 (fun p hp => (hP p hp).1) p)
    (fun g => by
      have h := hT g
      refine ⟨h.1,h.2.1,?_⟩
      rw [thresholdClassTotal,hmSum]
      exact h.2.2)
    hV
  apply label_canonical_reserve_plans P F Dst X ξ M B m k Bmax D Mmax hDstX hDst1
    (by dsimp [Bmax]; omega) hMmax hDM hP hFP hFD hSep hTopGap _ _ _ hEq _ hTop hBot hFree
  · intro g i
    have hs := hShape ⟨g,i⟩
    have hc' := canonical_row_card_bound hX ht ⟨hs.1,hs.2.1.trans sdiff_subset⟩ hs.2.2.2
    dsimp [Ω,Bmax] at *
    have := hK g i
    omega
  · intro p
    exact hD (e.symm p)
  · intro p hp
    have he := hM (⟨p,hp⟩ : ↥P)
    change (appear (canonicalReserveBase P S H ξ M) ⟨p,hp⟩).card ≤ Mmax at he
    rw [canonical_base_global_degree P S H ξ M _ (fun p hp => (hP p hp).1)
      (fun i => (hShape i).2.2.1)] at he
    exact he
  · intro g
    have hh := hTot g
    rwa [thresholdClassTotal,hmSum] at hh

end GreavesFinite
#print axioms GreavesFinite.actual_base_hits_le
#print axioms GreavesFinite.R37_assign_actual_reserves
