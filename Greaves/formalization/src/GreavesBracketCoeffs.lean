import GreavesBandBracket
import GreavesClassSupport

/-! Explicit arithmetic coefficients for the genuine two-sided sieve.
No assumption about their eval or their reciprocal means is needed. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace GreavesBracket
open Finset GreavesFinite
open scoped BigOperators

def through (A : Finset ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  (range k).biUnion (fun j => A.powersetCard j)

theorem through_sub {A S : Finset ℕ} {k : ℕ} (h : S ∈ through A k) : S ⊆ A := by
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
  exact (mem_powersetCard.mp hj).1

theorem through_card {A S : Finset ℕ} {k : ℕ} (h : S ∈ through A k) : S.card < k := by
  obtain ⟨j,hj,hS⟩ := mem_biUnion.mp h
  rw [(mem_powersetCard.mp hS).2]
  exact mem_range.mp hj

theorem trunc_through (A : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :
    trunc A w k = ∑ S ∈ through A k, (-1 : ℝ)^S.card * ∏ p ∈ S,w p := by
  unfold trunc through
  rw [sum_biUnion]
  · apply sum_congr rfl
    intro j hj
    rw [elem,mul_sum]
    apply sum_congr rfl
    intro S hS
    rw [(mem_powersetCard.mp hS).2]
  · intro a ha b hb hne
    apply disjoint_left.mpr
    intro S h₁ h₂
    exact hne ((mem_powersetCard.mp h₁).2.symm.trans (mem_powersetCard.mp h₂).2)

variable {J : Type*} [Fintype J] [DecidableEq J]

def packUnion (S : J → Finset ℕ) : Finset ℕ :=
  univ.biUnion S

def packMod (S : J → Finset ℕ) : ℕ := ∏ i, ∏ p ∈ S i,p

def packSign (S : J → Finset ℕ) : ℝ := ∏ i, (-1 : ℝ)^(S i).card

theorem pack_pairwise (A S : J → Finset ℕ) (hSub : ∀ i, S i ⊆ A i)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    (↑(univ : Finset J) : Set J).PairwiseDisjoint S := by
  intro i _ j _ hij
  exact Disjoint.mono (hSub i) (hSub j) (hDis hij)

theorem packMod_eq_union (A S : J → Finset ℕ) (hSub : ∀ i, S i ⊆ A i)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j))) :
    packMod S = ∏ p ∈ packUnion S,p := by
  exact (prod_biUnion (pack_pairwise A S hSub hDis)).symm

theorem packUnion_mem {S : J → Finset ℕ} {p : ℕ} : p ∈ packUnion S ↔ ∃ i, p ∈ S i := by
  simp [packUnion]

theorem pack_modulus_primeFactors (A S : J → Finset ℕ) (hSub : ∀ i, S i ⊆ A i)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hP : ∀ i p, p ∈ A i → p.Prime) :
    (packMod S).primeFactors = packUnion S := by
  rw [packMod_eq_union A S hSub hDis]
  apply Nat.primeFactors_prod
  intro p hp
  obtain ⟨i,hi⟩ := packUnion_mem.mp hp
  exact hP i p (hSub i hi)

theorem pack_restrict (A S : J → Finset ℕ) (hSub : ∀ i, S i ⊆ A i)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j))) (i : J) :
    S i = packUnion S ∩ A i := by
  ext p
  constructor
  · intro h
    exact mem_inter.mpr ⟨packUnion_mem.mpr ⟨i,h⟩, hSub i h⟩
  · intro h
    obtain ⟨⟨j,hj⟩,hi⟩ := And.intro (packUnion_mem.mp (mem_inter.mp h).1) (mem_inter.mp h).2
    by_cases he : j = i
    · exact he ▸ hj
    · exact False.elim ((disjoint_left.mp (hDis he)) (hSub j hj) hi)

theorem packMod_injOn (A : J → Finset ℕ) (T : J → Finset (Finset ℕ))
    (hSub : ∀ i S, S ∈ T i → S ⊆ A i)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hP : ∀ i p, p ∈ A i → p.Prime) :
    Set.InjOn (packMod (J := J)) (↑(Fintype.piFinset T) : Set (J → Finset ℕ)) := by
  intro S hS R hR he
  have hs' i := hSub i (S i) ((Fintype.mem_piFinset.mp hS) i)
  have hr' i := hSub i (R i) ((Fintype.mem_piFinset.mp hR) i)
  have hup : packUnion S = packUnion R := by
    rw [← pack_modulus_primeFactors A S hs' hDis hP, ← pack_modulus_primeFactors A R hr' hDis hP,he]
  funext i
  rw [pack_restrict A S hs' hDis i,pack_restrict A R hr' hDis i,hup]

def packCoeffs (T : J → Finset (Finset ℕ)) : TestCoeffs :=
  plonk (Fintype.piFinset T) packMod packSign

theorem pack_coeffs_form (A : J → Finset ℕ) (T : J → Finset (Finset ℕ))
    (hSub : ∀ i S, S ∈ T i → S ⊆ A i)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hP : ∀ i p, p ∈ A i → p.Prime) (score f : ℕ → ℝ)
    (hScore : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → score (∏ p ∈ S,p) = ∏ p ∈ S,f p) :
    weightEval (packCoeffs T) score =
      ∏ i, ∑ S ∈ T i, (-1 : ℝ)^S.card * ∏ p ∈ S,f p := by
  rw [packCoeffs,weightEval_plonk,prod_univ_sum]
  apply sum_congr rfl
  intro S hS
  have hs' i := hSub i (S i) ((Fintype.mem_piFinset.mp hS) i)
  have hh (p : ℕ) (hp : p ∈ packUnion S) : p.Prime := by
    obtain ⟨i,hi⟩ := packUnion_mem.mp hp
    exact hP i p (hs' i hi)
  rw [packSign,packMod_eq_union A S hs' hDis,hScore _ hh,packUnion,
    prod_biUnion (pack_pairwise A S hs' hDis),prod_mul_distrib]

theorem prod_dvd_iff {S : Finset ℕ} (hP : ∀ p ∈ S, p.Prime) (v : ℕ) :
    (∏ p ∈ S,p) ∣ v ↔ ∀ p ∈ S, p ∣ v := by
  by_cases h : v = 0
  · simp [h]
  · have he := Nat.primeFactors_prod hP
    rw [← he,Nat.prod_primeFactors_dvd_iff h,he]
    exact ⟨fun hh p hp => (Nat.mem_primeFactors.mp (hh hp)).2.1,
      fun hh p hp => Nat.mem_primeFactors.mpr ⟨hP p hp,hh p hp,h⟩⟩

theorem point_score (v : ℕ) (S : Finset ℕ) (hP : ∀ p ∈ S, p.Prime) :
    oneIf ((∏ p ∈ S,p) ∣ v) = ∏ p ∈ S, oneIf (p ∣ v) := by
  by_cases h : ∀ p ∈ S, p ∣ v
  · rw [oneIf_of_true ((prod_dvd_iff hP v).mpr h),Finset.prod_congr rfl (g := fun _ => (1 : ℝ))]
    · simp
    · intro p hp
      exact oneIf_of_true (h p hp)
  · push Not at h
    obtain ⟨p,hp,hd⟩ := h
    rw [oneIf_of_false (fun h => hd ((prod_dvd_iff hP v).mp h p hp)),
      ← prod_erase_mul _ _ hp,oneIf_of_false hd,mul_zero]

theorem mean_score (S : Finset ℕ) (_ : ∀ p ∈ S, p.Prime) :
    (1 : ℝ)/↑(∏ p ∈ S,p) = ∏ p ∈ S,(1 : ℝ)/(p : ℝ) := by
  rw [Nat.cast_prod]
  simp [one_div,prod_inv_distrib]

def baseChoice (A : J → Finset ℕ) (k : J → ℕ) (i : J) : Finset (Finset ℕ) :=
  through (A i) (2*k i+3)

def gapChoice (A : J → Finset ℕ) (k : J → ℕ) (j i : J) : Finset (Finset ℕ) :=
  if i = j then (A i).powersetCard (2*k i+2) else baseChoice A k i

def upperCoeffs (A : J → Finset ℕ) (k : J → ℕ) : TestCoeffs :=
  packCoeffs (baseChoice A k)

def lowerCoeffs (A : J → Finset ℕ) (k : J → ℕ) : TestCoeffs :=
  upperCoeffs A k - ∑ j, packCoeffs (gapChoice A k j)

theorem upper_expansion (A : J → Finset ℕ) (k : J → ℕ)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j))) (hP : ∀ i p, p ∈ A i → p.Prime)
    (score f : ℕ → ℝ)
    (hScore : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → score (∏ p ∈ S,p) = ∏ p ∈ S,f p) :
    weightEval (upperCoeffs A k) score = ∏ i, upper (A i) f (k i) := by
  rw [upperCoeffs,pack_coeffs_form A (baseChoice A k) (fun _ _ => through_sub) hDis hP score f hScore]
  apply prod_congr rfl
  intro i hi
  exact (trunc_through (A i) f (2*k i+3)).symm

theorem gap_expansion (A : J → Finset ℕ) (k : J → ℕ) (j : J)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j))) (hP : ∀ i p, p ∈ A i → p.Prime)
    (score f : ℕ → ℝ)
    (hScore : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → score (∏ p ∈ S,p) = ∏ p ∈ S,f p) :
    weightEval (packCoeffs (gapChoice A k j)) score =
      elem (A j) f (2*k j+2) * ∏ i ∈ univ.erase j, upper (A i) f (k i) := by
  have hSub : ∀ i S, S ∈ gapChoice A k j i → S ⊆ A i := by
    intro i S hS
    by_cases hij : i = j
    · have h : S ∈ (A i).powersetCard (2*k i+2) := by simpa [gapChoice,hij] using hS
      exact (mem_powersetCard.mp h).1
    · exact through_sub (by simpa [gapChoice,hij,baseChoice] using hS)
  rw [pack_coeffs_form A _ hSub hDis hP score f hScore,
    ← prod_erase_mul _ _ (mem_univ j),mul_comm]
  congr 1
  · simp only [gapChoice]
    have he : (-1 : ℝ)^(2*k j+2) = 1 := by rw [show 2*k j+2 = 2*(k j+1) by omega,pow_mul]; norm_num
    apply sum_congr rfl
    intro S hS
    simp [(mem_powersetCard.mp hS).2,he]
  · apply prod_congr rfl
    intro i hi
    rw [gapChoice,ite_eq_right (mem_erase.mp hi).1]
    exact (trunc_through (A i) f (2*k i+3)).symm

theorem lower_expansion (A : J → Finset ℕ) (k : J → ℕ)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j))) (hP : ∀ i p, p ∈ A i → p.Prime)
    (score f : ℕ → ℝ)
    (hScore : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → score (∏ p ∈ S,p) = ∏ p ∈ S,f p) :
    weightEval (lowerCoeffs A k) score =
      (∏ i, upper (A i) f (k i)) -
      correction univ (fun i => upper (A i) f (k i)) (fun i => elem (A i) f (2*k i+2)) := by
  unfold lowerCoeffs weightEval
  rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _)]
  change weightEval (upperCoeffs A k) score -
    (∑ j, packCoeffs (gapChoice A k j)).sum (fun a c => c*score a) = _
  rw [upper_expansion A k hDis hP score f hScore,
    ← Finsupp.sum_finsetSum_index (h_zero := fun _ => zero_mul _) (h_add := fun _ _ _ => add_mul _ _ _)]
  unfold correction
  congr 1
  exact sum_congr rfl (fun j hj => gap_expansion A k j hDis hP score f hScore)

end GreavesBracket
#print axioms GreavesBracket.packMod_injOn
#print axioms GreavesBracket.upper_expansion
#print axioms GreavesBracket.lower_expansion
