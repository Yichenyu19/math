import GreavesRoughGeometry
import GreavesReserves

/-! Replace auxiliary base rows by their actual prime-factor sets,
over the genuine finite rough-prime alphabet. -/
noncomputable section
namespace GreavesReserves
open Finset GreavesLabels
open scoped BigOperators
set_option linter.unusedSectionVars false

def primeAlphabet (P : Finset ℕ) : ↥P ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩

def alphabetLift (P F : Finset ℕ) : Finset ↥P :=
  univ.filter (fun p => p.val ∈ F)

@[simp] theorem mem_alphabetLift (P F : Finset ℕ) (p : ↥P) :
    p ∈ alphabetLift P F ↔ p.val ∈ F := by simp [alphabetLift]

theorem alphabetLift_map (P F : Finset ℕ) (h : F ⊆ P) :
    (alphabetLift P F).map (primeAlphabet P) = F := by
  ext p
  constructor
  · intro hp
    obtain ⟨q,hq,he⟩ := mem_map.mp hp
    rw [← he]
    exact (mem_alphabetLift P F q).mp hq
  · intro hp
    exact mem_map.mpr ⟨⟨p,h hp⟩,(mem_alphabetLift P F ⟨p,h hp⟩).mpr hp,rfl⟩

def alphabetFreeEquiv (P F : Finset ℕ) (hF : F ⊆ P) : ↥(alphabetLift P F) ≃ ↥F where
  toFun p := ⟨p.val.val,(mem_alphabetLift P F p.val).mp p.property⟩
  invFun p := ⟨⟨p.val,hF p.property⟩,(mem_alphabetLift P F ⟨p.val,hF p.property⟩).mpr p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def canonicalBase (P : Finset ℕ) (n : ℕ) : Finset ↥P := alphabetLift P n.primeFactors

theorem canonicalBase_product (P : Finset ℕ) {n : ℕ} (h : Rough P n) :
    rowProduct (primeAlphabet P) (canonicalBase P n) = n := by
  change ∏ q ∈ alphabetLift P n.primeFactors, primeAlphabet P q = n
  calc
    _ = ∏ p ∈ (alphabetLift P n.primeFactors).map (primeAlphabet P), p :=
      (prod_map _ _ (fun p : ℕ => p)).symm
    _ = _ := by rw [alphabetLift_map P n.primeFactors h.2,Nat.prod_primeFactors_of_squarefree h.1]

theorem canonicalBase_card (P : Finset ℕ) {n : ℕ} (h : Rough P n) :
    (canonicalBase P n).card = n.primeFactors.card := by
  rw [← alphabetLift_map P n.primeFactors h.2,card_map]
  rfl

theorem canonicalBase_mem_dvd (P : Finset ℕ) {n : ℕ} (hn : 0 < n)
    (hP : ∀ p ∈ P, p.Prime) (p : ↥P) :
    p ∈ canonicalBase P n ↔ p.val ∣ n := by
  rw [canonicalBase,mem_alphabetLift,Nat.mem_primeFactors]
  simp [hP p.val p.property, hn.ne']

theorem canonicalBase_disjoint (P F : Finset ℕ) {n : ℕ} (h : n.primeFactors ⊆ P \ F) :
    Disjoint (canonicalBase P n) (alphabetLift P F) := by
  apply disjoint_left.mpr
  intro p hp hf
  exact (mem_sdiff.mp (h ((mem_alphabetLift P n.primeFactors p).mp hp))).2
    ((mem_alphabetLift P F p).mp hf)

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

def canonicalReserveBase (P S H : Finset ℕ) (ξ M : γ → ℕ → ℕ)
    (i : Σ g : γ, NewRows S H (ξ g) (M g)) : Finset ↥P :=
  canonicalBase P (baseValue S H (ξ i.1) (M i.1) i.2)

theorem canonical_base_shape (P F : Finset ℕ) (Dst X : ℕ)
    (hFree : ∀ p ∈ F, p.Prime ∧ p ≤ Dst)
    (hSep : ∀ p ∈ F, ∀ q ∈ P, p ≠ q → X < p*q)
    (hGap : ∀ p ∈ P, X ≤ Dst*p)
    (hDst : Dst ≤ X)
    (ξ M : γ → ℕ → ℕ)
    (i : Σ g : γ, NewRows (lowerRough P F Dst) (topRough P Dst X) (ξ g) (M g)) :
    let S := lowerRough P F Dst
    let H := topRough P Dst X
    let v := baseValue S H (ξ i.1) (M i.1) i.2
    Squarefree v ∧ v.primeFactors ⊆ P \ F ∧ 0 < v ∧ v ≤ X := by
  dsimp only
  rcases i with ⟨g,a|a⟩
  · have h := mem_lowerRough.mp a.1.property
    exact ⟨h.2.2.1,h.2.2.2,h.1,h.2.1.trans hDst⟩
  · have h := mem_topRough.mp a.1.property
    refine ⟨h.2.2.1,?_,Nat.pos_of_ne_zero h.2.2.1.ne_zero,h.2.1⟩
    intro p hp
    refine mem_sdiff.mpr ⟨h.2.2.2 hp,?_⟩
    intro hf
    exact (rough_partition_geometry P F Dst X hFree hSep hGap).1 p hf _
      a.1.property (Nat.mem_primeFactors.mp hp).2.1

theorem canonical_base_global_degree (P S H : Finset ℕ) (ξ M : γ → ℕ → ℕ)
    (p : ↥P) (hP : ∀ p ∈ P, p.Prime)
    (hpos : ∀ i : Σ g : γ, NewRows S H (ξ g) (M g),
      0 < baseValue S H (ξ i.1) (M i.1) i.2) :
    (appear (canonicalReserveBase P S H ξ M) p).card =
      ∑ g, divisorCountOn univ (baseValue S H (ξ g) (M g)) p.val := by
  classical
  have he : appear (canonicalReserveBase P S H ξ M) p =
      univ.filter (fun i : (Σ g : γ, NewRows S H (ξ g) (M g)) =>
        p.val ∣ baseValue S H (ξ i.1) (M i.1) i.2) := by
    ext i
    rw [appear, Finset.mem_filter, Finset.mem_filter]
    simp only [mem_univ, true_and, canonicalReserveBase]
    exact canonicalBase_mem_dvd P (hpos i) hP p
  rw [he]
  unfold divisorCountOn
  classical
  let f (i : Σ g : γ, NewRows S H (ξ g) (M g)) :=
    if p.val ∣ baseValue S H (ξ i.1) (M i.1) i.2 then (1 : ℕ) else 0
  rw [card_eq_sum_ones, sum_filter]
  change (∑ i, f i) = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro g hg
  rw [card_eq_sum_ones,sum_filter]

end GreavesReserves
#print axioms GreavesReserves.canonicalBase_product
#print axioms GreavesReserves.canonical_base_shape
#print axioms GreavesReserves.canonical_base_global_degree
