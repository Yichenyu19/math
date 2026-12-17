import GreavesBracketArithmetic

/-! The exact coefficient arrays are small and supported on short,
squarefree products of the permitted primes. -/
noncomputable section
namespace GreavesBracket
open Finset GreavesFinite
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {J : Type*} [Fintype J] [DecidableEq J]

theorem base_subset (A : J → Finset ℕ) (k : J → ℕ) (i : J) (S : Finset ℕ) :
    S ∈ baseChoice A k i → S ⊆ A i := through_sub

theorem base_card (A : J → Finset ℕ) (k : J → ℕ) (i : J) (S : Finset ℕ)
    (h : S ∈ baseChoice A k i) : S.card ≤ 2*k i+2 := by
  have hh := through_card h
  omega

theorem gap_sub_base (A : J → Finset ℕ) (k : J → ℕ) (j i : J) :
    gapChoice A k j i ⊆ baseChoice A k i := by
  intro S hS
  by_cases h : i = j
  · subst i
    simp [gapChoice] at hS
    exact mem_biUnion.mpr ⟨2*k j+2,mem_range.mpr (by omega),mem_powersetCard.mpr hS⟩
  · simpa [gapChoice,h] using hS

theorem support_packCoeffs_subset (T T' : J → Finset (Finset ℕ))
    (h : ∀ i, T i ⊆ T' i) :
    (packCoeffs T).support ⊆ (Fintype.piFinset T').image packMod := by
  intro n hn
  obtain ⟨S,hS,rfl⟩ := mem_image.mp (plonk_support (Fintype.piFinset T) packMod packSign hn)
  exact mem_image.mpr ⟨S,Fintype.mem_piFinset.mpr (fun i => h i ((Fintype.mem_piFinset.mp hS) i)),rfl⟩

theorem packCoeffs_abs_bound (A : J → Finset ℕ) (T : J → Finset (Finset ℕ))
    (hSub : ∀ i S, S ∈ T i → S ⊆ A i)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hP : ∀ i p, p ∈ A i → p.Prime) (n : ℕ) :
    |packCoeffs T n| ≤ 1 := by
  apply plonk_abs_bound _ _ _ _ (packMod_injOn A T hSub hDis hP) (by norm_num)
  intro S hS
  unfold packSign
  simp [abs_prod,abs_pow]

theorem bracketCoeffs_abs_bound (A : J → Finset ℕ) (k : J → ℕ)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hP : ∀ i p, p ∈ A i → p.Prime) (n : ℕ) :
    |upperCoeffs A k n| ≤ 1 ∧ |lowerCoeffs A k n| ≤ (Fintype.card J : ℝ)+1 := by
  have hU := packCoeffs_abs_bound A (baseChoice A k) (base_subset A k) hDis hP n
  refine ⟨hU,?_⟩
  have hG (j : J) := packCoeffs_abs_bound A (gapChoice A k j)
    (fun i S hS => base_subset A k i S (gap_sub_base A k j i hS)) hDis hP n
  rw [lowerCoeffs,Finsupp.sub_apply,Finsupp.finsetSum_apply]
  have hg := abs_sum_le_sum_abs (fun j => packCoeffs (gapChoice A k j) n) univ
  have hgg : ∑ j, |packCoeffs (gapChoice A k j) n| ≤ Fintype.card J := by
    simpa using sum_le_sum (s := (univ : Finset J)) (f := fun j => |packCoeffs (gapChoice A k j) n|)
      (g := fun _ => (1 : ℝ)) (fun j _ => hG j)
  have hU' : |upperCoeffs A k n| ≤ 1 := hU
  calc
    _ ≤ |upperCoeffs A k n| + |∑ j, packCoeffs (gapChoice A k j) n| := by
      simpa only [sub_eq_add_neg,abs_neg] using
        abs_add_le (upperCoeffs A k n) (-(∑ j, packCoeffs (gapChoice A k j) n))
    _ ≤ _ := by linarith only [hU',hg,hgg]

theorem bracketCoeffs_support (A : J → Finset ℕ) (k : J → ℕ) :
    (upperCoeffs A k).support ∪ (lowerCoeffs A k).support ⊆
      (Fintype.piFinset (baseChoice A k)).image packMod := by
  intro d hd
  by_contra hn
  have hu : upperCoeffs A k d = 0 := Finsupp.notMem_support_iff.mp (fun h =>
    hn (support_packCoeffs_subset (baseChoice A k) (baseChoice A k) (fun _ => Subset.rfl) h))
  have hg (j : J) : packCoeffs (gapChoice A k j) d = 0 := Finsupp.notMem_support_iff.mp (fun h =>
    hn (support_packCoeffs_subset (gapChoice A k j) (baseChoice A k) (gap_sub_base A k j) h))
  have hl : lowerCoeffs A k d = 0 := by simp [lowerCoeffs,hu,hg]
  simp [Finsupp.mem_support_iff,hu,hl] at hd

/-- Support exponent is the sum of the band budgets, not the number of
bands times the largest band endpoint. -/
theorem bracketCoeffs_location (A : J → Finset ℕ) (k : J → ℕ)
    (X : ℝ) (hX : 1 ≤ X) (e : J → ℝ) (he : ∀ i, 0 ≤ e i)
    (hP : ∀ i p, p ∈ A i → p.Prime) (hBand : ∀ i p, p ∈ A i → (p : ℝ) ≤ X^(e i))
    {d : ℕ} (hd : d ∈ (upperCoeffs A k).support ∪ (lowerCoeffs A k).support) :
    0 < d ∧ (d : ℝ) ≤ X^(∑ i, ((2*k i+2 : ℕ) : ℝ)*e i) := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp (bracketCoeffs_support A k hd)
  have hM i := (Fintype.mem_piFinset.mp hS) i
  have hs' i := base_subset A k i (S i) (hM i)
  have hsCard i := base_card A k i (S i) (hM i)
  have hx0 : 0 < X := zero_lt_one.trans_le hX
  constructor
  · exact Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun i _ =>
      prod_ne_zero_iff.mpr fun p hp => (hP i p (hs' i hp)).ne_zero)
  · unfold packMod
    push_cast
    rw [Real.rpow_sum_of_pos hx0]
    apply prod_le_prod₀ (fun i _ => prod_nonneg fun _ _ => by positivity)
    intro i hi
    calc
      _ ≤ ∏ _ ∈ S i,X^(e i) := prod_le_prod₀ (fun _ _ => by positivity) (fun p hp => hBand i p (hs' i hp))
      _ = X^((e i)*(S i).card) := by rw [prod_const,← Real.rpow_natCast,← Real.rpow_mul hx0.le]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hX
        (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsCard i) (he i))

theorem bracketCoeffs_primeFactors (A : J → Finset ℕ) (k : J → ℕ)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hP : ∀ i p, p ∈ A i → p.Prime) {d : ℕ}
    (hd : d ∈ (upperCoeffs A k).support ∪ (lowerCoeffs A k).support) :
    d.primeFactors ⊆ packUnion A := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp (bracketCoeffs_support A k hd)
  have hs' i := base_subset A k i (S i) ((Fintype.mem_piFinset.mp hS) i)
  rw [pack_modulus_primeFactors A S hs' hDis hP]
  intro p hp
  obtain ⟨i,hi⟩ := packUnion_mem.mp hp
  exact packUnion_mem.mpr ⟨i,hs' i hi⟩

/-- The emitted finite coefficient table uses the exact class-test format. -/
theorem plonk_support_self (cfs : TestCoeffs) : plonk cfs.support id cfs = cfs := by
  ext n
  by_cases hn : n ∈ cfs.support
  · exact plonk_apply_injOn _ _ _ (fun _ _ _ _ h => h) hn
  · have h : n ∉ (plonk cfs.support id cfs).support := fun h =>
      hn (by simpa using plonk_support cfs.support id cfs h)
    rw [Finsupp.notMem_support_iff.mp h,Finsupp.notMem_support_iff.mp hn]

end GreavesBracket
#print axioms GreavesBracket.bracketCoeffs_abs_bound
#print axioms GreavesBracket.bracketCoeffs_location
#print axioms GreavesBracket.bracketCoeffs_primeFactors
#print axioms GreavesBracket.plonk_support_self
