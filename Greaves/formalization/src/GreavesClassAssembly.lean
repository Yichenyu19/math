import GreavesLabels
import GreavesCodegree
import GreavesLongDivisors

/-! Reassemble the numbered finite R37 modules without replacing
the unknown label assignment by an assumption. -/

namespace GreavesLabels

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {ι π γ : Type*} [Fintype ι] [Fintype π] [Fintype γ]
  [DecidableEq ι] [DecidableEq π] [DecidableEq γ]

def thresholdClassTotal (free : Finset π) (q : γ → ↥free → ℕ) (g : γ) : ℕ := ∑ p, q g p

def rowProduct (val : π ↪ ℕ) (S : Finset π) : ℕ := ∏ p ∈ S, val p

def divisorCountOn (I : Finset ι) (v : ι → ℕ) (d : ℕ) : ℕ :=
  (I.filter fun i => d ∣ v i).card

private lemma row_edges_card (A : ι → Finset π) (free : Finset π) (I : Finset ι) :
    (fromRows A free I).card = ∑ i ∈ I, (A i ∩ free).card := by
  unfold fromRows
  rw [card_biUnion]
  · simp
  · intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro ⟨a, p⟩ hi hj
    exact hij ((mem_singleton.mp (mem_product.mp hi).1).symm.trans
      (mem_singleton.mp (mem_product.mp hj).1))

private lemma global_degree_eq_class_sum (A : ι → Finset π) (cls : ι → γ) (p : π) :
    (appear A p).card = ∑ g : γ, (inClass A (classRows cls g) p).card := by
  have h := Finset.sum_card_fiberwise_eq_card_filter (appear A p) (univ : Finset γ) cls
  simp only [mem_univ, filter_true] at h
  rw [← h]
  apply sum_congr rfl
  intro g _
  congr 1
  ext i
  simp [appear, inClass, classRows, and_comm]

/-- Finite assignment from exact row/label budgets, not from an assumed
initial label assignment. It keeps all class degrees and gives codegree one. -/
theorem assigned_labels_codegree_one
    (cls : ι → γ) (base : ι → Finset π) (free : Finset π) (k : ι → ℕ) (q : γ → ↥free → ℕ)
    (B D M : ℕ) (hbd : 1 ≤ B) (hmd : 1 ≤ M) (hDM : D ≤ M)
    (hdis : ∀ i, Disjoint (base i) free)
    (hB : ∀ i, (base i).card + k i ≤ B)
    (hD : ∀ p : ↥free, (∑ g, q g p) ≤ D)
    (hM : ∀ p, (appear base p).card ≤ M)
    (hEq : ∀ g, (∑ i ∈ classRows cls g, k i) = thresholdClassTotal free q g)
    (hTot : ∀ i, 2 * B^2 * D * M < thresholdClassTotal free q (cls i)) :
    ∃ A : ι → Finset π,
      (∀ i, A i \ free = base i ∧ (A i ∩ free).card = k i) ∧
      (∀ g (p : ↥free), (inClass A (classRows cls g) p.val).card = q g p) ∧
      (∀ i j p s, p ≠ s → (p ∈ free ∨ s ∈ free) →
        p ∈ A i → s ∈ A i → p ∈ A j → s ∈ A j → i = j) := by
  classical
  have hK : ∀ i, k i ≤ B := fun i => (Nat.le_add_left _ _).trans (hB i)
  have hq : ∀ (g : γ) (p : ↥free), q g p ≤ D := fun g p =>
    (Finset.single_le_sum (fun u _ => Nat.zero_le (q u p)) (mem_univ g)).trans (hD p)
  have hBudget : 2 * B * D ≤ 2 * B^2 * D * M := by
    have hBB : B ≤ B^2 := by simpa [pow_two] using Nat.mul_le_mul_left B hbd
    have h1 := Nat.mul_le_mul_right D (Nat.mul_le_mul_left 2 hBB)
    exact h1.trans (by simpa using Nat.mul_le_mul_left (2*B^2*D) hmd)
  have hsupply : ∀ g, 0 < (∑ p, q g p) → 2 * B * D < ∑ p, q g p := by
    intro g hg
    have hn : (classRows cls g).Nonempty := by
      by_contra h
      have he := Finset.not_nonempty_iff_eq_empty.mp h
      have hE := hEq g
      rw [he, sum_empty] at hE
      unfold thresholdClassTotal at hE
      omega
    obtain ⟨i, hi⟩ := hn
    have hg' : cls i = g := (mem_filter.mp hi).2
    exact hBudget.trans_lt (hg' ▸ hTot i)
  obtain ⟨T, hT, hTC⟩ := simple_labels_in_classes cls k q B D hK hq hEq hsupply
  let emb : ↥free ↪ π := ⟨Subtype.val, Subtype.val_injective⟩
  let L : ι → Finset π := fun i => (T i).map emb
  let A₀ : ι → Finset π := fun i => base i ∪ L i
  have hLf (i : ι) : L i ⊆ free := by
    intro p hp
    obtain ⟨p, _, rfl⟩ := mem_map.mp hp
    exact p.property
  have hbase0 (i : ι) : A₀ i \ free = base i := by
    ext p
    simp only [A₀, mem_sdiff, mem_union]
    constructor
    · rintro ⟨h|h, hf⟩
      · exact h
      · exact False.elim (hf (hLf i h))
    · intro h
      exact ⟨Or.inl h, fun hf => disjoint_left.mp (hdis i) h hf⟩
  have hfree0 (i : ι) : A₀ i ∩ free = L i := by
    ext p
    simp only [A₀, mem_inter, mem_union]
    constructor
    · rintro ⟨h|h, hf⟩
      · exact False.elim (disjoint_left.mp (hdis i) h hf)
      · exact h
    · intro h
      exact ⟨Or.inr h, hLf i h⟩
  have hcard0 (i : ι) : (A₀ i).card ≤ B := by
    have hdis' : Disjoint (base i) (L i) :=
      disjoint_left.mpr fun _ h h' => disjoint_left.mp (hdis i) h (hLf i h')
    calc
      _ = (base i).card + (L i).card := card_union_of_disjoint hdis'
      _ = (base i).card + k i := by simp [L, hT]
      _ ≤ _ := hB i
  have hcounts0 (g : γ) (p : ↥free) : (inClass A₀ (classRows cls g) p.val).card = q g p := by
    rw [← hTC g p]
    apply congrArg Finset.card
    ext i
    have he : p.val ∈ A₀ i ↔ p ∈ T i := by
      rw [← show p.val ∈ A₀ i ∩ free ↔ p.val ∈ A₀ i from by simp [p.property], hfree0 i]
      change emb p ∈ (T i).map emb ↔ p ∈ T i
      exact Finset.mem_map' emb
    simp only [inClass, classRows, mem_filter, mem_univ, true_and, he]
  have hd0 (p : π) (hp : p ∈ free) : (appear A₀ p).card ≤ D := by
    rw [global_degree_eq_class_sum A₀ cls]
    simp_rw [show ∀ g, (inClass A₀ (classRows cls g) p).card = q g ⟨p, hp⟩ from
      fun g => hcounts0 g ⟨p,hp⟩]
    exact hD ⟨p,hp⟩
  have hm0 (p : π) : (appear A₀ p).card ≤ M := by
    by_cases hp : p ∈ free
    · exact (hd0 p hp).trans hDM
    · have he : appear A₀ p = appear base p := by
        ext i
        have h := hbase0 i
        have he' : p ∈ A₀ i ↔ p ∈ base i := by
          rw [← h]
          simp [hp]
        simp [appear, he']
      rw [he]
      exact hM p
  have ht0 (i : ι) : 2 * B^2 * D * M < (fromRows A₀ free (classRows cls (cls i))).card := by
    rw [row_edges_card]
    simpa [hfree0, L, hT, hEq] using hTot i
  obtain ⟨A, hA, hAC, hlong⟩ := maximum_codegree_one A₀ free cls B D M hcard0 hd0 hm0 ht0
  refine ⟨A, ?_, fun g p => (hAC g p.val).trans (hcounts0 g p), hlong⟩
  intro i
  have hbase' := (hA i).2.trans (hbase0 i)
  refine ⟨hbase', ?_⟩
  have h1 := card_sdiff_add_card_inter (A i) free
  have h0 := card_sdiff_add_card_inter (A₀ i) free
  rw [hbase'] at h1
  rw [hbase0 i, hfree0 i, show (L i).card = k i by simp [L, hT]] at h0
  have hcard := (hA i).1
  omega

#print axioms assigned_labels_codegree_one

private lemma product_map_nat (val : π ↪ ℕ) (S : Finset π) :
    (∏ p ∈ S.map val, p) = rowProduct val S := by
  simp [rowProduct]

private lemma mapped_membership (val : π ↪ ℕ) {S : Finset π} {p : π} :
    val p ∈ S.map val ↔ p ∈ S := Finset.mem_map' val

def prescribedFreeCount (val : π ↪ ℕ) (free : Finset π) (q : γ → ↥free → ℕ)
    (g : γ) (d : ℕ) : ℕ := ∑ p : ↥free, if val p.val = d then q g p else 0

/-- R37 label assignment at one threshold: fixed rough bases, exact class
capacities and exact label demands yield actual primes in each row. The output
gives exact short counts and uniform long count ≤ 1. Reconstructed *bulk*
rows are not included in this theorem; those use the separate joint rounding. -/
theorem labeled_rough_rows_counts
    (cls : ι → γ) (base : ι → Finset π) (free : Finset π) (val : π ↪ ℕ)
    (k : ι → ℕ) (q : γ → ↥free → ℕ) (X B D M : ℕ)
    (hbd : 1 ≤ B) (hmd : 1 ≤ M) (hDM : D ≤ M)
    (hprime : ∀ p, (val p).Prime ∧ val p ≤ X)
    (hsep : ∀ p ∈ free, ∀ s, p ≠ s → X < val p * val s)
    (hprod : ∀ i, rowProduct val (base i) ≤ X)
    (hdis : ∀ i, Disjoint (base i) free)
    (hB : ∀ i, (base i).card + k i ≤ B)
    (hD : ∀ p : ↥free, (∑ g, q g p) ≤ D)
    (hM : ∀ p, (appear base p).card ≤ M)
    (hEq : ∀ g, (∑ i ∈ classRows cls g, k i) = thresholdClassTotal free q g)
    (hTot : ∀ i, 2 * B^2 * D * M < thresholdClassTotal free q (cls i)) :
    ∃ A : ι → Finset π,
      (∀ i, A i \ free = base i ∧ (A i ∩ free).card = k i) ∧
      (∀ g (p : ↥free), (inClass A (classRows cls g) p.val).card = q g p) ∧
      (∀ g d, 0 < d → d ≤ X →
        divisorCountOn (classRows cls g) (fun i => rowProduct val (A i)) d =
          divisorCountOn (classRows cls g) (fun i => rowProduct val (base i)) d +
            prescribedFreeCount val free q g d) ∧
      (∀ d, X < d → divisorCountOn univ (fun i => rowProduct val (A i)) d ≤ 1) := by
  classical
  obtain ⟨A, hA, hclass, hcode⟩ :=
    assigned_labels_codegree_one cls base free k q B D M hbd hmd hDM hdis hB hD hM hEq hTot
  let P : ι → Finset ℕ := fun i => (A i).map val
  let G : Finset ℕ := free.map val
  have hPb (i : ι) : P i \ G = (base i).map val := by
    simpa only [P, G, Finset.map_sdiff] using congrArg (fun S => S.map val) (hA i).1
  have hPs (i : ι) (n : ℕ) (hn : n ∈ P i) : n.Prime ∧ n ≤ X := by
    obtain ⟨p, _, rfl⟩ := mem_map.mp hn
    exact hprime p
  have hGs (n : ℕ) (hn : n ∈ G) : n.Prime := by
    obtain ⟨p, _, rfl⟩ := mem_map.mp hn
    exact (hprime p).1
  have hGsS (i : ι) (n : ℕ) (_hn : n ∈ P i) (hf : n ∈ G) (m : ℕ) (hm : m ∈ P i)
      (hneq : n ≠ m) : X < n * m := by
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hf
    obtain ⟨s, _, rfl⟩ := mem_map.mp hm
    exact hsep p hp s (fun e => hneq (congrArg val e))
  have hmap (d : ℕ) (hdX : d ≤ X) (i : ι) :
      (d ∣ rowProduct val (A i)) ↔
        if d ∈ G then d ∈ P i else d ∣ rowProduct val (base i) := by
    have h := short_divisor_hit_iff (P i) G X d
      (fun n hn => (hPs i n hn).1) hGs (hGsS i) hdX
    simpa only [P, hPb i, product_map_nat] using h
  refine ⟨A, hA, hclass, ?_, ?_⟩
  · intro g d _ hdX
    by_cases hd : d ∈ G
    · obtain ⟨p, hp, rfl⟩ := mem_map.mp hd
      let p' : ↥free := ⟨p,hp⟩
      have hT : divisorCountOn (classRows cls g) (fun i => rowProduct val (A i)) (val p) = q g p' := by
        rw [← hclass g p']
        unfold divisorCountOn
        apply congrArg Finset.card
        ext i
        simp only [inClass, mem_filter]
        rw [hmap _ hdX i, ite_eq_left hd]
        simp only [P, mapped_membership, p']
      have hbzero : divisorCountOn (classRows cls g) (fun i => rowProduct val (base i)) (val p) = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have hdiv : val p ∣ rowProduct val (base i) := (mem_filter.mp hi).2
        let S := (base i).map val
        have hSpr (n : ℕ) (hn : n ∈ S) : n.Prime := by
          obtain ⟨s, _, rfl⟩ := mem_map.mp hn
          exact (hprime s).1
        have hprodpos : (rowProduct val (base i)) ≠ 0 :=
          prod_ne_zero_iff.mpr (fun s _ => (hprime s).1.ne_zero)
        have hpf := Nat.mem_primeFactors.mpr ⟨(hprime p).1, hdiv, hprodpos⟩
        rw [← product_map_nat, Nat.primeFactors_prod hSpr] at hpf
        exact disjoint_left.mp (hdis i) (mapped_membership val |>.mp hpf) hp
      have hq' : prescribedFreeCount val free q g (val p) = q g p' := by
        unfold prescribedFreeCount
        rw [Finset.sum_eq_single p']
        · simp [p']
        · intro s _ hs
          have hne : val s.val ≠ val p := fun h => hs (Subtype.ext (val.injective h))
          simp [hne]
        · simp
      rw [hT, hbzero, hq', zero_add]
    · have hqzero : prescribedFreeCount val free q g d = 0 := by
        unfold prescribedFreeCount
        apply Finset.sum_eq_zero
        intro p _
        have hne : val p.val ≠ d := fun h => hd (mem_map.mpr ⟨p.val, p.property, h⟩)
        simp [hne]
      rw [hqzero, add_zero]
      unfold divisorCountOn
      apply congrArg Finset.card
      ext i
      simp only [mem_filter]
      rw [hmap _ hdX i, ite_eq_right hd]
  · intro d hd
    have hp' (i : ι) : (∏ n ∈ P i \ G, n) ≤ X := by
      rw [hPb i, product_map_nat]
      exact hprod i
    have hc' (i j : ι) (n m : ℕ) (hnm : n ≠ m) (hfree : n ∈ G ∨ m ∈ G)
        (hni : n ∈ P i) (hmi : m ∈ P i) (hnj : n ∈ P j) (hmj : m ∈ P j) : i = j := by
      obtain ⟨p, hpi, rfl⟩ := mem_map.mp hni
      obtain ⟨s, hsi, rfl⟩ := mem_map.mp hmi
      exact hcode i j p s (fun e => hnm (congrArg val e))
        (hfree.imp (mapped_membership val).mp (mapped_membership val).mp) hpi hsi
        ((mapped_membership val).mp hnj) ((mapped_membership val).mp hmj)
    simpa only [divisorCountOn, P, product_map_nat] using
      long_divisor_at_most_one P G X hPs hp' hc' d hd

/-- Each numerical row produced by the assembly is positive and squarefree,
and its prime divisors are exactly the injectively encoded labels. -/
theorem rowProduct_shape (val : π ↪ ℕ) (S : Finset π)
    (hprime : ∀ p ∈ S, (val p).Prime) :
    0 < rowProduct val S ∧ Squarefree (rowProduct val S) ∧
      (rowProduct val S).primeFactors = S.map val := by
  have hP : ∀ n ∈ S.map val, Nat.Prime n := by
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hn
    exact hprime p hp
  have hs : Squarefree (rowProduct val S) := by
    rw [← product_map_nat]
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (hP p hp).squarefree)
    simp only [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq
  refine ⟨Nat.pos_of_ne_zero hs.ne_zero, hs, ?_⟩
  rw [← product_map_nat, Nat.primeFactors_prod hP]

#print axioms labeled_rough_rows_counts
#print axioms rowProduct_shape

end GreavesLabels

#print axioms GreavesLabels.row_edges_card

#print axioms GreavesLabels.global_degree_eq_class_sum

#print axioms GreavesLabels.product_map_nat

#print axioms GreavesLabels.mapped_membership
