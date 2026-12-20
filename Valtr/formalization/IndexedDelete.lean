import Deletion

/- Sparse global labels. No dense reindexing, bijection, or ordering of
vertices of the convex hull is assumed. The same pairs run over the fixed
ambient index set U × U in the integral and in this deletion estimate. -/
noncomputable section
open Finset
open scoped ENNReal
namespace FX014.IndexedDelete

def shortNext (A : Finset ℕ) (x : ℕ → ℝ) (h : ℝ) (p : ℕ × ℕ) : Prop :=
  p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ x p.2 - x p.1 < h ∧
    ∀ v ∈ A, p.1 < v → ¬ v < p.2

def edges (U A : Finset ℕ) (x : ℕ → ℝ) (h : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact (U ×ˢ U).filter (shortNext A x h)

def covered (B : Finset (ℕ × ℕ)) : Finset ℕ := B.image Prod.fst ∪ B.image Prod.snd

def keep (U A : Finset ℕ) (x : ℕ → ℝ) (h : ℝ) : Finset ℕ := A \ covered (edges U A x h)

theorem card_covered (B : Finset (ℕ × ℕ)) : (covered B).card ≤ 2*B.card := by
  apply (card_union_le _ _).trans
  have h1 := card_image_le (s := B) (f := Prod.fst)
  have h2 := card_image_le (s := B) (f := Prod.snd)
  omega

theorem count (U A : Finset ℕ) (x : ℕ → ℝ) (h : ℝ) :
    A.card ≤ (keep U A x h).card + 2 * (edges U A x h).card := by
  let B := edges U A x h
  have H := card_sdiff_add_card_inter A (covered B)
  have I : (A ∩ covered B).card ≤ (covered B).card := card_le_card inter_subset_right
  have C := card_covered B
  change A.card ≤ (A \ covered B).card + 2 * B.card
  omega

theorem separated (U A : Finset ℕ) (x : ℕ → ℝ) (h : ℝ) (hAU : A ⊆ U)
    (hx : ∀ i ∈ A, ∀ k ∈ A, i ≤ k → x i ≤ x k)
    {i k : ℕ} (hi : i ∈ keep U A x h) (hk : k ∈ keep U A x h) (hik : i < k) :
    h ≤ x k - x i := by
  classical
  have hiA := (mem_sdiff.mp hi).1
  have hkA := (mem_sdiff.mp hk).1
  let after := A.filter (fun v => i < v)
  have hk' : k ∈ after := mem_filter.mpr ⟨hkA, hik⟩
  let j := after.min' ⟨k, hk'⟩
  have hj' : j ∈ after := after.min'_mem _
  have hjA := (mem_filter.mp hj').1
  have hij := (mem_filter.mp hj').2
  have hjk : j ≤ k := after.min'_le k hk'
  by_contra! hs
  have hb : (i,j) ∈ edges U A x h := by
    change (i,j) ∈ (U ×ˢ U).filter _
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨hAU hiA,hAU hjA⟩,hiA,hjA,hij,?_,?_⟩
    · have hm := hx j hjA k hkA hjk
      linarith
    · intro v hv hv'
      have hle : j ≤ v := after.min'_le _ (mem_filter.mpr ⟨hv,hv'⟩)
      exact not_lt_of_ge hle
  have hd : i ∈ covered (edges U A x h) :=
    mem_union_left _ (mem_image.mpr ⟨(i,j), hb, rfl⟩)
  exact (mem_sdiff.mp hi).2 hd

theorem card_edges_eq_sum (U A : Finset ℕ) (x : ℕ → ℝ) (h : ℝ) :
    ((edges U A x h).card : ℝ≥0∞) =
      ∑ p ∈ U ×ˢ U, Set.indicator {p : ℕ × ℕ | shortNext A x h p} (fun _ => (1 : ℝ≥0∞)) p := by
  classical
  simp [edges, Set.indicator, Finset.sum_boole]

#print axioms count
#print axioms separated
#print axioms card_edges_eq_sum
end FX014.IndexedDelete
