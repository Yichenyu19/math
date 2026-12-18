import CP20.BoxSplits

/-!
# Independence of the Artin–Schreier splitting test from all root orderings
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Roots
variable {K ι : Type} [NontriviallyNormedField K] [CharP K 2]

theorem orient_perm {l t : List K} (h : l.Perm t) :
    orient l ^ 2 + orient l = orient t ^ 2 + orient t := by
  unfold orient
  rw [pairs_sq,pairs_sq,← pairs_add,← pairs_add]
  apply pairs_comm_perm _ h
  intro x y
  by_cases he : x = y
  · rw [he]
  have h' : entry x y = 1 + entry y x := by
    rw [← entry_swap he,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [h',CharTwo.add_sq,one_pow,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add]

theorem orient_sum_perm {H : Finset ι} {u v : ι → List K}
    (h : ∀ i ∈ H, (↑(u i) : Multiset K) = ↑(v i)) :
    (∑ i ∈ H, orient (u i))^2 + ∑ i ∈ H, orient (u i) =
    (∑ i ∈ H, orient (v i))^2 + ∑ i ∈ H, orient (v i) := by
  have hh (f : ι → K) : (∑ i ∈ H, f i)^2 = ∑ i ∈ H, f i^2 := map_sum (frobenius K 2) _ _
  simp only [hh,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i hi => orient_perm (Multiset.coe_eq_coe.mp (h i hi)))

theorem box_iff_every_order [IsUltrametricDist K] (a : PowerSeries K) (r : K) (Y : ι → PowerSeries K)
    (H : Finset ι) (m n : ℕ) (δ g : K) :
    BoxSplits a r Y H m n δ g ↔
      ∃ f : (BoxIndex m n → integers K) → K, DiscAnalytic f ∧
        ∀ x, ∀ l : ι → List K,
          (∀ i ∈ H, (↑(l i) : Multiset K) = mergedRoots g δ (coefficientBox a r x) m (Y i)) →
          f x^2 + f x = (∑ i ∈ H, orient (l i))^2 + ∑ i ∈ H, orient (l i) := by
  constructor
  · rintro ⟨f,hf,h⟩
    refine ⟨f,hf,?_⟩
    intro x l hl
    obtain ⟨u,hu,he⟩ := h x
    exact he.trans (orient_sum_perm (fun i hi => (hu i hi).trans (hl i hi).symm))
  rintro ⟨f,hf,h⟩
  refine ⟨f,hf,?_⟩
  intro x
  let l := fun i => wildList (mergedSeries (g^2) δ (coefficientBox a r x) m (Y i)) g (2*m)
  exact ⟨l,fun _ _ => rfl,h x l (fun _ _ => rfl)⟩

end CP20.Tate
