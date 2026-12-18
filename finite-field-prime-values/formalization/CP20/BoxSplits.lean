import CP20.BoxPath

/-!
# Artin–Schreier splitting on the whole original free coefficient polydisc
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def BoxSplits (a : PowerSeries K) (r : K) (Y : ι → PowerSeries K) (H : Finset ι)
    (m n : ℕ) (δ g : K) : Prop :=
  ∃ f : (BoxIndex m n → integers K) → K, DiscAnalytic f ∧
    ∀ x, ∃ l : ι → List K,
      (∀ i ∈ H, (↑(l i) : Multiset K) = mergedRoots g δ (coefficientBox a r x) m (Y i)) ∧
      f x^2 + f x = (∑ i ∈ H, orient (l i))^2 + ∑ i ∈ H, orient (l i)

variable [CompleteSpace K] [IsAlgClosed K] [CharP K 2]
variable {Y : ι → PowerSeries K} {H : Finset ι} {m n : ℕ} {g δ r Δ w : K}
variable {a : PowerSeries K} {A : K → ℕ → PowerSeries K}

theorem BoxSplits.test (h : BoxSplits a r Y H m n δ g) (hr : ‖r‖ ≤ 1) (hn : 2 ≤ n)
    (hA : LocalTest A a m) : MergeSplits A Y H m δ g := by
  obtain ⟨f,hf,hl⟩ := h
  obtain ⟨P,hP,hp⟩ := hf.line (boxPath hA hr) (boxPath_analytic hA hr)
  refine ⟨P,hP,?_⟩
  intro x hx
  obtain ⟨l,hl',hz⟩ := hl (boxPath hA hr x)
  refine ⟨l,?_,by rw [hp _ hx];exact hz⟩
  intro i hi
  exact (hl' i hi).trans (merged_roots_congr (boxPath_realizes hA hr hn hx) g δ (Y i))

theorem box_splits (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1) (hr : ‖r‖ ≤ 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1)
    (hδ : ‖δ‖ ≤ 1) (hp : MergePermitted Y H δ g) (n : ℕ) :
    BoxSplits a r Y H m n δ g := by
  let B := fun x : BoxIndex m n → integers K => coefficientBox a r x
  have h1 := merged_polydisc (A:=B) (fun k _ j => box_coeff_analytic ha hr k j)
    (fun x k _ => box_bounded ha hr x k) (box_leading a r) ht hy hc hm he hg hg' hδ hp
  refine ⟨_,h1.disc,?_⟩
  intro x
  exact ⟨fun i => wildList (mergedSeries (g^2) δ (B x) m (Y i)) g (2*m),fun i _ => rfl,
    normalize_eq (mergedOrder (B x) Y H m δ g)⟩

theorem paper_merged_box (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1) (hr : ‖r‖ ≤ 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 44 ≤ m) (he : 2 ∣ m) (hn : 2 ≤ n) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1)
    (hw : g^2 = w) (hΔ : ‖Δ‖ ≤ ‖g‖)
    (hd : D (J Y 1) H ≠ 0 → ‖D (J Y 1) H‖ = 1)
    (hv : Vseries Y H ≠ 0 → ‖V (J Y 0) (J Y 1) H‖ = 1) :
    BoxSplits a r Y H m n (Δ/g) g ↔ MergePosition Y H Δ g w := by
  constructor
  · intro h
    exact (paper_merged_iff ha ht hy hc hm he hg hg' hw hΔ hd hv).mp
      (fun _ hA => h.test hr hn hA)
  intro hp
  have hδ : ‖Δ/g‖ ≤ 1 := by rw [norm_div,div_le_one₀ hg];exact hΔ
  exact box_splits ha ht hr hy hc (by omega) he hg hg' hδ
    ((merge_position_iff hg hg' hw).mp hp) n

end CP20.Tate
