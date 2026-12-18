import CP20.SinglePositive

/-!
# Singleton splitting on the entire original coefficient polydisc
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def SingleBoxSplits (a : PowerSeries K) (r : K) (Y : ι → PowerSeries K) (H : Finset ι)
    (m n : ℕ) (g : K) : Prop :=
  ∃ f : (BoxIndex m n → integers K) → K, DiscAnalytic f ∧
    ∀ x, ∀ l : ι → List K,
      (∀ i ∈ H, (↑(l i) : Multiset K) = singleRoots g (coefficientBox a r x) m (Y i)) →
      f x^2 + f x = (∑ i ∈ H, orient (l i))^2 + ∑ i ∈ H, orient (l i)

variable {Y : ι → PowerSeries K} {H : Finset ι} {m n : ℕ} {g r : K}
variable {a : PowerSeries K} {A : K → ℕ → PowerSeries K}

omit [IsUltrametricDist K] in
theorem single_roots_congr {B D : ℕ → PowerSeries K} (h : ∀ k ≤ m, B k = D k)
    (g : K) (Y : PowerSeries K) :
    singleRoots g B m Y = singleRoots g D m Y := by
  have he : commonSeries (g^2) B Polynomial.X m = commonSeries (g^2) D Polynomial.X m := by
    exact Finset.sum_congr rfl (fun k hk => by rw [h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))])
  rw [singleRoots,singleRoots,singleSeries,singleSeries,he]

variable [CompleteSpace K] [IsAlgClosed K] [CharP K 2]

theorem SingleBoxSplits.test (h : SingleBoxSplits a r Y H m n g) (hr : ‖r‖ ≤ 1)
    (hn : 2 ≤ n) (hA : LocalTest A a m) : SingleSplits A Y H m g := by
  obtain ⟨f,hf,hl⟩ := h
  obtain ⟨P,hP,hp⟩ := hf.line (boxPath hA hr) (boxPath_analytic hA hr)
  refine ⟨P,hP,?_⟩
  intro x hx
  let l := fun i => wildList (singleSeries (g^2) (A x) m (Y i)) g m
  refine ⟨l,fun _ _ => rfl,?_⟩
  rw [hp _ hx]
  exact hl _ l (fun i _ => (single_roots_congr (boxPath_realizes hA hr hn hx) g (Y i)).symm)

theorem paper_single_box (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1) (hr : ‖r‖ ≤ 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 44 ≤ m) (he : 4 ∣ m) (hn : 2 ≤ n) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1)
    (hv : Vseries Y H ≠ 0 → ‖V (J Y 0) (J Y 1) H‖ = 1) :
    SingleBoxSplits a r Y H m n g ↔ Vseries Y H = 0 := by
  constructor
  · intro h
    exact single_necessity ha ht hy hc hm he hg hg' hv (fun _ hA => h.test hr hn hA)
  intro hp
  let B := fun x : BoxIndex m n → integers K => coefficientBox a r x
  have h1 := single_polydisc (A:=B) (fun k _ j => box_coeff_analytic ha hr k j)
    (fun x k _ => box_bounded ha hr x k) (box_leading a r) ht hy hc (by omega) he hg hg' hp
  refine ⟨_,h1.disc,?_⟩
  intro x l hl
  let t := fun i => wildList (singleSeries (g^2) (B x) m (Y i)) g m
  exact (normalize_eq (singleOrder (B x) Y H m g)).trans
    (orient_sum_perm (u:=t) (v:=l) (fun i hi => (hl i hi).symm))

end CP20.Tate
