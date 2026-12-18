import CP20.SeparatedPositive

/-!
# One-end separated splitting on the entire original coefficient polydisc
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def SeparatedBoxSplits (a : PowerSeries K) (r : K) (Y : ι → PowerSeries K) (H : Finset ι)
    (m n : ℕ) (g τ : K) : Prop :=
  ∃ f : (BoxIndex m n → integers K) → K, DiscAnalytic f ∧
    ∀ x, ∀ l : ι → List K,
      (∀ i ∈ H, (↑(l i) : Multiset K) = separatedRoots g τ (coefficientBox a r x) m (Y i)) →
      f x^2 + f x = (∑ i ∈ H, orient (l i))^2 + ∑ i ∈ H, orient (l i)

variable {Y : ι → PowerSeries K} {H : Finset ι} {m n : ℕ} {g τ r : K}
variable {a : PowerSeries K} {A : K → ℕ → PowerSeries K}

omit [IsUltrametricDist K] in
theorem separated_roots_congr {B D : ℕ → PowerSeries K} (h : ∀ k ≤ m, B k = D k)
    (g τ : K) (Y : PowerSeries K) :
    separatedRoots g τ B m Y = separatedRoots g τ D m Y := by
  have he : warpCommon g τ B m = warpCommon g τ D m := by
    exact Finset.sum_congr rfl (fun k hk => by rw [h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))])
  rw [separatedRoots,separatedRoots,separatedSeries,separatedSeries,warpBase,warpBase,he]

variable [CompleteSpace K] [IsAlgClosed K] [CharP K 2]

theorem SeparatedBoxSplits.test (h : SeparatedBoxSplits a r Y H m n g τ) (hr : ‖r‖ ≤ 1)
    (hn : 2 ≤ n) (hA : LocalTest A a m) : SeparatedSplits A Y H m g τ := by
  obtain ⟨f,hf,hl⟩ := h
  obtain ⟨P,hP,hp⟩ := hf.line (boxPath hA hr) (boxPath_analytic hA hr)
  refine ⟨P,hP,?_⟩
  intro x hx
  let l := fun i => wildList (separatedSeries g τ (A x) m (Y i)) g m
  refine ⟨l,fun _ _ => rfl,?_⟩
  rw [hp _ hx]
  exact hl _ l (fun i _ => (separated_roots_congr (boxPath_realizes hA hr hn hx) g τ (Y i)).symm)

theorem paper_separated_box (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1) (hr : ‖r‖ ≤ 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hin : Set.InjOn (J Y 0) H) {u : ℕ}
    (hm : 44 ≤ m) (he : 4 ∣ m) (hu : 2^u ∣ m) (hs : 10^5*H.card^2 < 2^u)
    (hn : 2 ≤ n) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ < 1)
    (hv : Vseries Y H ≠ 0 → ‖V (J Y 0) (J Y 1) H‖ = 1)
    (hi' : ∀ i, First (J Y 0) (J Y 1) H i → ‖M (J Y 0) (J Y 1) H i‖ = 1) :
    SeparatedBoxSplits a r Y H m n g τ ↔ SepPermitted Y H m g τ := by
  constructor
  · intro h
    exact separated_required ha ht hy hc hin hm he hu hs hg hg' hτ hv hi' (fun _ hA => h.test hr hn hA)
  intro hp
  let B := fun x : BoxIndex m n → integers K => coefficientBox a r x
  have h1 := separated_polydisc (A:=B) (fun k _ j => box_coeff_analytic ha hr k j)
    (fun x k _ => box_bounded ha hr x k) (box_leading a r) ht hy hc (by omega) he hg hg' hτ hp
  refine ⟨_,h1.disc,?_⟩
  intro x l hl
  let t := fun i => wildList (separatedSeries g τ (B x) m (Y i)) g m
  exact (normalize_eq (separatedOrder (B x) Y H m g τ)).trans
    (orient_sum_perm (u:=t) (v:=l) (fun i hi => (hl i hi).symm))

end CP20.Tate
