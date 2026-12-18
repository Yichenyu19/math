import CP20.BlockRoots

/-!
# Exact analytic AS criterion for the actual merged coefficient block
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {m n : ℕ} {u u' g w : K} {a : Fin n → integers K}
variable {Y : ι → PowerSeries K} {H : Finset ι}

theorem paper_merged_pair (hu : ‖u‖ ≤ 1) (ha : ‖vecValue a (u^2)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 44 ≤ m) (he : 2 ∣ m) (hn : 2 ≤ n) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1)
    (hw : g^2 = w) (hΔ : ‖u'-u‖ ≤ ‖g‖)
    (hd : D (J Y 1) H ≠ 0 → ‖D (J Y 1) H‖ = 1)
    (hv : Vseries Y H ≠ 0 → ‖V (J Y 0) (J Y 1) H‖ = 1) :
    (∃ f : (BoxIndex m n → integers K) → K, DiscAnalytic f ∧
      ∀ x, ∀ l : ι → List K, (∀ i ∈ H, (l i).Nodup ∧ (l i).length = 4*m ∧
        ∀ z, z ∈ l i ↔ PairEquation a x (Y i) u u' w g z) →
      f x^2 + f x = (∑ i ∈ H, orient (l i))^2 + ∑ i ∈ H, orient (l i)) ↔
      MergePosition Y H (u'-u) g w := by
  have hr := disc_square hu
  rw [← paper_merged_box (atPosition_cap hr a) (top_unit ha) hr
    hy hc hm he hn hg hg' hw hΔ hd hv,box_iff_every_order]
  have hs (i) (hi : i ∈ H) :=
    pair_enumeration (m:=m) hu ha (hy i hi) (hc i hi) (by omega) he hg hg' hw hΔ
  constructor
  · rintro ⟨f,hf,h⟩
    exact ⟨f,hf,fun x l hl => h x l (fun i hi => (hs i hi x (l i)).mp (hl i hi))⟩
  rintro ⟨f,hf,h⟩
  exact ⟨f,hf,fun x l hl => h x l (fun i hi => (hs i hi x (l i)).mpr (hl i hi))⟩

end CP20.Tate
