import CP20.SingleRoots

/-!
# Exact analytic AS criterion for the actual singleton coefficient block
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {m n : ℕ} {u w : K} {a : Fin n → integers K}
variable {Y : ι → PowerSeries K} {H : Finset ι}

theorem paper_singleton (hu : ‖u‖ ≤ 1) (ha : ‖vecValue a (u^2)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 44 ≤ m) (he : 4 ∣ m) (hn : 2 ≤ n) (hw : 0 < ‖w‖) (hw' : ‖w‖ < 1)
    (hv : Vseries Y H ≠ 0 → ‖V (J Y 0) (J Y 1) H‖ = 1) :
    (∃ f : (BoxIndex m n → integers K) → K, DiscAnalytic f ∧
      ∀ x, ∀ l : ι → List K, (∀ i ∈ H, (l i).Nodup ∧ (l i).length = 2*m ∧
        ∀ z, z ∈ l i ↔ SingleEquation a x (Y i) u w z) →
      f x^2 + f x = (∑ i ∈ H, orient (l i))^2 + ∑ i ∈ H, orient (l i)) ↔
      Vseries Y H = 0 := by
  have hr := disc_square hu
  rw [← paper_single_box (atPosition_cap hr a) (top_unit ha) hr
    hy hc hm he hn hw hw' hv,SingleBoxSplits]
  have hs (i) (hi : i ∈ H) :=
    single_enumeration (m:=m) hu ha (hy i hi) (hc i hi) (by omega) he hw hw'
  constructor
  · rintro ⟨f,hf,h⟩
    exact ⟨f,hf,fun x l hl => h x l (fun i hi => (hs i hi x (l i)).mp (hl i hi))⟩
  rintro ⟨f,hf,h⟩
  exact ⟨f,hf,fun x l hl => h x l (fun i hi => (hs i hi x (l i)).mpr (hl i hi))⟩

end CP20.Tate
