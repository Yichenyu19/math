import CP20.EndRoots

/-!
# Exact analytic AS criterion for one endpoint of a separated pair
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {m n b : ℕ} {u u' w : K} {a : Fin n → integers K}
variable {Y : ι → PowerSeries K} {H : Finset ι}

theorem paper_separated_endpoint (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) (ha : ‖vecValue a (u^2)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hin : Set.InjOn (J Y 0) H)
    (hm : 44 ≤ m) (he : 4 ∣ m) (hb : 2^b ∣ m) (hs : 10^5*H.card^2 < 2^b)
    (hn : 2 ≤ n) (hw : 0 < ‖w‖) (hd : ‖w‖ < ‖u'-u‖^2)
    (hv : Vseries Y H ≠ 0 → ‖V (J Y 0) (J Y 1) H‖ = 1)
    (hi' : ∀ i, First (J Y 0) (J Y 1) H i → ‖M (J Y 0) (J Y 1) H i‖ = 1) :
    (∃ f : (BoxIndex m n → integers K) → K, DiscAnalytic f ∧
      ∀ x, ∀ l : ι → List K, (∀ i ∈ H, (l i).Nodup ∧ (l i).length = 2*m ∧
        ∀ z, z ∈ l i ↔ EndEquation a x (Y i) u u' w z) →
      f x^2 + f x = (∑ i ∈ H, orient (l i))^2 + ∑ i ∈ H, orient (l i)) ↔
      EndPosition Y H m w (u'-u) := by
  have hr := disc_square hu
  obtain ⟨hp,hg,hg',ht⟩ := separated_scales hw (end_distance hu hu') hd
  rw [← end_position_iff (by omega) hw hp,← paper_separated_box (atPosition_cap hr a)
    (top_unit ha) hr hy hc hin hm he hb hs hn hg hg' ht hv hi',SeparatedBoxSplits]
  have hh (i) (hi : i ∈ H) :=
    end_enumeration (m:=m) hu hu' ha (hy i hi) (hc i hi) (by omega) he hw hd
  constructor
  · rintro ⟨f,hf,h⟩
    exact ⟨f,hf,fun x l hl => h x l (fun i hi => (hh i hi x (l i)).mp (hl i hi))⟩
  rintro ⟨f,hf,h⟩
  exact ⟨f,hf,fun x l hl => h x l (fun i hi => (hh i hi x (l i)).mpr (hl i hi))⟩

end CP20.Tate
