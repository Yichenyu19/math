import CP20.EndPosition

/-!
# True endpoint roots of local-pair in the common ζ coordinate
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {m n : ℕ} {u u' w : K} {a : Fin n → integers K} {Y : PowerSeries K}

def EndEquation (a : Fin n → integers K) (x : BoxIndex m n → integers K)
    (Y : PowerSeries K) (u u' w z : K) : Prop :=
  ∃ t : K, (‖(t-u)/(w/(u'-u))‖ ≤ 1 ∧ (t-u)*(t-u')/w = z) ∧
    localBlock a x (t^2) (z^2) = value Y (t-u)

theorem end_distance (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) : ‖u'-u‖ ≤ 1 :=
  (minus_bound _ _).trans (max_le hu' hu)

variable [CompleteSpace K] [CharP K 2] [IsAlgClosed K]

theorem end_block_roots (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) (ha : ‖vecValue a (u^2)‖ = 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hm : 0 < m) (he : 4 ∣ m)
    (hw : 0 < ‖w‖) (hs : ‖w‖ < ‖u'-u‖^2) (x : BoxIndex m n → integers K) :
    let A := coefficientBox (atPosition (u^2) a) (u^2) x
    let R := separatedRoots (w/(u'-u)) (w/(u'-u)^2) A m Y
    R.card = 2*m ∧ R.Nodup ∧ ∀ z, z ∈ R ↔ EndEquation a x Y u u' w z := by
  have hr := disc_square hu
  obtain ⟨hd,hg,hg',hτ⟩ := separated_scales hw (end_distance hu hu') hs
  obtain ⟨h1,h2,h3,_⟩ := separated_sheet
    (D:=coefficientBox (atPosition (u^2) a) (u^2) x)
    (fun k _ => box_bounded (atPosition_cap hr a) hr x k)
    (by rw [box_leading];exact top_unit ha) hy hc hm he hg hg' hτ
  refine ⟨h1,h2,?_⟩
  intro z
  rw [h3,EndEquation]
  simp only [end_chart hw hd hτ,and_assoc,exists_and_left,exists_eq_left]
  refine and_congr_right ?_
  intro hz
  have hb := unit_product hg'.le (inverse_point hτ hz).1
  rw [block_eq a x _ _ hm (disc_square hb),CharTwo.add_sq u,add_comm (u^2),
    add_sub_cancel_left]

theorem end_enumeration (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) (ha : ‖vecValue a (u^2)‖ = 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hm : 0 < m) (he : 4 ∣ m)
    (hw : 0 < ‖w‖) (hs : ‖w‖ < ‖u'-u‖^2)
    (x : BoxIndex m n → integers K) (l : List K) :
    (↑l : Multiset K) = separatedRoots (w/(u'-u)) (w/(u'-u)^2)
      (coefficientBox (atPosition (u^2) a) (u^2) x) m Y ↔
      l.Nodup ∧ l.length = 2*m ∧ ∀ z, z ∈ l ↔ EndEquation a x Y u u' w z := by
  obtain ⟨h1,h2,h3⟩ := end_block_roots hu hu' ha hy hc hm he hw hs x
  constructor
  · intro hl
    rw [← hl] at h1 h2 h3
    exact ⟨Multiset.coe_nodup.mp h2,h1,h3⟩
  rintro ⟨hl,_,h⟩
  exact ((Multiset.coe_nodup.mpr hl).ext h2).mpr (fun z => (h z).trans (h3 z).symm)

end CP20.Tate
