import CP20.SingleBox

/-!
# Enumerating the roots of the original singleton equation
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {m n : ℕ} {u w : K} {a : Fin n → integers K} {Y : PowerSeries K}

def SingleEquation (a : Fin n → integers K) (x : BoxIndex m n → integers K)
    (Y : PowerSeries K) (u w z : K) : Prop :=
  let t := u+w*z
  ‖z‖ ≤ 1 ∧ localBlock a x (t^2) (((t-u)/w)^2) = value Y (t-u)

variable [CompleteSpace K] [CharP K 2] [IsAlgClosed K]

theorem single_block_roots (hu : ‖u‖ ≤ 1) (ha : ‖vecValue a (u^2)‖ = 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hm : 0 < m) (he : 4 ∣ m)
    (hw : 0 < ‖w‖) (hw' : ‖w‖ < 1) (x : BoxIndex m n → integers K) :
    let A := coefficientBox (atPosition (u^2) a) (u^2) x
    let R := singleRoots w A m Y
    R.card = 2*m ∧ R.Nodup ∧ ∀ z, z ∈ R ↔ SingleEquation a x Y u w z := by
  have hr := disc_square hu
  obtain ⟨h1,h2,h3,_⟩ := single_sheet
    (D:=coefficientBox (atPosition (u^2) a) (u^2) x)
    (fun k _ => box_bounded (atPosition_cap hr a) hr x k)
    (by rw [box_leading];exact top_unit ha) hy hc hm he hw hw'
  refine ⟨h1,h2,?_⟩
  intro z
  rw [h3,SingleEquation]
  refine and_congr_right ?_
  intro hz
  have hb : ‖w*z‖ ≤ 1 := unit_product hw'.le hz
  rw [block_eq a x _ _ hm (disc_square hb),CharTwo.add_sq u,add_comm (u^2),
    add_sub_cancel_left,mul_div_cancel_left₀ _ (norm_pos_iff.mp hw)]

theorem single_enumeration (hu : ‖u‖ ≤ 1) (ha : ‖vecValue a (u^2)‖ = 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hm : 0 < m) (he : 4 ∣ m)
    (hw : 0 < ‖w‖) (hw' : ‖w‖ < 1)
    (x : BoxIndex m n → integers K) (l : List K) :
    (↑l : Multiset K) = singleRoots w (coefficientBox (atPosition (u^2) a) (u^2) x) m Y ↔
      l.Nodup ∧ l.length = 2*m ∧ ∀ z, z ∈ l ↔ SingleEquation a x Y u w z := by
  obtain ⟨h1,h2,h3⟩ := single_block_roots hu ha hy hc hm he hw hw' x
  constructor
  · intro hl
    rw [← hl] at h1 h2 h3
    exact ⟨Multiset.coe_nodup.mp h2,h1,h3⟩
  rintro ⟨hl,_,h⟩
  exact ((Multiset.coe_nodup.mpr hl).ext h2).mpr (fun z => (h z).trans (h3 z).symm)

end CP20.Tate
