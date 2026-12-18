import CP20.LocalBlock

/-!
# Complete lists of the roots of the local-pair equation
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {m n : ℕ} {u u' g w : K} {a : Fin n → integers K} {Y : PowerSeries K}

def PairEquation (a : Fin n → integers K) (x : BoxIndex m n → integers K)
    (Y : PowerSeries K) (u u' w g z : K) : Prop :=
  let t := u+g*z
  ‖z‖ ≤ 1 ∧ localBlock a x (t^2) (((t-u)*(t-u')/w)^2) = value Y (t-u)

variable [CompleteSpace K] [CharP K 2] [IsAlgClosed K]

theorem merged_block_roots (hu : ‖u‖ ≤ 1) (ha : ‖vecValue a (u^2)‖ = 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hm : 0 < m) (he : 2 ∣ m)
    (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hw : g^2 = w) (hΔ : ‖u'-u‖ ≤ ‖g‖)
    (x : BoxIndex m n → integers K) :
    let A := coefficientBox (atPosition (u^2) a) (u^2) x
    let R := mergedRoots g ((u'-u)/g) A m Y
    R.card = 4*m ∧ R.Nodup ∧ ∀ z, z ∈ R ↔ PairEquation a x Y u u' w g z := by
  have hr := disc_square hu
  have hδ : ‖(u'-u)/g‖ ≤ 1 := by rw [norm_div,div_le_one₀ hg];exact hΔ
  obtain ⟨h1,h2,h3,_⟩ := merged_sheet
    (D:=coefficientBox (atPosition (u^2) a) (u^2) x)
    (fun k _ => box_bounded (atPosition_cap hr a) hr x k)
    (by rw [box_leading];exact top_unit ha) hy hc hm he hg hg' hδ
  refine ⟨h1,h2,?_⟩
  intro z
  rw [h3,PairEquation]
  refine and_congr_right ?_
  intro hz
  have hb : ‖g*z‖ ≤ 1 := by rw [norm_mul];exact (mul_le_of_le_one_left (norm_nonneg _) hg'.le).trans hz
  rw [block_eq a x _ _ hm (disc_square hb),merged_block_coordinate (norm_pos_iff.mp hg) hw,
    CharTwo.add_sq u,add_comm (u^2),add_sub_cancel_left]

theorem pair_enumeration (hu : ‖u‖ ≤ 1) (ha : ‖vecValue a (u^2)‖ = 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hm : 0 < m) (he : 2 ∣ m)
    (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hw : g^2 = w) (hΔ : ‖u'-u‖ ≤ ‖g‖)
    (x : BoxIndex m n → integers K) (l : List K) :
    (↑l : Multiset K) = mergedRoots g ((u'-u)/g)
      (coefficientBox (atPosition (u^2) a) (u^2) x) m Y ↔
      l.Nodup ∧ l.length = 4*m ∧ ∀ z, z ∈ l ↔ PairEquation a x Y u u' w g z := by
  obtain ⟨h1,h2,h3⟩ := merged_block_roots hu ha hy hc hm he hg hg' hw hΔ x
  constructor
  · intro hl
    rw [← hl] at h1 h2 h3
    exact ⟨Multiset.coe_nodup.mp h2,h1,h3⟩
  rintro ⟨hl,_,h⟩
  exact ((Multiset.coe_nodup.mpr hl).ext h2).mpr (fun z => (h z).trans (h3 z).symm)

end CP20.Tate
