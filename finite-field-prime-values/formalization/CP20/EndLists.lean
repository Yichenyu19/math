import CP20.DistinctBox

/-!
# Endpoint characters obtained from any complete list of roots of local-pair
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {m n : ℕ} {u u' w : K} {a : Fin n → integers K}
variable {Y : ι → PowerSeries K} {H : Finset ι}

def EndLists (a : Fin n → integers K) (x : BoxIndex m n → integers K)
    (Y : ι → PowerSeries K) (H : Finset ι) (u u' w : K) (l : ι → List K) : Prop :=
  ∀ i ∈ H, (l i).Nodup ∧ (l i).length = 2*m ∧
    ∀ z, z ∈ l i ↔ EndEquation a x (Y i) u u' w z

def endCharacter (a : Fin n → integers K) (Y : ι → PowerSeries K) (H : Finset ι)
    (m : ℕ) (u u' w : K) :=
  boxCode (atPosition (u^2) a) (u^2) Y H m n (w/(u'-u)) (w/(u'-u)^2)

variable [CompleteSpace K] [CharP K 2] [IsAlgClosed K]

theorem endCharacter_lists (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) (ha : ‖vecValue a (u^2)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 4 ∣ m) (hw : 0 < ‖w‖) (hd : ‖w‖ < ‖u'-u‖^2)
    (x : BoxIndex m n → integers K) :
    (∃ l, EndLists a x Y H u u' w l) ∧
    ∀ l, EndLists a x Y H u u' w l →
      endCharacter a Y H m u u' w x = (∑ i ∈ H, orient (l i))^2 + ∑ i ∈ H, orient (l i) := by
  have hh (i) (hi : i ∈ H) :=
    end_enumeration hu hu' ha (hy i hi) (hc i hi) hm he hw hd x
  let g := w/(u'-u)
  let τ := w/(u'-u)^2
  let B := coefficientBox (atPosition (u^2) a) (u^2) x
  refine ⟨⟨fun i => wildList (separatedSeries g τ B m (Y i)) g m,?_⟩,?_⟩
  · exact fun i hi => (hh i hi _).mp rfl
  intro l hl
  exact endCode_order (l:=l) (fun i hi => (hh i hi _).mpr (hl i hi))

end CP20.Tate
