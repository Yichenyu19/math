import CP20.EndLists

/-!
# Joint splitting for both ends of local-pair, with a single set of free coefficients
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι κ : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
variable {m n : ℕ} {u u' w : K} {a : Fin n → integers K}
variable {Y : ι → PowerSeries K} {Z : κ → PowerSeries K} {H : Finset ι} {L : Finset κ}

def JointEndSplit (a : Fin n → integers K) (Y : ι → PowerSeries K) (Z : κ → PowerSeries K)
    (H : Finset ι) (L : Finset κ) (m : ℕ) (u u' w : K) : Prop :=
  ∃ f : (BoxIndex m n → integers K) → K, DiscAnalytic f ∧
    ∀ x l l', EndLists a x Y H u u' w l → EndLists a x Z L u' u w l' →
      let t := (∑ i ∈ H, orient (l i)) + ∑ i ∈ L, orient (l' i)
      f x^2+f x = t^2+t

variable [CompleteSpace K] [CharP K 2] [IsAlgClosed K]

theorem jointEnd_iff (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1)
    (ha : ‖vecValue a (u^2)‖ = 1) (ha' : ‖vecValue a (u'^2)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hz : ∀ i ∈ L, Cap (Z i) 1) (hk : ∀ i ∈ L, ‖coeff 1 (Z i)‖ = 1)
    (hm : 0 < m) (he : 4 ∣ m) (hw : 0 < ‖w‖) (hd : ‖w‖ < ‖u'-u‖^2) :
    JointEndSplit a Y Z H L m u u' w ↔
      HasAS (endCharacter a Y H m u u' w + endCharacter a Z L m u' u w) := by
  have h1 := endCharacter_lists hu hu' ha hy hc hm he hw hd
  have h2 := endCharacter_lists hu' hu ha' hz hk hm he hw (by rw [norm_sub_rev];exact hd)
  constructor
  · rintro ⟨f,hf,h⟩
    refine ⟨f,hf,?_⟩
    intro x
    obtain ⟨l,hl⟩ := (h1 x).1
    obtain ⟨l',hl'⟩ := (h2 x).1
    dsimp only [Pi.add_apply]
    rw [(h1 x).2 _ hl,(h2 x).2 _ hl',add_add_add_comm,← CharTwo.add_sq]
    exact h x l l' hl hl'
  rintro ⟨f,hf,h⟩
  refine ⟨f,hf,?_⟩
  intro x l l' hl hl' t
  rw [h,Pi.add_apply,(h1 x).2 _ hl,(h2 x).2 _ hl',add_add_add_comm,← CharTwo.add_sq]

end CP20.Tate
