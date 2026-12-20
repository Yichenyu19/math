import CP20.JointEnd

/-!
# Characteristic two, two distinct residue positions, arbitrary independent sheet subsets
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild
variable {K ι κ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [CharP K 2] [IsAlgClosed K]
variable {m n : ℕ} {u u' w : K} {a : Fin n → integers K}
variable {Y : ι → PowerSeries K} {Z : κ → PowerSeries K} {H : Finset ι} {L : Finset κ}

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] in
theorem char_sub_swap (u u' : K) : u-u' = u'-u := by
  rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_comm]

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] in
theorem char_sub_square (u u' : K) : u^2-u'^2 = (u'-u)^2 := by
  rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,CharTwo.add_sq,add_comm]

theorem paper_distinct_pair (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1)
    (ha : ‖vecValue a (u^2)‖ = 1) (ha' : ‖vecValue a (u'^2)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hz : ∀ i ∈ L, Cap (Z i) 1) (hk : ∀ i ∈ L, ‖coeff 1 (Z i)‖ = 1)
    (hm : 44 ≤ m) (he : 4 ∣ m) (hn : 2 ≤ n)
    (hw : 0 < ‖w‖) (hw' : ‖w‖ < 1) (hd : ‖u'-u‖ = 1)
    (hv : Vseries Y H ≠ 0 → ‖V (J Y 0) (J Y 1) H‖ = 1)
    (hv' : Vseries Z L ≠ 0 → ‖V (J Z 0) (J Z 1) L‖ = 1) :
    JointEndSplit a Y Z H L m u u' w ↔ Vseries Y H = 0 ∧ Vseries Z L = 0 := by
  have hs : ‖w‖ < ‖u'-u‖^2 := by rw [hd,one_pow];exact hw'
  obtain ⟨_,hg,hg',_⟩ := separated_scales hw hd.le hs
  have hτ : ‖w/(u'-u)^2‖ ≤ ‖w/(u'-u)‖ := by rw [norm_div,norm_div,norm_pow,hd,one_pow]
  have hr := disc_square hu
  have hr' := disc_square hu'
  have hr2 : ‖u^2-u'^2‖ = 1 := by rw [char_sub_square,norm_pow,hd,one_pow]
  rw [jointEnd_iff hu hu' ha ha' hy hc hz hk (by omega) he hw hs,
    endCharacter,endCharacter,char_sub_swap u u']
  exact paper_distinct_box (atPosition_cap hr a) (top_unit ha) hr
    (atPosition_cap hr' a) (top_unit ha') hr' hr2 hy hc hz hk hm he hn hg hg' hτ hv hv'

end CP20.Tate
