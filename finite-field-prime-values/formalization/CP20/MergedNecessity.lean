import CP20.WeightBlocked
import CP20.TangentBlocked

/-!
# The forbidden merged ranges: non-splitting on explicit coefficient lines
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2] {Y : ι → PowerSeries K} {H : Finset ι}
variable {g δ : K} {a : PowerSeries K} {m : ℕ}

theorem forbidden_merged_line (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 44 ≤ m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1)
    (hbad : (‖D (J Y 1) H‖ = 1 ∧ ‖g‖ ≤ ‖δ‖^3) ∨
      (D (J Y 1) H = 0 ∧ ‖V (J Y 0) (J Y 1) H‖ = 1 ∧ ‖δ‖ = 1)) :
    ∃ A, LocalTest A a m ∧ ¬MergeSplits A Y H m δ g := by
  obtain ⟨F,hf,hu,hs⟩ := S_unit ht hm he
  rcases hbad with ⟨hd,hb⟩ | ⟨hd,hv,hδ'⟩
  · exact ⟨_,weight_line ha hf hu,weight_blocked ha ht hy hc (by omega) he hg hg' hδ hd hb hf hu hs⟩
  exact ⟨_,tangent_line ha hf hu,tangent_blocked ha ht hy hc (by omega) he hg hg' hδ' hd hv hf hu hs⟩

theorem merged_necessity (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 44 ≤ m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1)
    (hd : D (J Y 1) H ≠ 0 → ‖D (J Y 1) H‖ = 1)
    (hv : Vseries Y H ≠ 0 → ‖V (J Y 0) (J Y 1) H‖ = 1)
    (hs : ∀ A, LocalTest A a m → MergeSplits A Y H m δ g) : MergePermitted Y H δ g := by
  by_contra hn
  rw [MergePermitted,not_or,not_or,not_lt] at hn
  have hp : (‖D (J Y 1) H‖ = 1 ∧ ‖g‖ ≤ ‖δ‖^3) ∨
      (D (J Y 1) H = 0 ∧ ‖V (J Y 0) (J Y 1) H‖ = 1 ∧ ‖δ‖ = 1) := by
    by_cases hz : D (J Y 1) H = 0
    · exact Or.inr ⟨hz,hv hn.1,hδ.eq_of_not_lt (fun h => hn.2.1 ⟨hz,h⟩)⟩
    exact Or.inl ⟨hd hz,hn.2.2⟩
  obtain ⟨A,hA,hb⟩ := forbidden_merged_line ha ht hy hc hm he hg hg' hδ hp
  exact hb (hs A hA)

end CP20.Tate
