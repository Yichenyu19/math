import CP20.MergedNecessity
import CP20.MergedBreak

/-!
# Positive ordering and negative analytic test in the paper's original position radii
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι : Type} [NontriviallyNormedField K] {Y : ι → PowerSeries K} {H : Finset ι}
variable {g Δ w : K} {a : PowerSeries K} {m : ℕ}

def MergePosition (Y : ι → PowerSeries K) (H : Finset ι) (Δ g w : K) : Prop :=
  Vseries Y H = 0 ∨ (D (J Y 1) H = 0 ∧ ‖Δ‖ < ‖g‖) ∨
    (D (J Y 1) H ≠ 0 ∧ ‖Δ‖ < ‖w‖^(2/3:ℝ))

theorem merge_position_iff (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hw : g^2 = w) :
    MergePosition Y H Δ g w ↔ MergePermitted Y H (Δ/g) g := by
  have hw' : ‖g‖^2 = ‖w‖ := by rw [← hw,norm_pow]
  rw [MergePosition,MergePermitted,norm_div,← merged_break hg (norm_nonneg _) hw']
  have h : (‖Δ‖/‖g‖)^3 < ‖g‖ → ‖Δ‖ < ‖g‖ := by
    intro hb
    apply (div_lt_one hg).mp
    exact (pow_lt_pow_iff_left₀ (div_nonneg (norm_nonneg _) hg.le) zero_le_one
      (show 3 ≠ 0 by decide)).mp ((hb.trans hg').trans_eq (one_pow _).symm)
  rw [div_lt_one hg]
  by_cases hd : D (J Y 1) H = 0
  · simp only [hd,true_and,ne_eq,not_true,false_and,or_false]
    exact or_congr_right ⟨Or.inl, fun e => e.elim id h⟩
  simp [hd]

variable [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K 2]

theorem paper_merged_ranges (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 44 ≤ m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1)
    (hw : g^2 = w) (hΔ : ‖Δ‖ ≤ ‖g‖)
    (hd : D (J Y 1) H ≠ 0 → ‖D (J Y 1) H‖ = 1)
    (hv : Vseries Y H ≠ 0 → ‖V (J Y 0) (J Y 1) H‖ = 1) :
    (MergePosition Y H Δ g w →
      ∀ A : ℕ → PowerSeries K, A m = a → (∀ k ≤ m, Cap (A k) 1) →
      ∀ l : ι → List K, (∀ i ∈ H, ↑(l i) = mergedRoots g (Δ/g) A m (Y i)) →
        (let Z := ∑ i ∈ H, orient (l i)
         ‖Z^2+Z‖ < 1 ∧ (‖Z+1‖ < 1 ↔ ¬‖Z‖ < 1))) ∧
    (¬MergePosition Y H Δ g w →
      ∃ A, LocalTest A a m ∧ ¬MergeSplits A Y H m (Δ/g) g) := by
  have hδ : ‖Δ/g‖ ≤ 1 := by rw [norm_div,div_le_one₀ hg];exact hΔ
  rw [merge_position_iff hg hg' hw]
  constructor
  · intro hp A htop hA
    exact merged_preferred hA (by rw [htop,ht]) hy hc (by omega) he hg hg' hδ hp
  intro hn
  by_contra! h
  exact hn (merged_necessity ha ht hy hc hm he hg hg' hδ hd hv h)

end CP20.Tate
