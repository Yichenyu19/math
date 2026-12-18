import CP20.MergeSize

/-!
# The three positive merged-cluster ranges
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {A : ℕ → PowerSeries K} {m : ℕ} {g δ : K} {Y : ι → PowerSeries K} {H : Finset ι}

def MergePermitted (Y : ι → PowerSeries K) (H : Finset ι) (δ g : K) : Prop :=
  Vseries Y H = 0 ∨ (D (J Y 1) H = 0 ∧ ‖δ‖ < 1) ∨ ‖δ‖^3 < ‖g‖

theorem merged_small (hA : ∀ k ≤ m, Cap (A k) 1) (ht : ‖coeff 0 (A m)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1)
    (hp : MergePermitted Y H δ g) :
    ‖mergedStatistic A Y H m δ g‖ < 1 := by
  have hc' (i) (hi : i ∈ H) : J Y 1 i ≠ 0 :=
    norm_ne_zero_iff.mp ((hc i hi).trans_ne one_ne_zero)
  rcases hp with hv | hp
  · obtain ⟨hz,_,hd,_⟩ := sheet_admissible hc' hv
    unfold Admissible at hz
    simp [mergedStatistic,mergeMain,hd,hz,hv]
  obtain ⟨hd,hv⟩ := bounded_moments hy hc
  have hf := head_peak hA ht hm
  have hl := head_integral hA 1
  have hl' := head_degree A 1 m
  have hs := (bounded_traces hf he hl' hl).1
  have hb := merge_rest hf he hl' hl hd (hv 0) (hv 2)
  have hδ : ‖δ‖ < 1 := by
    rcases hp with h | h
    · exact h.2
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_one (show 3 ≠ 0 by decide)).mp
      ((h.trans hg').trans_eq (one_pow _).symm)
  rw [mergedStatistic,mergeMain,V_second hc']
  apply lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_pow]
    apply pow_lt_one₀ (norm_nonneg _) _ (by decide)
    rcases hp with h | h
    · rw [h.1,mul_zero,zero_mul,norm_zero];exact zero_lt_one
    rw [norm_mul,norm_mul,norm_div,norm_pow]
    exact ((mul_le_of_le_one_right (mul_nonneg (div_nonneg (pow_nonneg (norm_nonneg _) _) hg.le) (norm_nonneg _)) hs).trans
      (mul_le_of_le_one_right (div_nonneg (pow_nonneg (norm_nonneg _) _) hg.le) hd)).trans_lt ((div_lt_one hg).mpr h)
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hb).trans_lt
    (pow_lt_one₀ (norm_nonneg _) hδ (by decide))

theorem merged_preferred (hA : ∀ k ≤ m, Cap (A k) 1) (ht : ‖coeff 0 (A m)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1)
    (hp : MergePermitted Y H δ g) (l : ι → List K)
    (hl : ∀ i ∈ H, ↑(l i) = mergedRoots g δ A m (Y i)) :
    let Z := ∑ i ∈ H, orient (l i)
    ‖Z^2+Z‖ < 1 ∧ (‖Z+1‖ < 1 ↔ ¬‖Z‖ < 1) := by
  have h1 := ((paper_merged_sign hA ht hy hc hm he hg hg' hδ).2 l hl).1
  have h2 := merged_small hA ht hy hc hm he hg hg' hp
  let Z := ∑ i ∈ H, orient (l i)
  have hz : ‖Z^2+Z‖ < 1 := by
    rw [← sub_add_cancel (Z^2+Z) (mergedStatistic A Y H m δ g)]
    exact (norm_add_le_max _ _).trans_lt
      (max_lt (h1.trans_lt (pow_lt_one₀ hg.le hg' (by decide))) h2)
  exact ⟨hz,Disc.preferred_split hz⟩

end CP20.Tate
