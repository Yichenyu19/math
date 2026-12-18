import CP20.MergeAnalytic

/-!
# A strict Artin–Schreier bound uniform over the full coefficient space
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {A : ℕ → PowerSeries K} {Y : ι → PowerSeries K} {H : Finset ι} {m : ℕ} {g δ : K}

theorem order_near (hA : ∀ k ≤ m, Cap (A k) 1) (ht : ‖coeff 0 (A m)‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1) :
    Near (‖g‖^2) (mergedOrder A Y H m δ g^2 + mergedOrder A Y H m δ g)
      (mergedStatistic A Y H m δ g) :=
  ((paper_merged_sign hA ht hy hc hm he hg hg' hδ).2
    (fun i => wildList (mergedSeries (g^2) δ A m (Y i)) g (2*m)) (fun _ _ => rfl)).1

theorem order_uniform (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1)
    (hp : MergePermitted Y H δ g) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ A : ℕ → PowerSeries K, (∀ k ≤ m, Cap (A k) 1) → ‖coeff 0 (A m)‖ = 1 →
        ‖mergedOrder A Y H m δ g^2 + mergedOrder A Y H m δ g‖ ≤ r := by
  have hc' (i) (hi : i ∈ H) : J Y 1 i ≠ 0 :=
    norm_ne_zero_iff.mp ((hc i hi).trans_ne one_ne_zero)
  have hq : ‖g‖^2 < 1 := pow_lt_one₀ hg.le hg' (by decide)
  rcases hp with hz | hp
  · obtain ⟨hv,_,hd,_⟩ := sheet_admissible hc' hz
    unfold Admissible at hv
    refine ⟨‖g‖^2,sq_nonneg _,hq,?_⟩
    intro A hA ht
    have h := order_near hA ht hy hc hm he hg hg' hδ
    simpa [Near,mergedStatistic,mergeMain,hd,hv,hz] using h
  obtain ⟨hd,hv⟩ := bounded_moments hy hc
  let b := δ^3/g*D (J Y 1) H
  have hb : ‖b‖ < 1 := by
    unfold b
    rcases hp with h | h
    · rw [h.1,mul_zero,norm_zero];exact zero_lt_one
    rw [norm_mul,norm_div,norm_pow]
    exact (mul_le_of_le_one_right (div_nonneg (pow_nonneg (norm_nonneg _) _) hg.le) hd).trans_lt
      ((div_lt_one hg).mpr h)
  have hδ' : ‖δ‖ < 1 := by
    rcases hp with h | h
    · exact h.2
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) zero_le_one (show 3 ≠ 0 by decide)).mp
      ((h.trans hg').trans_eq (one_pow _).symm)
  refine ⟨max (‖g‖^2) (max (‖b‖^2) (‖δ‖^4)),le_max_of_le_left (sq_nonneg _),
    max_lt hq (max_lt (pow_lt_one₀ (norm_nonneg _) hb (by decide))
      (pow_lt_one₀ (norm_nonneg _) hδ' (by decide))),?_⟩
  intro A hA ht
  have hf := head_peak hA ht hm
  have hL := head_integral hA 1
  have hdL := head_degree A 1 m
  have hs := (bounded_traces hf he hdL hL).1
  have hr := merge_rest hf he hdL hL hd (hv 0) (hv 2)
  apply (order_near hA ht hy hc hm he hg hg' hδ).bound (le_max_left _ _)
  apply le_max_of_le_right
  rw [mergedStatistic,mergeMain,V_second hc']
  apply (norm_add_le_max _ _).trans
  apply max_le_max
  · rw [norm_pow,norm_mul]
    exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_le_of_le_one_right (norm_nonneg _) hs) _
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hr

end CP20.Tate
