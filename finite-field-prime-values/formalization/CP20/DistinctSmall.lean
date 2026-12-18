import CP20.SmallAs

/-!
# Sufficiency at distinct reductions uses only the vanishing of the zeroth moment
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2]
variable {m n : ℕ} {g τ r : K} {a : PowerSeries K} {Y : ι → PowerSeries K} {H : Finset ι}

theorem distinct_small {A : ℕ → PowerSeries K} (hA : ∀ k ≤ m, Cap (A k) 1)
    (ht : ‖coeff 0 (A m)‖ = 1) (hy : ∀ i ∈ H, Cap (Y i) 1)
    (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1) (hm : 0 < m) (he : 4 ∣ m)
    (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ ≤ ‖g‖) (hv : Vseries Y H = 0) :
    ‖endCode A Y H m g τ‖ ≤ ‖g‖^2 := by
  have hτ' := hτ.trans_lt hg'
  have hc' (a) (ha : a ∈ H) : J Y 1 a ≠ 0 :=
    norm_ne_zero_iff.mp ((hc a ha).trans_ne one_ne_zero)
  have hd := (sheet_admissible hc' hv).2.2.1
  have hf := head_peak hA ht hm
  have h1 := cluster_remainder hf hy hc hτ' 1
  rw [Near,sum_range_one,jump_zero hf (by omega) hd,mul_zero,sub_zero,
    show expQ 1 = 3 from rfl] at h1
  have h2 := endCode_full hA ht hy hc hm he hg hg' hτ'
  rw [max_eq_left hτ,admissible_statistic hc hv] at h2
  apply h2.bound le_rfl
  rw [norm_mul,norm_inv,inv_mul_le_iff₀ hg,← pow_succ']
  exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hτ _)

theorem distinct_suffices (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1) (hr : ‖r‖ ≤ 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 4 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1)
    (hτ : ‖τ‖ ≤ ‖g‖) (hv : Vseries Y H = 0) :
    HasAS (boxCode a r Y H m n g τ) := by
  have hs := scaled_boxCode (n:=n) ha ht hr hy hc hm hg hg' (hτ.trans_lt hg')
  apply as_small (Z:=fun x => separatedOrder (coefficientBox a r x) Y H m g τ)
    (pow_ne_zero _ (norm_pos_iff.mp hg)) hs (sq_nonneg ‖g‖)
    (pow_lt_one₀ hg.le hg' (by decide))
  intro x
  exact distinct_small (A:=coefficientBox a r x) (fun k _ => box_bounded ha hr x k)
    (by rw [box_leading,ht]) hy hc hm he hg hg' hτ hv

end CP20.Tate
