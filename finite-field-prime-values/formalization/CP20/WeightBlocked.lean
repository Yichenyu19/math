import CP20.MergeSplits

/-!
# Nonzero D: the weight test still obstructs analytic splitting at the exact break
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NontriviallyNormedField K] {g δ : K}

theorem merge_dominance (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1)
    (hb : ‖g‖ ≤ ‖δ‖^3) {d s : K} (hd : ‖d‖ = 1) (hs : ‖s‖ = 1) :
    1 ≤ ‖δ^3/g*d*s‖ ∧ max (‖g‖^2) (‖δ‖^4) < ‖δ^3/g*d*s‖ := by
  rw [norm_mul,norm_mul,norm_div,norm_pow,hd,hs,mul_one,mul_one]
  have h := (one_le_div hg).mpr hb
  refine ⟨h,max_lt ((pow_lt_one₀ hg.le hg' (by decide)).trans_le h) ?_⟩
  rcases hδ.eq_or_lt with he | he
  · rw [he,one_pow,one_pow,one_lt_div hg];exact hg'
  exact (pow_lt_one₀ (norm_nonneg _) he (by decide)).trans_le h

variable [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K 2]
variable {Y : ι → PowerSeries K} {H : Finset ι} {m : ℕ} {a : PowerSeries K} {F : K[X]}

theorem weight_blocked (ha : Cap a 1) (ht : ‖coeff 0 a‖ = 1)
    (hy : ∀ i ∈ H, Cap (Y i) 1) (hc : ∀ i ∈ H, ‖coeff 1 (Y i)‖ = 1)
    (hm : 0 < m) (he : 2 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hδ : ‖δ‖ ≤ 1)
    (hd : ‖D (J Y 1) H‖ = 1) (hb : ‖g‖ ≤ ‖δ‖^3)
    (hf : Allowed F (coeff 0 a) m) (hu : Cap (F:PowerSeries K) 1) (hs : ‖S (rev m F) m‖ = 1) :
    ¬MergeSplits (weightLine a F m) Y H m δ g := by
  intro h
  have hA := weight_line ha hf hu
  obtain ⟨f,hf',hh⟩ := h.approximate hA ht hy hc hm he hg hg' hδ
  obtain ⟨h1,h2⟩ := merge_dominance hg hg' hδ hb hd hs
  apply odd_square_test (show ¬2 ∣ m-1 by omega) h1 h2
  refine ⟨f,hf',?_⟩
  intro x hx
  have hn := merged_principal hA ht hy hc hm he hx δ g
  rw [weight_signal hf hm x,mul_comm (x^(m-1)),← mul_assoc] at hn
  rw [← sub_add_sub_cancel _ (mergedStatistic (weightLine a F m x) Y H m δ g)]
  exact (norm_add_le_max _ _).trans (max_le_max (hh x hx) hn)

end CP20.Tate
