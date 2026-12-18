import CP20.WildColumnTrace

/-!
# The central cancellation 4∣d and the uniform coefficient error
-/
noncomputable section
open Finset PowerSeries IsUltrametricDist
namespace CP20.Tate
open CP20.Roots
variable {K : Type} [NormedField K] {s k d : ℕ} {l t : List K} {u v η : ℝ}

def mainColumn (t : List K) (s k : ℕ) :=
  if 2 ∣ k then 0 else ps t (pivot s k)

theorem index_small (hs : s ≤ 1) (hk : k ≤ d) {i : ℕ} (hi : i < k/2) :
    index s i < 2*d-1 := by
  unfold index
  interval_cases s <;> omega

theorem pivot_small (hs : s ≤ 1) (hk : k < d) : pivot s k < 2*d-1 := by
  unfold pivot
  interval_cases s <;> omega

variable [IsUltrametricDist K] [CharP K 2]

theorem MomentPair.column (h : MomentPair l t u v (2*d-1))
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : s ≤ 1) (he : 4 ∣ d) (k : ℕ)
    (hlo : (k ≤ d ∧ η = v) ∨ η = 1) :
    ‖pairs (wildColumn s k) l-mainColumn t s k‖ ≤ u^2*η := by
  have hη : 0 ≤ η := by rcases hlo with ⟨_,rfl⟩|rfl <;> first | exact hv | exact zero_le_one
  have hb := mul_nonneg (sq_nonneg u) hη
  have hf (j : ℕ) (hj : k ≤ d → j < 2*d-1) : ‖ps l j‖ ≤ u*η := by
    rcases hlo with ⟨hk,rfl⟩|rfl
    · exact h.low _ (hj hk)
    rw [mul_one];exact h.first _
  rw [wild_trace hs,add_sub_assoc,mainColumn]
  apply (norm_add_le_max _ _).trans
  refine max_le ((norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_
  · apply norm_sum_le_of_forall_le_of_nonneg hb
    intro i hi
    rw [mem_range] at hi
    rw [norm_mul,sq,mul_assoc,mul_comm ‖ps l (index s i)‖]
    exact mul_le_mul (h.first _) (hf _ (fun hk => index_small hs hk hi)) (norm_nonneg _) hu
  · by_cases heq : k = d
    · subst k
      rw [(CharP.cast_eq_zero_iff K 2 _).mpr (show 2 ∣ d/2 by omega),zero_mul,norm_zero]
      exact hb
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_natCast_le_one K _)).trans ?_
    rw [norm_pow,sq,sq,mul_assoc]
    exact mul_le_mul (h.first _) (hf _ (fun hk => pivot_small hs (lt_of_le_of_ne hk heq)))
      (norm_nonneg _) hu
  split
  · rw [sub_zero,norm_zero];exact hb
  next hne =>
    rcases hlo with ⟨hk,rfl⟩|rfl
    · exact h.improved _ (pivot_small hs (by omega))
    rw [mul_one];exact h.second _

theorem MomentPair.weighted (h : MomentPair l t u η (2*d-1))
    (hu : 0 ≤ u) (hs : s ≤ 1) (he : 4 ∣ d) {A : PowerSeries K} (ha : Shape A d η) (k : ℕ) :
    ‖(coeff k A)^(s+1)*pairs (wildColumn s k) l -
      (coeff k A)^(s+1)*mainColumn t s k‖ ≤ u^2*η := by
  rw [← mul_sub,norm_mul,norm_pow,pow_succ',mul_assoc]
  have h1 : ‖coeff k A‖^s ≤ 1 := pow_le_one₀ (norm_nonneg _) (ha.bounded _)
  rcases le_or_gt k d with hk|hk
  · refine (mul_le_of_le_one_left (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
      (ha.bounded k)).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans
      (h.column hu ha.nonneg hs he k (Or.inl ⟨hk,rfl⟩))
  have hh := h.column (η:=1) hu ha.nonneg hs he k (Or.inr rfl)
  rw [mul_one] at hh
  rw [mul_comm (u^2)]
  exact mul_le_mul (ha.high k hk) ((mul_le_of_le_one_left (norm_nonneg _) h1).trans hh)
    (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) ha.nonneg

end CP20.Tate
