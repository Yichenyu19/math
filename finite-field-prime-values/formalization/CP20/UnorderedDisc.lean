import CP20.OrientationColumns

/-!
# Summing the two-point formula over unordered pairs
-/
noncomputable section
open scoped Classical
open Finset IsUltrametricDist
namespace CP20.Disc
open CP20.Roots
variable {K : Type} [NormedField K] [CharP K 2]

omit [CharP K 2] in
theorem hasSum_pairs {F : ℕ → K → K → K} {G : K → K → K}
    {l : List K} (hd : l.Nodup)
    (h : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → HasSum (fun k => F k x y) (G x y)) :
    HasSum (fun k => pairs (F k) l) (pairs G l) := by
  induction l with
  | nil => exact hasSum_zero
  | cons x l ih =>
    obtain ⟨hx,hl⟩ := List.nodup_cons.mp hd
    have hh := hasSum_sum (s:=l.toFinset) (f:=fun y k => F k x y) (a:=G x)
      (fun y hy => h x (by simp) y (List.mem_cons_of_mem _ (List.mem_toFinset.mp hy))
        (fun he => hx (he ▸ List.mem_toFinset.mp hy)))
    simp only [List.sum_toFinset _ hl] at hh
    exact hh.add (ih hl (fun u hu v hv => h u (List.mem_cons_of_mem _ hu)
      v (List.mem_cons_of_mem _ hv)))

variable {S : Finset K} {a : ℕ → K} {c : K} {d : ℕ} {η : ℝ} {s : ℕ}

theorem pairs_series (h : RootsData S a c d η) (hs : s ≤ 1)
    {l : List K} (hl : l.Nodup) (he : l.toFinset = S) :
    HasSum (fun k => a k * pairs (column s k) l) (c * pairs (kernel s) l) := by
  simp_rw [← pairs_scale]
  apply hasSum_pairs hl
  intro x hx y hy hxy
  have hh := (secant_sum h (x:=x) (y:=y) (by rw [← he];exact List.mem_toFinset.mpr hx)
    (by rw [← he];exact List.mem_toFinset.mpr hy)).mul_right (kernel s x y)
  rw [ite_eq_right hxy] at hh
  apply hh.congr_fun
  intro k
  rw [column_eq hs k hxy,mul_assoc,mul_comm (kernel s x y)]

variable [IsUltrametricDist K]

theorem column_bound (h : RootsData S a c d η) (hs : s ≤ 1)
    {l : List K} (hl : l.Nodup) (he : l.toFinset = S) (k : ℕ) :
    ‖a k * pairs (column s k) l‖ ≤ η * ‖c‖ := by
  rw [column_trace hl,he,mul_add,Finset.mul_sum]
  apply (norm_add_le_max _ _).trans
  refine max_le (norm_sum_le_of_forall_le_of_nonneg (mul_nonneg h.nonneg (norm_nonneg _)) ?_) ?_
  · intro i hi
    rw [mem_range] at hi
    rw [← mul_assoc,norm_mul]
    have h2 := moment_norm h.bounded (4*(k-1-i)+2)
    refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans ?_
    rw [mul_one,norm_mul]
    rcases le_or_gt k d with hk|hk
    · exact (mul_le_mul (h.integral _) (moment_small h (by omega)) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _)
    exact mul_le_mul (h.tail _ hk) (moment_bound h _) (norm_nonneg _) h.nonneg
  by_cases heq : k = d
  · subst k
    rw [(CharP.cast_eq_zero_iff K 2 d).mpr h.even,zero_mul,mul_zero,norm_zero]
    exact mul_nonneg h.nonneg (norm_nonneg _)
  rw [mul_left_comm,norm_mul]
  refine (mul_le_mul_of_nonneg_right (norm_natCast_le_one K k) (norm_nonneg _)).trans ?_
  rw [one_mul,norm_mul]
  rcases lt_or_gt_of_ne heq with hk|hk
  · exact (mul_le_mul (h.integral _) (moment_small h (by omega)) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  exact mul_le_mul (h.tail _ hk) (moment_bound h _) (norm_nonneg _) h.nonneg

theorem kernel_bound (h : RootsData S a c d η) (hs : s ≤ 1)
    {l : List K} (hl : l.Nodup) (he : l.toFinset = S) :
    ‖pairs (kernel s) l‖ ≤ η := by
  have hh := norm_hasSum (pairs_series h hs hl he) (mul_nonneg h.nonneg (norm_nonneg _))
    (column_bound h hs hl he)
  rw [norm_mul,mul_comm η] at hh
  exact le_of_mul_le_mul_left hh (norm_pos_iff.mpr h.nonzero)

end CP20.Disc
