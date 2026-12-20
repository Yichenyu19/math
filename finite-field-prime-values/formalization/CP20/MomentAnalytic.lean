import CP20.MergedPosition

/-!
# Integral dependence of the two symmetric root moments on prepared coefficients
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
namespace CP20.Tate.UniformRing
open CP20.Wild CP20.Roots
variable {K T : Type} [NormedField K] {R : UniformRing T K}
variable {A : T → PowerSeries K} {l : T → List K} {d : ℕ}

theorem pow_mem {f : T → K} (hf : R.Mem f) (n : ℕ) : R.Mem (fun x => f x^n) := by
  induction n with
  | zero => simp only [pow_zero];exact R.one
  | succ n ih => simp only [pow_succ];exact R.mul ih hf

theorem Series.rescaled (h : R.Series A) {z : K} (hz : ‖z‖ ≤ 1) :
    R.Series (fun x => rescale z (A x)) := by
  intro j
  simp only [coeff_rescale]
  exact R.mul (R.constant _ (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hz)) (h j)

theorem Series.orbit (h : R.Series A) (t : List K) (ht : ∀ z ∈ t, ‖z‖ ≤ 1) :
    R.Series (fun x => orbitProduct t (A x)) := by
  induction t with
  | nil =>
    simpa [orbitProduct] using R.X_series 0
  | cons z t ih =>
    exact (h.rescaled (ht _ (List.mem_cons_self ..))).mul
      (ih (fun _ hz => ht _ (List.mem_cons_of_mem _ hz)))

variable [CharP K 2] [IsAlgClosed K]

omit [CharP K 2] in
theorem power_orbit (h : R.Series (fun x => revProd (l x))) {n : ℕ} (hn : 0 < n) :
    R.Series (fun x => powerProduct (l x) n n) := by
  have hh := h.orbit (unity K n) (fun z hz => (norm_unity hn hz).le)
  simpa only [orbit_powers hn] using hh

theorem double_moment (h : R.Series (fun x => revProd (l x))) {n : ℕ} (hn : 0 < n) :
    R.Mem (fun x => doublePower (l x) n) := by
  simp only [← power_second _ _ hn]
  exact power_orbit h hn _

variable [IsUltrametricDist K]

theorem single_moment (h : R.Series (fun x => revProd (l x))) (hl : ∀ x, (l x).length = d)
    (n : ℕ) : R.Mem (fun x => ps (l x) n) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp only [ps_zero,hl]
    exact R.constant _ (norm_natCast_le_one _ _)
  simp only [← power_first _ _ hn]
  exact power_orbit h hn _

theorem pair_column (h : R.Series (fun x => revProd (l x))) (hl : ∀ x, (l x).length = d)
    (k : ℕ) : R.Mem (fun x => pairs (wildColumn 1 k) (l x)) := by
  simp only [wild_trace (by decide : 1 ≤ 1)]
  refine R.add (R.add ?_ ?_) ?_
  · exact R.sum (u:=fun i x => ps (l x) (index 1 i)*ps (l x) (index 1 (k-1-i))) _
      (fun i _ => R.mul (single_moment h hl _) (single_moment h hl _))
  · exact R.mul (R.constant _ (norm_natCast_le_one _ _)) (pow_mem (single_moment h hl _) _)
  by_cases hk : 2 ∣ k
  · simp only [ite_eq_left hk];exact R.zero
  simp only [ite_eq_right hk]
  exact double_moment h (by unfold pivot;omega)

end CP20.Tate.UniformRing
