import CP20.MergedPosition

/-!
# Uniform tails under addition, multiplication and substitution of a strict contraction
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist Filter Topology
namespace CP20.Tate
variable {K T ι : Type} [NormedField K] {A B : T → PowerSeries K}
variable {P : PowerSeries K} {q : K}

theorem Fades.uniform_const (h : Fades P) (T : Type) : UniformTail (fun _ : T => P) := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (h.norm.eventually_lt_const (show ‖(0:K)‖ < ε by rwa [norm_zero]))
  exact ⟨N,fun _ n hn => (hN n hn).le⟩

theorem uniform_rescale (h : ∀ x, Cap (A x) 1) (hq : ‖q‖ < 1) :
    UniformTail (fun x => rescale q (A x)) := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hε hq
  exact ⟨N,fun x n hn => ((h x).rescale_size q n).trans
    ((pow_le_pow_of_le_one (norm_nonneg _) hq.le hn).trans hN.le)⟩

variable [IsUltrametricDist K]

theorem UniformTail.add (ha : UniformTail A) (hb : UniformTail B) :
    UniformTail (fun x => A x + B x) := by
  intro ε hε
  obtain ⟨N,hN⟩ := ha ε hε
  obtain ⟨M,hM⟩ := hb ε hε
  refine ⟨max N M,?_⟩
  intro x n hn
  change ‖coeff n (A x+B x)‖ ≤ ε
  rw [map_add]
  exact (norm_add_le_max _ _).trans (max_le (hN _ _ (le_trans (le_max_left _ _) hn))
    (hM _ _ (le_trans (le_max_right _ _) hn)))

theorem UniformTail.mul (ha : UniformTail A) (hb : UniformTail B)
    (ua : ∀ x, Cap (A x) 1) (ub : ∀ x, Cap (B x) 1) :
    UniformTail (fun x => A x * B x) := by
  intro ε hε
  obtain ⟨N,hN⟩ := ha ε hε
  obtain ⟨M,hM⟩ := hb ε hε
  refine ⟨N+M,?_⟩
  intro x n hn
  change ‖coeff n (A x*B x)‖ ≤ ε
  rw [coeff_mul]
  apply norm_sum_le_of_forall_le_of_nonneg hε.le
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  rw [norm_mul]
  by_cases h : N ≤ p.1
  · exact (mul_le_of_le_one_right (norm_nonneg _) (ub _ _)).trans (hN _ _ h)
  exact (mul_le_of_le_one_left (norm_nonneg _) (ua _ _)).trans (hM _ _ (by omega))

theorem UniformTail.sum {f : ι → T → PowerSeries K} {s : Finset ι}
    (h : ∀ i ∈ s, UniformTail (f i)) :
    UniformTail (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty];exact (fades_zero K).uniform_const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end CP20.Tate
