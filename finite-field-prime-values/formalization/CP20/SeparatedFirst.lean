import CP20.SeparatedSplits

/-!
# The admissible case reduces to the first nonvanishing trace
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild CP20.Roots
variable {K ι : Type} [NontriviallyNormedField K]
variable {Y : ι → PowerSeries K} {H : Finset ι} {m i j : ℕ} {g τ : K}

def SepPermitted (Y : ι → PowerSeries K) (H : Finset ι) (m : ℕ) (g τ : K) : Prop :=
  Vseries Y H = 0 ∧
    (H = ∅ ∨ ∃ i, First (J Y 0) (J Y 1) H i ∧ ‖τ‖^(expQ (jump m i)) < ‖g‖)

theorem jump_error_lt (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ < 1)
    (hb : ‖g‖ ≤ ‖τ‖^(expQ j)) :
    1 ≤ ‖g‖⁻¹ * ‖τ‖^(expQ j) ∧
    max ((max ‖g‖ ‖τ‖)^2) (‖g‖⁻¹ * ‖τ‖^(expQ (j+1))) < ‖g‖⁻¹ * ‖τ‖^(expQ j) := by
  have h1 : 1 ≤ ‖g‖⁻¹ * ‖τ‖^(expQ j) := by
    rw [le_inv_mul_iff₀ hg,mul_one];exact hb
  have ht : 0 < ‖τ‖ := by
    by_contra! h
    have h2 := le_antisymm h (norm_nonneg _)
    have h3 : expQ j ≠ 0 := (show 0 < expQ j from expQ_strict.monotone
      (show 0 ≤ j from Nat.zero_le _)).ne'
    rw [h2,zero_pow h3] at hb
    exact hg.not_ge hb
  exact ⟨h1,max_lt ((pow_lt_one₀ (le_max_of_le_left hg.le) (max_lt hg' hτ)
    (by decide : (2:ℕ) ≠ 0)).trans_le h1) (mul_lt_mul_of_pos_left
      (pow_lt_pow_right_of_lt_one₀ ht hτ (expQ_strict (Nat.lt_succ_self _))) (inv_pos.mpr hg))⟩

variable [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K 2]
variable {A : ℕ → PowerSeries K}

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] in
theorem admissible_statistic (hc : ∀ a ∈ H, ‖coeff 1 (Y a)‖ = 1)
    (hv : Vseries Y H = 0) (A : ℕ → PowerSeries K) (m : ℕ) (g τ : K) :
    separatedStatistic A Y H m g τ = g⁻¹*clusterTrace (headPoly A 0 m) Y H τ := by
  have hc' (a) (ha : a ∈ H) : J Y 1 a ≠ 0 :=
    norm_ne_zero_iff.mp ((hc a ha).trans_ne one_ne_zero)
  obtain ⟨hz,_,hd,_⟩ := sheet_admissible hc' hv
  unfold Admissible at hz
  simp [separatedStatistic,singleStatistic,singleMain,leadingPart,singleRest,hd,hz,hv]

theorem separated_first (hA : ∀ k ≤ m, Cap (A k) 1) (ht : ‖coeff 0 (A m)‖ = 1)
    (hy : ∀ a ∈ H, Cap (Y a) 1) (hc : ∀ a ∈ H, ‖coeff 1 (Y a)‖ = 1)
    (hm : 0 < m) (he : 4 ∣ m) (hg : 0 < ‖g‖) (hg' : ‖g‖ < 1) (hτ : ‖τ‖ < 1)
    (hv : Vseries Y H = 0) (hi : First (J Y 0) (J Y 1) H i)
    (l : ι → List K) (hl : ∀ a ∈ H, ↑(l a) = separatedRoots g τ A m (Y a)) :
    let j := jump m i
    let Z := ∑ a ∈ H, orient (l a)
    Near (max ((max ‖g‖ ‖τ‖)^2) (‖g‖⁻¹ * ‖τ‖^(expQ (j+1)))) (Z^2+Z)
      (g⁻¹*τ^(expQ j)*jumpTrace (headPoly A 0 m) Y H j) := by
  have hp := ((paper_separated_sign hA ht hy hc hm he hg hg' hτ).2.2 l hl).1
  rw [admissible_statistic hc hv] at hp
  have hb := ((cluster_jump (head_peak hA ht hm) (by omega) hy hc hτ hi).2).mul_left
    (le_refl ‖g⁻¹‖)
  rw [norm_inv,← mul_assoc] at hb
  exact Near.trans (le_trans hp (le_max_left _ _)) (le_trans hb (le_max_right _ _))

end CP20.Tate
