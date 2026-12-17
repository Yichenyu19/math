import GreavesAtomWeakConvergence

/-! Specialization to both R36 prime atom measures and actual deletions. -/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Nat.Prime Topology Interval

namespace GreavesMertens

noncomputable def retainedPrimes (D : ℝ) (S E : Finset ℕ) : Finset ℕ :=
  Nat.primesLE ⌊D⌋₊ \ (S ∪ E)

theorem atomBand_retainedPrimes_eq {D l r : ℝ} (hD : 1 < D) (hr : r ≤ 1)
    (S E : Finset ℕ) :
    atomBand (retainedPrimes D S E) (primePosition D) l r =
      primeBand (D^l) (D^r) \ (S ∪ E) := by
  have hD₀ : 0 < D := by linarith
  have hDl := log_pos hD
  ext p
  rw [atomBand,Finset.mem_filter,retainedPrimes,Finset.mem_sdiff,Finset.mem_sdiff,
    mem_primeBand (rpow_nonneg hD₀.le _) (rpow_nonneg hD₀.le _),
    Nat.mem_primesLE,Nat.le_floor_iff hD₀.le]
  constructor
  · rintro ⟨⟨⟨_,hp⟩,hse⟩,hl,hrp⟩
    have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
    have h₁ := (lt_div_iff₀ hDl).mp hl
    have h₂ := (div_le_iff₀ hDl).mp hrp
    change l*log D < log (p:ℝ) at h₁
    change log (p:ℝ) ≤ r*log D at h₂
    rw [← log_rpow hD₀] at h₁ h₂
    exact ⟨⟨(log_lt_log_iff (rpow_pos_of_pos hD₀ _) hp₀).mp h₁,
      (log_le_log_iff hp₀ (rpow_pos_of_pos hD₀ _)).mp h₂,hp⟩,hse⟩
  · rintro ⟨⟨hl,hrp,hp⟩,hse⟩
    have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hpD : (p:ℝ) ≤ D := hrp.trans ((rpow_le_rpow_of_exponent_le hD.le hr).trans_eq (rpow_one D))
    have hl' := (log_lt_log_iff (rpow_pos_of_pos hD₀ _) hp₀).mpr hl
    have hr' := log_le_log hp₀ hrp
    rw [log_rpow hD₀] at hl' hr'
    exact ⟨⟨⟨hpD,hp⟩,hse⟩,(lt_div_iff₀ hDl).mpr hl',(div_le_iff₀ hDl).mpr hr'⟩

private theorem θ_nonnegative {p : ℕ} {θ : ℝ} (hθ : 1/((p:ℝ)+1) ≤ θ) :
    0 ≤ θ := (by positivity : 0 ≤ 1/((p:ℝ)+1)).trans hθ

private theorem odds_nonnegative {p : ℕ} (hp : p.Prime) {θ : ℝ}
    (hθ : 1/((p:ℝ)+1) ≤ θ ∧ θ ≤ 1/(p:ℝ)) : 0 ≤ θ/(1-θ) := by
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : (0:ℝ) < p := by linarith
  have hθ₁ := hθ.2.trans_lt ((div_lt_iff₀ hp₀).mpr (show 1 < 1*(p:ℝ) by linarith))
  exact div_nonneg (θ_nonnegative hθ.1) (sub_nonneg.mpr hθ₁.le)

/-- Tested weak convergence on any fixed positive coordinate window,
with parameters, deletions and probabilities allowed to move with j. -/
theorem retained_prime_atoms_test_tendsto {ι : Type*} {F : Filter ι}
    (D h₀ : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ)
    (hD : Tendsto D F atTop) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hvalid : ∀ᶠ j in F, h₀ j ≤ a ∧ S j ⊆ Nat.primesLE ⌊D j ^ h₀ j⌋₊ ∧
      (∀ p ∈ E j, p.Prime) ∧ (∏ p ∈ E j, (p : ℝ)) ≤ D j^(4:ℝ) ∧
      ∀ p ∈ retainedPrimes (D j) (S j) (E j), 1/((p:ℝ)+1) ≤ θ j p ∧ θ j p ≤ 1/(p:ℝ))
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (fun j => ∑ p ∈ primeBand (D j^a) (D j^b) \ (S j ∪ E j),
      θ j p * f (primePosition (D j) p)) F (𝓝 (∫ t in a..b, f t/t)) ∧
    Tendsto (fun j => ∑ p ∈ primeBand (D j^a) (D j^b) \ (S j ∪ E j),
      (θ j p/(1-θ j p)) * f (primePosition (D j) p)) F (𝓝 (∫ t in a..b, f t/t)) := by
  let R (j : ι) := retainedPrimes (D j) (S j) (E j)
  let x (j : ι) := primePosition (D j)
  let w (j : ι) (p : ℕ) := θ j p/(1-θ j p)
  have hweights : ∀ᶠ j in F, ∀ p ∈ R j, 0 ≤ θ j p ∧ 0 ≤ w j p := by
    filter_upwards [hvalid] with j hj p hp
    have hP := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
    exact ⟨θ_nonnegative (hj.2.2.2.2 p hp).1,odds_nonnegative hP (hj.2.2.2.2 p hp)⟩
  have hglobal (l r : ℝ) (hl : a ≤ l) (hlr : l ≤ r) (hr : r ≤ b) :
      Tendsto (fun j => ∑ p ∈ atomBand (R j) (x j) l r, θ j p) F (𝓝 (log (r/l))) ∧
      Tendsto (fun j => ∑ p ∈ atomBand (R j) (x j) l r, w j p) F (𝓝 (log (r/l))) := by
    have hbound (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in F,
        |(∑ p ∈ atomBand (R j) (x j) l r, θ j p)-log (r/l)| < ε ∧
        |(∑ p ∈ atomBand (R j) (x j) l r, w j p)-log (r/l)| < ε := by
      filter_upwards [hvalid,hD.eventually (eventually_gt_atTop (1:ℝ)),
        hD.eventually (deleted_actual_band_eventually ha hε)] with j hj hjD hjBox
      have heq := atomBand_retainedPrimes_eq hjD (hr.trans hb) (S j) (E j) (l:=l)
      have hθ (p : ℕ) (hp : p ∈ primeBand (D j^l) (D j^r) \ (S j ∪ E j)) : 1/((p:ℝ)+1) ≤ θ j p ∧ θ j p ≤ 1/(p:ℝ) := by
        rw [← heq] at hp
        exact hj.2.2.2.2 p (Finset.mem_filter.mp hp).1
      simpa only [R,x,heq,w] using hjBox hl hlr (hr.trans hb) hj.1 (S j) (E j)
        hj.2.1 hj.2.2.1 hj.2.2.2.1 (θ j) hθ
    constructor <;> rw [Metric.tendsto_nhds] <;> intro ε hε
    · simpa only [Real.dist_eq] using (hbound ε hε).mono (fun j hj => hj.1)
    · simpa only [Real.dist_eq] using (hbound ε hε).mono (fun j hj => hj.2)
  have hθF := atomBand_test_tendsto R x θ ha hab
    (hweights.mono (fun _ hj p hp => (hj p hp).1)) (fun l r hl hlr hr => (hglobal l r hl hlr hr).1) hf
  have hwF := atomBand_test_tendsto R x w ha hab
    (hweights.mono (fun _ hj p hp => (hj p hp).2)) (fun l r hl hlr hr => (hglobal l r hl hlr hr).2) hf
  constructor
  · refine hθF.congr' ?_
    filter_upwards [hD.eventually (eventually_gt_atTop (1:ℝ))] with j hj
    simp only [R,x,atomBand_retainedPrimes_eq hj hb]
  · refine hwF.congr' ?_
    filter_upwards [hD.eventually (eventually_gt_atTop (1:ℝ))] with j hj
    simp only [R,x,w,atomBand_retainedPrimes_eq hj hb]

#print axioms atomBand_retainedPrimes_eq
#print axioms retained_prime_atoms_test_tendsto

end GreavesMertens

#print axioms GreavesMertens.θ_nonnegative

#print axioms GreavesMertens.odds_nonnegative
