import GreavesSingletonDomination

/-! The upper endpoint cannot carry a limiting positive singleton atom. -/

open Set Finset Real Filter MeasureTheory
open scoped BigOperators Nat.Prime Topology Interval

namespace GreavesMertens

noncomputable def singletonRightPositiveMass (D : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ)
    (coef : Finset ℕ → ℝ) (η : ℝ) : ℝ :=
  ∑ p ∈ (smallPrimes D S E).filter (fun p => 1/2-η < primePosition D p),
    (θ p/(1-θ p))*max (coefficientKernel coef {p}) 0

theorem positive_singleton_no_right_escape {ι : Type*} {F : Filter ι}
    (D h₀ : ι → ℝ) (S E : ι → Finset ℕ) (θ : ι → ℕ → ℝ)
    (coef : ι → Finset ℕ → ℝ) (hD : Tendsto D F atTop) (hh₀ : Tendsto h₀ F (𝓝 0))
    (hvalid : ∀ᶠ j in F, S j ⊆ Nat.primesLE ⌊D j ^ h₀ j⌋₊ ∧
      (∀ p ∈ E j, p.Prime) ∧ (∏ p ∈ E j, (p : ℝ)) ≤ D j^(4:ℝ) ∧
      ∀ p ∈ retainedPrimes (D j) (S j) (E j), 1/((p:ℝ)+1) ≤ θ j p ∧ θ j p ≤ 1/(p:ℝ))
    (hdom : ∀ᶠ j in F, ∀ p ∈ smallPrimes (D j) (S j) (E j), 1/4 ≤ primePosition (D j) p →
      max (coefficientKernel (coef j) {p}) 0 ≤ 56/(1/4:ℝ)) :
    ∀ ε > 0, ∃ η : ℝ, 0 < η ∧ η ≤ 1/8 ∧ ∀ᶠ j in F,
      singletonRightPositiveMass (D j) (S j) (E j) (θ j) (coef j) η < ε := by
  intro ε hε
  let η : ℝ := min (1/8) (ε/2241)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη₁ : η ≤ 1/8 := min_le_left ..
  have hη₂ : η ≤ ε/2241 := min_le_right ..
  let l : ℝ := 1/2-η
  let r : ℝ := 1/2
  have hl : 1/4 ≤ l := by dsimp [l]; linarith
  have hlr : l ≤ r := by dsimp [l,r]; linarith
  have hr : r ≤ 1 := by norm_num [r]
  have hl₀ : 0 < l := by linarith
  have hr₀ : 0 < r := hl₀.trans_le hlr
  have hlog : log (r/l) ≤ 4*η := by
    have hh := log_le_sub_one_of_pos (div_pos hr₀ hl₀)
    have he : r/l-1 = η/l := by
      calc
        _ = r/l-l/l := by rw [div_self hl₀.ne']
        _ = _ := by rw [← sub_div]; congr 1; dsimp [r,l]; ring
    have hb := (div_le_iff₀ hl₀).mpr (show η ≤ (4*η)*l by
      nlinarith only [mul_nonneg hη.le (show 0 ≤ l-1/4 by linarith)])
    linarith only [hh,he,hb]
  refine ⟨η,hη,hη₁,?_⟩
  filter_upwards [hvalid,hdom,hD.eventually (eventually_gt_atTop (1:ℝ)),
    hh₀.eventually (gt_mem_nhds (show (0:ℝ)<1/4 by norm_num)),
    hD.eventually (deleted_actual_band_eventually (show (0:ℝ)<1/4 by norm_num) hη)]
    with j hj hd hjD hjcut hjBox
  let K := (smallPrimes (D j) (S j) (E j)).filter (fun p => l < primePosition (D j) p)
  let w (p : ℕ) := θ j p/(1-θ j p)
  have hK : K = primeBand (D j^l) (D j^r) \ (S j ∪ E j) := by
    rw [← atomBand_retainedPrimes_eq hjD hr]
    ext p
    simp only [K,smallPrimes,atomBand,Finset.mem_filter,r]
    tauto
  have hR (p : ℕ) (hp : p ∈ K) : p ∈ retainedPrimes (D j) (S j) (E j) :=
    (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
  have hw (p : ℕ) (hp : p ∈ K) : 0 ≤ w p := by
    have hP := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp (hR p hp)).1
    have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hP.two_le
    have hp₀ : (0:ℝ) < p := by linarith
    have hθ := hj.2.2.2 p (hR p hp)
    have hθ₀ : 0 ≤ θ j p := (by positivity : 0 ≤ 1/((p:ℝ)+1)).trans hθ.1
    have hθ₁ := hθ.2.trans_lt ((div_lt_iff₀ hp₀).mpr (show 1 < 1*(p:ℝ) by linarith))
    exact div_nonneg hθ₀ (sub_nonneg.mpr hθ₁.le)
  have hb := (hjBox hl hlr hr hjcut.le (S j) (E j) hj.1 hj.2.1 hj.2.2.1 (θ j)
    (fun p hp => hj.2.2.2 p (hR p (hK ▸ hp)))).2
  have hm : (∑ p ∈ K, w p) ≤ 5*η := by
    rw [hK]
    linarith only [(abs_lt.mp hb).2,hlog]
  change (∑ p ∈ K, w p*max (coefficientKernel (coef j) {p}) 0) < ε
  calc
    _ ≤ ∑ p ∈ K, (56/(1/4:ℝ))*w p := by
      apply Finset.sum_le_sum
      intro p hp
      rw [mul_comm (56/(1/4:ℝ))]
      exact mul_le_mul_of_nonneg_left
        (hd p (Finset.mem_filter.mp hp).1 (hl.trans (Finset.mem_filter.mp hp).2.le)) (hw p hp)
    _ ≤ 1120*η := by
      rw [← Finset.mul_sum]
      norm_num
      linarith only [hm]
    _ < _ := by linarith only [hη₂,hε]

#print axioms positive_singleton_no_right_escape
end GreavesMertens
