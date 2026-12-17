import GreavesRealProfile
import GreavesRealCutoff
import GreavesPrimeFrequency

open Finset Real GreavesMertens
open scoped BigOperators Nat.Prime

namespace GreavesRealTail

noncomputable def bernoulliOdds (θ : ℕ → ℝ) (p : ℕ) : ℝ := θ p/(1-θ p)

theorem prime_tail_no_fourier :
    ∃ C : ℝ, ∀ (D : ℝ) (S : Finset ℕ) (θ : ℕ → ℝ)
      (hD : 2 ≤ D) (hS : S ⊆ Nat.primesLE ⌊D⌋₊)
      (hθ : ∀ p ∈ S, 0 ≤ θ p ∧ θ p ≤ 1/(p : ℝ))
      (F : Finset ℕ → ℝ) (L : ℝ),
      (∀ B ⊆ S, 1 < totalSize (primePosition D) B → subPacketCoeff F B = 0) →
      (∑ T ∈ S.powerset.filter (fun T => L < totalSize (primePosition D) T),
        productWeight (bernoulliOdds θ) T * |F T|) ≤
      exp (-L) * C *
        ∑ A ∈ S.powerset.filter (fun A => totalSize (primePosition D) A ≤ 2),
          productWeight (bernoulliOdds θ) A * |F A| := by
  classical
  obtain ⟨M₀,M₁,M₂,M₃,hf,hf',hf'',hm₀,hm₁,hm₂,hm₃⟩ := fixedCutoff_bounds
  let K₀ := frequencyPrefixConstant
  let K₁ := frequencySuffixConstant
  let C₀ := M₀+M₁*K₀+M₂*K₀^2/2+M₃*K₀^3*K₁/2
  refine ⟨exp 2 * C₀, ?_⟩
  intro D S θ hD hS hθ F L hlevel
  let x : ℕ → ℝ := fun p => if p ∈ S then primePosition D p else 1
  let w : ℕ → ℝ := fun p => if p ∈ S then bernoulliOdds θ p else 0
  let η : ℕ → ℝ := fun p => exp (x p)*w p
  let ps := S.sort
  have hps : ps.toFinset = S := S.sort_toFinset (· ≤ ·)
  have hnd : ps.Nodup := S.sort_nodup _
  have hprime (p : ℕ) (hp : p ∈ S) := Nat.prime_of_mem_primesLE (hS hp)
  have hD₀ : 0 ≤ D := by linarith
  have hlogD : 0 < log D := log_pos (by linarith)
  have hx : ∀ p, 0 < x p := by
    intro p
    by_cases hp : p ∈ S
    · have h1 : (1 : ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
      simp only [x, hp, ite_true, primePosition]
      exact div_pos (log_pos h1) hlogD
    · simp [x, hp]
  have hxu (p : ℕ) (hp : p ∈ S) : x p ≤ 1 := by
    have hpD : (p : ℝ) ≤ D :=
      (Nat.cast_le.mpr (Nat.mem_primesLE.mp (hS hp)).1).trans (Nat.floor_le hD₀)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hp).pos
    simp only [x, hp, ite_true, primePosition, div_le_one hlogD]
    exact log_le_log hp0 hpD
  have hw : ∀ p, 0 ≤ w p := by
    intro p
    by_cases hp : p ∈ S
    · have h1 : (1 : ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
      have hp0 : (0 : ℝ) < p := by linarith
      have hdiv : 1 / (p : ℝ) < 1 := (div_lt_iff₀ hp0).mpr (by simpa using h1)
      have hθ1 : θ p < 1 := (hθ p hp).2.trans_lt hdiv
      simpa only [w, hp, ite_true, bernoulliOdds] using
        (div_nonneg (hθ p hp).1 (sub_nonneg.mpr hθ1.le))
    · simp [w, hp]
  have hη : ∀ p, 0 ≤ η p := fun p => mul_nonneg (exp_nonneg _) (hw p)
  have hηeq (p : ℕ) (hp : p ∈ S) : η p = frequencyOdds D θ p := by
    simp [η, w, x, hp, frequencyOdds, bernoulliOdds]
  have hK₁ : 0 ≤ K₁ := by unfold K₁ frequencySuffixConstant; positivity
  have hfilter_l (u : ℝ) :
      S.filter (fun p => x p ≤ u) = S.filter (fun p => primePosition D p ≤ u) := by
    ext p
    simp only [Finset.mem_filter]
    by_cases hp : p ∈ S <;> simp [hp, x]
  have hfilter_r (u : ℝ) :
      S.filter (fun p => u < x p) = S.filter (fun p => u < primePosition D p) := by
    ext p
    simp only [Finset.mem_filter]
    by_cases hp : p ∈ S <;> simp [hp, x]
  have hpre (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) :
      (∑ p ∈ S.filter (fun p => x p ≤ u), η p*x p) ≤ K₀*u := by
    apply le_trans (b := ∑ p ∈ S.filter (fun p => primePosition D p ≤ u),
      frequencyOdds D θ p * primePosition D p) ?_
      (frequency_odds_bounds D S θ hD hS hθ hu hu').1
    apply le_of_eq
    apply Finset.sum_congr (hfilter_l u)
    intro p hp
    have hpS := (Finset.mem_filter.mp hp).1
    rw [hηeq p hpS]
    simp [x, hpS]
  have hsuf (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) :
      (∏ p ∈ S.filter (fun p => u < x p), (1+2*η p)) ≤ K₁/u^2 := by
    apply le_trans (b := ∏ p ∈ S.filter (fun p => u < primePosition D p),
      (1+2*frequencyOdds D θ p)) ?_
      (frequency_odds_bounds D S θ hD hS hθ hu hu').2
    apply le_of_eq
    apply Finset.prod_congr (hfilter_r u)
    intro p hp
    rw [hηeq p (Finset.mem_filter.mp hp).1]
  have horder : ps.Pairwise (fun p q => x p < x q) := by
    apply List.Pairwise.imp_of_mem _ (S.sortedLT_sort.pairwise)
    intro p q hp hq hpq
    have hpS : p ∈ S := hps ▸ List.mem_toFinset.mpr hp
    have hqS : q ∈ S := hps ▸ List.mem_toFinset.mpr hq
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime p hpS).pos
    have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
    simp only [x, hpS, hqS, ite_true, primePosition, div_lt_div_iff_of_pos_right hlogD]
    exact log_lt_log hp0 hpq'
  have hprof : profile (fun p => η p*x p) (fun p => 2*η p) x K₀ K₁ 0 ps := by
    apply profile_of_sorted_filters _ _ _ _ _ ps hnd horder
      (fun p => mul_nonneg (hη p) (hx p).le)
    · rw [hps]
      intro p hp
      exact hpre (x p) (hx p) (hxu p hp)
    · rw [hps]
      intro p hp
      exact hsuf (x p) (hx p) (hxu p hp)
  have hsum : (ps.map (fun p => η p*x p)).sum ≤ K₀ := by
    rw [← List.sum_toFinset _ hnd, hps]
    have hh : S.filter (fun p => x p ≤ 1) = S :=
      Finset.filter_true_of_mem (fun p hp => hxu p hp)
    simpa only [hh, mul_one] using hpre 1 (by norm_num) (by norm_num)
  have hcost (t : ℝ) :
      (∑ P ∈ S.powerset, productWeight η P * |finDiff x fixedCutoff P t|) ≤ C₀ := by
    rw [← hps]
    exact finset_difference_uniform_cost η x K₀ K₁ M₀ M₁ M₂ M₃ hη hx hK₁
      fixedCutoff (deriv fixedCutoff) (deriv (deriv fixedCutoff))
      (deriv (deriv (deriv fixedCutoff))) hf hf' hf'' hm₀ hm₁ hm₂ hm₃ ps hnd t hsum hprof
  have eqsize (P : Finset ℕ) (hP : P ⊆ S) :
      totalSize x P = totalSize (primePosition D) P := by
    apply Finset.sum_congr rfl
    intro p hp
    simp [x, hP hp]
  have eqwt (P : Finset ℕ) (hP : P ⊆ S) :
      productWeight w P = productWeight (bernoulliOdds θ) P := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [w, hP hp]
  have hlevel' : ∀ P ⊆ S, 1 < totalSize x P → subPacketCoeff F P = 0 := by
    intro P hP ht
    exact hlevel P hP (by simpa only [eqsize P hP] using ht)
  have htail := level_uniform_tail w x hw (fun p => (hx p).le) F fixedCutoff S C₀ L
    (fun _ => fixedCutoff_one) (fun _ => fixedCutoff_zero) hlevel' hcost
  have heq_lhs : (∑ T ∈ S.powerset.filter (fun T => L < totalSize x T),
        productWeight w T*|F T|) =
      ∑ T ∈ S.powerset.filter (fun T => L < totalSize (primePosition D) T),
        productWeight (bernoulliOdds θ) T*|F T| := by
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro P hp
    rw [eqsize P (Finset.mem_powerset.mp hp), eqwt P (Finset.mem_powerset.mp hp)]
  have heq_rhs : (∑ A ∈ S.powerset.filter (fun A => totalSize x A ≤ 2),
        productWeight w A*|F A|) =
      ∑ A ∈ S.powerset.filter (fun A => totalSize (primePosition D) A ≤ 2),
        productWeight (bernoulliOdds θ) A*|F A| := by
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro P hp
    rw [eqsize P (Finset.mem_powerset.mp hp), eqwt P (Finset.mem_powerset.mp hp)]
  rwa [heq_lhs, heq_rhs] at htail

#print axioms prime_tail_no_fourier

end GreavesRealTail
