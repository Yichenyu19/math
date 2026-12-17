import GreavesBracketCoeffs
import Mathlib.Analysis.SpecificLimits.Normed

/-! Uniform two-sided error, coefficient bounds, and exact agreement
with the class-test input representation. -/
noncomputable section
namespace GreavesBracket
open Finset GreavesFinite Filter
open scoped BigOperators
set_option linter.unusedSectionVars false

variable {J : Type*} [Fintype J] [DecidableEq J]

def primeProduct (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1-(1 : ℝ)/(p : ℝ))

theorem prod_avoidance_partition (P : Finset ℕ) (A : J → Finset ℕ)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j))) (hP : packUnion A = P) (f : ℕ → ℝ) :
    (∏ i, avoidance (A i) f) = avoidance P f := by
  unfold avoidance
  rw [← prod_biUnion (pack_pairwise A A (fun _ => Subset.rfl) hDis), ← packUnion, hP]

theorem avoidance_point (P : Finset ℕ) (v : ℕ) :
    avoidance P (fun p => oneIf (p ∣ v)) = oneIf (∀ p ∈ P, ¬p ∣ v) := by
  by_cases h : ∀ p ∈ P, ¬p ∣ v
  · rw [oneIf_of_true h]
    unfold avoidance
    rw [prod_congr rfl (g := fun _ => (1 : ℝ))]
    · simp
    · intro p hp
      simp [h p hp]
  · rw [oneIf_of_false h]
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    unfold avoidance
    rw [← prod_erase_mul _ _ hp]
    simp [hd]

theorem bracket_pointwise (P : Finset ℕ) (A : J → Finset ℕ) (k : J → ℕ)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hPrime : ∀ i p, p ∈ A i → p.Prime) (hP : packUnion A = P) (v : ℕ) :
    divisorTest (lowerCoeffs A k) v ≤ oneIf (∀ p ∈ P, ¬p ∣ v) ∧
      oneIf (∀ p ∈ P, ¬p ∣ v) ≤ divisorTest (upperCoeffs A k) v := by
  have h := bracket_with_band_truncations (univ : Finset J) A k
    (fun p => oneIf (p ∣ v)) (fun _ _ _ _ => ⟨oneIf_nonneg _,oneIf_le_one _⟩)
  dsimp only at h
  rw [prod_avoidance_partition P A hDis hP,avoidance_point] at h
  unfold divisorTest
  rw [lower_expansion A k hDis hPrime _ _ (point_score v),
    upper_expansion A k hDis hPrime _ _ (point_score v)]
  exact h

theorem one_sub_ge_exp_neg_two {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1/2) :
    Real.exp (-2*z) ≤ 1-z := by
  have h := Real.add_one_le_exp (2*z)
  have hp : 0 ≤ 1-z := by linarith
  have h' := mul_le_mul_of_nonneg_right h hp
  have h₁ : 1 ≤ Real.exp (2*z)*(1-z) := by
    have hz : 0 ≤ z*(1-2*z) := mul_nonneg h0 (by linarith)
    nlinarith only [h',hz]
  have he : Real.exp (2*z)*Real.exp (-2*z) = 1 := by
    rw [← Real.exp_add,show 2*z+(-2*z) = 0 by ring,Real.exp_zero]
  apply le_of_mul_le_mul_left (a := Real.exp (2*z)) _ (Real.exp_pos _)
  rwa [he]

theorem reciprocal_avoidance_nonzero (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (C : ℝ)
    (hC : ∑ p ∈ P, (1 : ℝ)/(p : ℝ) ≤ C) :
    Real.exp (-2*C) ≤ primeProduct P := calc
  _ ≤ Real.exp (-2*(∑ p ∈ P, (1 : ℝ)/(p : ℝ))) := Real.exp_le_exp.mpr (by linarith)
  _ = ∏ p ∈ P, Real.exp (-2*((1 : ℝ)/(p : ℝ))) := by rw [mul_sum,Real.exp_sum]
  _ ≤ _ := prod_le_prod₀ (fun _ _ => Real.exp_nonneg _) (fun p hp =>
    one_sub_ge_exp_neg_two (by positivity) (one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (hP p hp).two_le)))

theorem band_relative_gap_bound (A : Finset ℕ) (k : ℕ)
    (hP : ∀ p ∈ A, p.Prime) (C : ℝ) (hC : 0 ≤ C) (hMass : ∑ p ∈ A,(1 : ℝ)/(p : ℝ) ≤ C) :
    elem A (fun p => (1 : ℝ)/(p : ℝ)) k / primeProduct A ≤
      Real.exp (2*C)*(C^k/(k.factorial : ℝ)) := by
  have hf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have h := elem_factorial_bound A (fun p => (1 : ℝ)/(p : ℝ)) k (by intros; positivity)
  have hp := pow_le_pow_left₀ (show 0 ≤ ∑ p ∈ A, (1 : ℝ)/(p : ℝ) from sum_nonneg fun _ _ => by positivity) hMass k
  have hE : elem A (fun p => (1 : ℝ)/(p : ℝ)) k ≤ C^k/(k.factorial : ℝ) :=
    (le_div_iff₀ hf).mpr (by simpa [mul_comm] using h.trans hp)
  have hQ := reciprocal_avoidance_nonzero A hP C hMass
  have hQ0 : 0 < primeProduct A := (Real.exp_pos _).trans_le hQ
  calc
    _ ≤ (C^k/(k.factorial : ℝ))/primeProduct A := div_le_div_of_nonneg_right hE hQ0.le
    _ ≤ (C^k/(k.factorial : ℝ))/Real.exp (-2*C) := div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hQ
    _ = _ := by rw [show -2*C = -(2*C) by ring,Real.exp_neg,div_inv_eq_mul,mul_comm]

theorem bracket_reciprocal_mean (P : Finset ℕ) (A : J → Finset ℕ) (k : J → ℕ)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hPrime : ∀ i p, p ∈ A i → p.Prime) (hP : packUnion A = P)
    (C σ : ℝ) (hC : 0 ≤ C)
    (hMass : ∀ i, ∑ p ∈ A i, (1 : ℝ)/(p : ℝ) ≤ C)
    (hTail : Real.exp (2*C)*(∑ i, C^(2*k i+2)/((2*k i+2).factorial : ℝ)) ≤ σ) :
    |testMean (upperCoeffs A k)-primeProduct P| ≤ σ*Real.exp σ*primeProduct P ∧
      |testMean (lowerCoeffs A k)-primeProduct P| ≤ σ*Real.exp σ*primeProduct P := by
  let f := fun p : ℕ => (1 : ℝ)/(p : ℝ)
  let q := fun i => avoidance (A i) f
  let u := fun i => upper (A i) f (k i)
  let g := fun i => elem (A i) f (2*k i+2)
  have hw : ∀ i p, p ∈ A i → 0 ≤ f p ∧ f p ≤ 1 := by
    intro i p hp
    exact ⟨by positivity,by have h := (hPrime i p hp).two_le; dsimp [f]; exact div_le_one_of_le₀ (by exact_mod_cast (show 1 ≤ p by omega)) (by positivity)⟩
  have hBQ : ∀ i, lower (A i) f (k i) ≤ q i ∧ q i ≤ u i ∧ u i - lower (A i) f (k i) = g i :=
    fun i => upper_lower_avoidance (A i) f (k i) (hw i)
  have hT : ∑ i, g i/q i ≤ σ := calc
    _ ≤ ∑ i, Real.exp (2*C)*(C^(2*k i+2)/((2*k i+2).factorial : ℝ)) := by
      exact sum_le_sum (fun i _ => band_relative_gap_bound (A i) (2*k i+2) (hPrime i) C hC (hMass i))
    _ ≤ _ := by rw [← mul_sum]; exact hTail
  have hp : ∏ i, q i = primeProduct P := prod_avoidance_partition P A hDis hP f
  have hg : ∀ i, u i-q i ≤ g i := fun i => by linarith [(hBQ i).1,(hBQ i).2.2]
  have hB := production_bounds (univ : Finset J) q u g
    (fun i _ => ((Real.exp_pos _).trans_le (reciprocal_avoidance_nonzero (A i) (hPrime i) C (hMass i))).le)
    (fun i _ => (hBQ i).2.1) (fun i _ => hg i)
  have hR := relative_bracket (univ : Finset J) q u g σ
    (fun i _ => (Real.exp_pos _).trans_le (reciprocal_avoidance_nonzero (A i) (hPrime i) C (hMass i)))
    (fun i _ => (hBQ i).2.1) (fun i _ => hg i) hT
  dsimp only at hR
  unfold testMean
  rw [upper_expansion A k hDis hPrime _ _ mean_score,
    lower_expansion A k hDis hPrime _ _ mean_score]
  rw [← hp,abs_of_nonneg (sub_nonneg.mpr hB.2),abs_of_nonpos (sub_nonpos.mpr hB.1),neg_sub]
  exact hR

/-- A single truncation offset works for every finite number of bands. -/
theorem choose_uniform_floor (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∃ (m : ℕ) (σ : ℝ), 0 < σ ∧ σ*Real.exp σ ≤ η ∧ ∀ n : ℕ,
      Real.exp (2*C)*(∑ i : Fin n, C^(2*(m+i.val)+2)/((2*(m+i.val)+2).factorial : ℝ)) ≤ σ := by
  let σ := min 1 (η / Real.exp 1)
  have hσ : 0 < σ := lt_min (by norm_num) (div_pos hη (Real.exp_pos _))
  have hσe : σ*Real.exp σ ≤ η := calc
    _ ≤ σ*Real.exp 1 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (min_le_left _ _)) hσ.le
    _ ≤ _ := (le_div_iff₀ (Real.exp_pos _)).mp (min_le_right 1 (η/Real.exp 1))
  let f := fun j : ℕ => C^j/(j.factorial : ℝ)
  let g := fun j : ℕ => f (2*j+2)
  have hfs : Summable f := Real.summable_pow_div_factorial C
  have hgs : Summable g := hfs.comp_injective (show Function.Injective (fun j : ℕ => 2*j+2) from by intro a b hab; change 2*a+2 = 2*b+2 at hab; omega)
  have hlim := tendsto_sum_nat_add g
  have hsmall : 0 < σ/Real.exp (2*C) := div_pos hσ (Real.exp_pos _)
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hsmall))
  refine ⟨m,σ,hσ,hσe,?_⟩
  intro n
  have h := hm m (le_refl _)
  rw [mul_comm]
  apply (le_div_iff₀ (Real.exp_pos _)).mp
  change (∑ i : Fin n,g (m+i.val)) ≤ σ/Real.exp (2*C)
  calc
    (∑ i : Fin n,g (m+i.val)) = ∑ j ∈ range n,g (j+m) := by simpa only [add_comm m] using Fin.sum_univ_eq_sum_range (fun j => g (j+m)) n
    _ ≤ ∑' j : ℕ,g (j+m) := Summable.sum_le_tsum _ (fun _ _ => by unfold g f; positivity) (hgs.comp_injective (fun _ _ hab => Nat.add_right_cancel hab))
    _ ≤ _ := h.le

end GreavesBracket
#print axioms GreavesBracket.bracket_pointwise
#print axioms GreavesBracket.bracket_reciprocal_mean
#print axioms GreavesBracket.choose_uniform_floor
