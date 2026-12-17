import GreavesStateDivisorBox
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Exact independent finite-geometric law on the true divisor
states. Terminal atoms absorb the whole distributional tail. -/

open Finset Finsupp Real
open scoped BigOperators

namespace GreavesPowerState

noncomputable def tail (p e : ℕ) : ℝ :=
  1/(p:ℝ)^(liftedExponent e)

noncomputable def atom (p m e : ℕ) : ℝ :=
  tail p e - (if e < m then tail p (e+1) else 0)

noncomputable def W (Q t : ℕ) : ℝ :=
  ∏ p ∈ Q.primeFactors, atom p (Q.factorization p) (t.factorization p)

noncomputable def residueReserve (Q : ℕ) : ℝ :=
  ∏ p ∈ Q.primeFactors, (1-1/(p:ℝ))

theorem tail_zero (p : ℕ) : tail p 0 = 1 := by simp [tail,liftedExponent]

theorem tail_nonneg (p e : ℕ) : 0 ≤ tail p e := by unfold tail; positivity

theorem tail_step_le (p e : ℕ) (hp : p.Prime) : tail p (e+1) ≤ tail p e / (p:ℝ) := by
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  by_cases he : e = 0
  · subst e
    rw [tail_zero]
    change 1/(p:ℝ)^2 ≤ 1/(p:ℝ)
    exact div_le_div_of_nonneg_left (by norm_num) hp₀ (by nlinarith [mul_nonneg hp₀.le (sub_nonneg.mpr hp₁)])
  · have hs : liftedExponent (e+1) = liftedExponent e + 1 := by
      simp [liftedExponent,he]
    unfold tail
    rw [hs,pow_succ]
    field_simp [hp₀.ne']
    exact le_rfl

theorem atom_le_tail (p m e : ℕ) : atom p m e ≤ tail p e := by
  unfold atom
  split_ifs
  · exact sub_le_self _ (tail_nonneg ..)
  · simp

theorem atom_lower (p m e : ℕ) (hp : p.Prime) :
    tail p e * (1-1/(p:ℝ)) ≤ atom p m e := by
  have hstep := tail_step_le p e hp
  unfold atom
  split_ifs
  · calc
      _ = tail p e - tail p e/(p:ℝ) := by ring
      _ ≤ _ := sub_le_sub_left hstep _
  · rw [sub_zero]
    have hnon : 0 ≤ (1:ℝ)/(p:ℝ) := by positivity
    calc
      _ ≤ tail p e * 1 := mul_le_mul_of_nonneg_left (sub_le_self _ hnon) (tail_nonneg ..)
      _ = _ := mul_one _

theorem atom_nonneg (p m e : ℕ) (hp : p.Prime) : 0 ≤ atom p m e := by
  apply le_trans _ (atom_lower p m e hp)
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  exact mul_nonneg (tail_nonneg ..) (sub_nonneg.mpr ((div_le_one hp₀).mpr hp₁))

theorem sum_atom_tail (p m a : ℕ) (ha : a ≤ m) :
    ∑ e ∈ Finset.Icc a m, atom p m e = tail p a := by
  let f (e : ℕ) := if e ≤ m then tail p e else 0
  have he (e : ℕ) (he : e ∈ Finset.Icc a m) : atom p m e = f e - f (e+1) := by
    have h₀ : e ≤ m := (Finset.mem_Icc.mp he).2
    have h₁ : e < m ↔ e+1 ≤ m := by omega
    simp only [atom,f,if_pos h₀,h₁]
  rw [Finset.sum_congr rfl he]
  have htel (k : ℕ) (hk : a ≤ k) :
      (∑ e ∈ Finset.Icc a k, (f e-f (e+1))) = f a - f (k+1) := by
    induction k with
    | zero =>
      have ha : a = 0 := by omega
      subst a
      simp
    | succ k ih =>
      by_cases h : a≤k
      · rw [Finset.sum_Icc_succ_top (Nat.le_step h),ih h]
        ring
      · have h₁ : a = k+1 := by omega
        subst a
        simp
  rw [htel m ha]
  simp [f,ha]

theorem product_tail_eq_reciprocal {t Q : ℕ} (hQ : Q ≠ 0) (ht : t ∣ Q) :
    (∏ p ∈ Q.primeFactors, tail p (t.factorization p)) = 1/(h t:ℝ) := by
  simp only [tail,one_div,Finset.prod_inv_distrib]
  rw [h_as_prime_power_product hQ ht]
  push_cast
  rfl

theorem prob_nonneg (Q t : ℕ) : 0 ≤ W Q t :=
  Finset.prod_nonneg fun p hp => atom_nonneg p _ _ (Nat.prime_of_mem_primeFactors hp)

theorem prob_lower {Q t : ℕ} (hQ : Q ≠ 0) (ht : t ∣ Q) :
    (1/(h t:ℝ))*residueReserve Q ≤ W Q t := by
  rw [← product_tail_eq_reciprocal hQ ht,residueReserve,← Finset.prod_mul_distrib,W]
  apply Finset.prod_le_prod₀
  · intro p hp
    have hP := Nat.prime_of_mem_primeFactors hp
    have hp₀ : (0:ℝ) < p := by exact_mod_cast hP.pos
    have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast hP.pos
    exact mul_nonneg (tail_nonneg ..) (sub_nonneg.mpr ((div_le_one hp₀).mpr hp₁))
  · intro p hp
    exact atom_lower p _ _ (Nat.prime_of_mem_primeFactors hp)

theorem prob_upper {Q t : ℕ} (hQ : Q ≠ 0) (ht : t ∣ Q) :
    W Q t ≤ 1/(h t:ℝ) := by
  rw [← product_tail_eq_reciprocal hQ ht,W]
  exact Finset.prod_le_prod₀ (fun p hp => atom_nonneg p _ _ (Nat.prime_of_mem_primeFactors hp))
    (fun p _ => atom_le_tail p _ _)

theorem prob_divisibility_moment {Q u : ℕ} (hQ : Q ≠ 0) (hu : u ∣ Q) :
    (∑ t ∈ Q.divisors.filter (fun t => u ∣ t), W Q t) = 1/(h u:ℝ) := by
  classical
  have hu₀ := ne_zero_of_dvd_ne_zero hQ hu
  rw [← divisorBox_image hQ hu,Finset.sum_image (fun z _ z' _ h => stateOf_injective Q h)]
  have hW (z : Q.primeFactors → ℕ) :
      W Q (stateOf Q z) = ∏ p : Q.primeFactors, atom p.val (Q.factorization p.val) (z p) := by
    unfold W
    rw [← Finset.prod_coe_sort Q.primeFactors (fun p => atom p (Q.factorization p) ((stateOf Q z).factorization p))]
    apply Finset.prod_congr rfl
    intro p _
    rw [stateOf_factorization,dif_pos p.property]
  simp_rw [hW]
  unfold divisorExponentBox
  rw [← Finset.prod_univ_sum]
  have hT (p : Q.primeFactors) :
      (∑ e ∈ Finset.Icc (u.factorization p.val) (Q.factorization p.val), atom p.val (Q.factorization p.val) e) =
        tail p.val (u.factorization p.val) :=
    sum_atom_tail _ _ _ ((Nat.factorization_le_iff_dvd hu₀ hQ).mpr hu p.val)
  simp_rw [hT]
  calc
    _ = ∏ p ∈ Q.primeFactors, tail p (u.factorization p) :=
      Finset.prod_coe_sort Q.primeFactors (fun p => tail p (u.factorization p))
    _ = _ := product_tail_eq_reciprocal hQ hu

theorem prob_normalization {Q : ℕ} (hQ : Q ≠ 0) : (∑ t ∈ Q.divisors, W Q t) = 1 := by
  simpa [h] using (prob_divisibility_moment (u:=1) hQ (one_dvd Q))

#print axioms sum_atom_tail
#print axioms prob_nonneg
#print axioms prob_lower
#print axioms prob_upper
#print axioms prob_divisibility_moment
#print axioms prob_normalization
end GreavesPowerState
