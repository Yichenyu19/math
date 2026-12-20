import CP20.LinearTest

/-!
# Constant-field prime powers and exact von Mangoldt mass

The complete-degree mass is derived from the actual divisor opening.
Upper-bound the contribution of nonsimple powers by mapping each one
to its unique prime base, of degree at most half of the total degree.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Divisor
variable {K : Type} [Field K] [Fintype K]

omit [Fintype K] in
theorem mangoldt_prime {P : K[X]} (hp : P.Monic) (hi : Irreducible P) :
    mangoldt P = P.natDegree := by
  simpa using mangoldt_power hp hi (n := 1) one_ne_zero

theorem total_mass (K : Type) [Field K] [Fintype K] {n : ℕ} (hn : 0 < n) :
    ∑ Y ∈ monics K n, mangoldt Y = Fintype.card K ^ n := by
  have hn0 : (n:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum : (∑ Y ∈ monics K n, (mangoldt Y : ℚ)) / n =
      ∑ j ∈ Finset.range (n+1), (((Fintype.card K : ℤ)^(n-j) * muSum K j : ℤ):ℚ) *
        (1-j/(n:ℚ)) := by
    rw [div_eq_mul_inv,Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    calc
      _ = ∑ Y ∈ monics K n, ∑ j ∈ Finset.range (n+1),
            (B Y j:ℚ) * (1-j/(n:ℚ)) := by
        refine Finset.sum_congr rfl fun Y hY => ?_
        obtain ⟨hm,rfl⟩ := mem_monics.mp hY
        exact opening hm hn
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← B_sum K (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),Int.cast_sum,
          Finset.sum_mul]
  have he : n+1 = 2+(n-1) := by omega
  rw [he,Finset.sum_range_add] at hsum
  have hz : ∀ i : ℕ, muSum K (2+i) = 0 := fun _ => complete_cancellation K (by omega)
  simp only [hz,mul_zero,Int.cast_zero,zero_mul,Finset.sum_const_zero,add_zero] at hsum
  rw [Finset.sum_range_succ,Finset.sum_range_one,muSum_zero,muSum_one] at hsum
  have hn' : (Fintype.card K:ℚ)^(n-1) * Fintype.card K = (Fintype.card K:ℚ)^n := by
    rw [← pow_succ,Nat.sub_add_cancel hn]
  simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_neg,
    Nat.cast_zero,Nat.cast_one,Nat.sub_zero,zero_div,sub_zero,mul_one,mul_neg,hn'] at hsum
  have h : (∑ Y ∈ monics K n, (mangoldt Y : ℚ)) = (Fintype.card K:ℚ)^n := by
    rw [div_eq_iff hn0] at hsum
    rw [hsum]
    field_simp
    ring
  exact_mod_cast h

theorem mass_bound (K : Type) [Field K] [Fintype K] (n : ℕ) :
    ∑ Y ∈ monics K n, mangoldt Y ≤ Fintype.card K ^ n := by
  by_cases hn : 0 < n
  · exact le_of_eq (total_mass K hn)
  have h0 : ∑ Y ∈ monics K n, mangoldt Y = 0 := by
    refine Finset.sum_eq_zero fun Y hY => ?_
    obtain ⟨hm,hd⟩ := mem_monics.mp hY
    rw [hm.natDegree_eq_zero.mp (by omega)]
    simp [mangoldt,primes]
  rw [h0]
  exact Nat.zero_le _

theorem small_total (K : Type) [Field K] [Fintype K] (m : ℕ) :
    ∑ Y ∈ (Finset.range (m+1)).biUnion (monics K), mangoldt Y ≤
      2 * Fintype.card K ^ m := by
  have hd : (↑(Finset.range (m+1)) : Set ℕ).PairwiseDisjoint (monics K) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun _ hi hj => ?_
    exact hij ((mem_monics.mp hi).2.symm.trans (mem_monics.mp hj).2)
  rw [Finset.sum_biUnion hd]
  refine (Finset.sum_le_sum (fun i _ => mass_bound K i)).trans ?_
  clear hd
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have hp : 2 * Fintype.card K ^ m ≤ Fintype.card K ^ (m+1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hq
    omega

omit [Fintype K] in
theorem base_of_power {Y : K[X]} (hY : Y.Monic) (hi : ¬Irreducible Y)
    (hp : mangoldt Y ≠ 0) :
    ∃ P : K[X], P.Monic ∧ Irreducible P ∧ P.natDegree ≤ Y.natDegree/2 ∧
      mangoldt Y = mangoldt P ∧ Y = P ^ (Y.natDegree / P.natDegree) := by
  have h : ∃ (P : K[X]) (n : ℕ), Irreducible P ∧ P.Monic ∧ n ≠ 0 ∧ Y = P^n :=
    by_contra fun h => hp (mangoldt_other hY h)
  obtain ⟨P,k,hp',hm,hk,rfl⟩ := h
  have hk1 : k ≠ 1 := fun e => hi (by simpa [e] using hp')
  have hdeg : 0 < P.natDegree := Nat.pos_of_ne_zero
    (fun e => hp'.not_isUnit (by rw [hm.natDegree_eq_zero.mp e]; exact isUnit_one))
  refine ⟨P,hm,hp',?_,?_,?_⟩
  · rw [natDegree_pow]
    have := Nat.mul_le_mul_right P.natDegree (show 2 ≤ k by omega)
    omega
  · rw [mangoldt_power hm hp' hk,mangoldt_prime hm hp']
  · rw [natDegree_pow,Nat.mul_div_cancel _ hdeg]

end CP20.Divisor
