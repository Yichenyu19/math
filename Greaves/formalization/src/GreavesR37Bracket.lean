import GreavesDyadicSieve

/-! R37 e:bracket: for every accuracy η>0, a fixed finite support
exponent with the exact rough upper/lower divisor tests and reciprocal means. -/
noncomputable section
namespace GreavesBracket
open Finset GreavesFinite Filter Asymptotics
open scoped BigOperators Nat.Prime

theorem dExponent_budget (t : ℝ) (ht : 0 ≤ t) (m n : ℕ) :
    (∑ i : Fin n, ((2*(m+i.val)+2 : ℕ) : ℝ)*dExponent t i.val) ≤ 4*t*((m : ℝ)+2) := by
  let r : ℝ := 1/2
  have hr : ‖r‖ < 1 := by norm_num [r]
  have h0 : (∑ i : Fin n, r^i.val) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => r^i) n]
    have h := Summable.sum_le_tsum (range n) (fun i _ => show 0 ≤ r^i by positivity)
      (summable_geometric_of_norm_lt_one hr)
    have he := tsum_geometric_of_norm_lt_one hr
    norm_num [r] at he ⊢
    exact h.trans he.le
  have h1 : (∑ i : Fin n, (i.val : ℝ)*r^i.val) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)*r^i) n]
    have h := Summable.sum_le_tsum (range n) (fun i _ => show 0 ≤ (i : ℝ)*r^i by positivity)
      (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
    have he := tsum_coe_mul_geometric_of_norm_lt_one hr
    norm_num [r] at he ⊢
    exact h.trans he.le
  have he' (i : Fin n) : dExponent t i.val = t*r^i.val := by
    simp [dExponent,r,inv_pow,div_eq_mul_inv]
  calc
    _ = (2*t)*(((m : ℝ)+1)*(∑ i : Fin n, r^i.val) + ∑ i : Fin n, (i.val : ℝ)*r^i.val) := by
      rw [mul_add,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      rw [he']
      push_cast
      ring
    _ ≤ _ := by
      have h := add_le_add (mul_le_mul_of_nonneg_left h0 (show 0 ≤ (m : ℝ)+1 by positivity)) h1
      have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*t by positivity)
      linarith only [hh]

theorem coeffs_squarefree {J : Type*} [Fintype J] [DecidableEq J] (A : J → Finset ℕ) (k : J → ℕ)
    (hDis : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hP : ∀ i p, p ∈ A i → p.Prime) {d : ℕ}
    (hd : d ∈ (upperCoeffs A k).support ∪ (lowerCoeffs A k).support) : Squarefree d := by
  obtain ⟨S,hS,rfl⟩ := mem_image.mp (bracketCoeffs_support A k hd)
  have hs' i := base_subset A k i (S i) ((Fintype.mem_piFinset.mp hS) i)
  rw [packMod_eq_union A S hs' hDis]
  have hp : ∀ p ∈ packUnion S, p.Prime := by
    intro p hp
    obtain ⟨i,hi⟩ := packUnion_mem.mp hp
    exact hP i p (hs' i hi)
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hm q hn h
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p hm) (hp q hn)).mpr h)
  · exact fun p hm => (hp p hm).squarefree

theorem not_divisible_by_small_primes_iff (X t : ℝ) (v : ℕ) :
    (∀ p ∈ Nat.primesLE ⌊X^t⌋₊, ¬ p ∣ v) ↔ IntervalRoughPrimes ⌊X^t⌋₊ v := by
  unfold IntervalRoughPrimes
  constructor
  · intro h p hp hd
    by_contra! hle
    have hp' := (native_prime_iff p).mpr hp
    exact h p (Nat.mem_primesLE.mpr ⟨hle,hp'⟩) hd
  · intro h p hp hd
    have hh := Nat.mem_primesLE.mp hp
    exact (not_lt_of_ge hh.1) (h p ((native_prime_iff p).mp hh.2) hd)

theorem dNum_add_one_subpolynomial (t : ℝ) (ht : 0 ≤ t) {ν : ℝ} (hν : 0 < ν) :
    ∀ᶠ X : ℝ in atTop, (dNum X t : ℝ)+1 ≤ X^ν := by
  have hlogs := (isLittleO_log_rpow_atTop hν).bound
    (show 0 < Real.log 2 / (2*(t+1)) by positivity)
  have hPow := (tendsto_rpow_atTop hν).eventually (eventually_ge_atTop (6:ℝ))
  filter_upwards [eventually_gt_atTop (1:ℝ), hlogs, hPow] with X hX hlog hpo
  change (6 : ℝ) ≤ X^ν at hpo
  have hXl := Real.log_pos hX
  have hl2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have h := Nat.ceil_lt_add_one (show 0 ≤ t*Real.log X/Real.log 2 by positivity)
  have hcast : (dNum X t : ℝ)+1 ≤ t*Real.log X/Real.log 2+3 := by
    unfold dNum
    push_cast
    linarith
  simp only [Real.norm_eq_abs,abs_of_nonneg hXl.le,abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hX.le) _)] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog (show 0 ≤ t/Real.log 2 by positivity)
  have hex : t/Real.log 2*(Real.log 2/(2*(t+1))*X^ν) ≤ X^ν/2 := by
    have h1 : 0 < 2*(t+1) := by positivity
    have hA : t/Real.log 2*(Real.log 2/(2*(t+1))*X^ν) = (t/(2*(t+1)))*X^ν := by
      field_simp [hl2.ne']
    have hB : t/(2*(t+1)) ≤ 1/2 := (div_le_iff₀ h1).mpr (by linarith)
    rw [hA]
    have hh := mul_le_mul_of_nonneg_right hB (show 0 ≤ X^ν by positivity)
    linarith
  nlinarith only [hcast, hm.trans hex, hpo,
    show t / Real.log 2 * Real.log X = t * Real.log X / Real.log 2 by ring]

/-- All inputs for the genuine class test arrays from R37's small-prime
sieve. Everything depends only on the fixed exponent and accuracy, not
on the class label or the chosen translated interval. -/
theorem R37_explicit_rough_bracket (t η : ℝ) (ht : 0 ≤ t) (hη : 0 < η) :
    ∃ L : ℝ, ∀ X : ℝ, 1 < X → ∃ cm cp : TestCoeffs,
      (∀ v, divisorTest cm v ≤ oneIf (IntervalRoughPrimes ⌊X^t⌋₊ v) ∧
        oneIf (IntervalRoughPrimes ⌊X^t⌋₊ v) ≤ divisorTest cp v) ∧
      |testMean cm - GreavesMertens.smallPrimeProduct (X^t)| ≤ η*GreavesMertens.smallPrimeProduct (X^t) ∧
      |testMean cp - GreavesMertens.smallPrimeProduct (X^t)| ≤ η*GreavesMertens.smallPrimeProduct (X^t) ∧
      (∀ d, |cm d| ≤ (dNum X t : ℝ)+1 ∧ |cp d| ≤ 1) ∧
      (∀ d ∈ cm.support ∪ cp.support, 0 < d ∧ (d : ℝ) ≤ X^L ∧ Squarefree d ∧
        IntervalSmallPrimes ⌊X^t⌋₊ d) := by
  obtain ⟨m,σ,hσ,hσe,hTail⟩ := choose_uniform_floor dyadicC η dyadicC_pos.le hη
  refine ⟨4*t*((m : ℝ)+2),?_⟩
  intro X hX
  let n := dNum X t
  let A := dBands X t n
  let k := fun i : Fin n => m+i.val
  let P := Nat.primesLE ⌊X^t⌋₊
  let V := GreavesMertens.smallPrimeProduct (X^t)
  have hDis := dBands_disjoint hX.le ht n
  have hPrime (i : Fin n) (p : ℕ) (hp : p ∈ A i) := ((dBands_mem (zero_le_one.trans hX.le)).mp hp).2.2
  have hP : packUnion A = P := dBands_union hX.le ht (dNum_covers hX ht)
  have hv : primeProduct P = V := by simp [P,V,primeProduct,GreavesMertens.smallPrimeProduct,GreavesMertens.primeProduct]
  have hV : 0 ≤ V := by
    rw [← hv]
    exact (Real.exp_pos _).le.trans (reciprocal_avoidance_nonzero P (fun p hp => (Nat.mem_primesLE.mp hp).2) _ le_rfl)
  obtain ⟨hp,hm⟩ := bracket_reciprocal_mean P A k hDis hPrime hP dyadicC σ dyadicC_pos.le
    (dBands_reciprocal_bound hX ht n) (hTail n)
  rw [hv] at hp hm
  refine ⟨lowerCoeffs A k,upperCoeffs A k,?_,hm.trans (mul_le_mul_of_nonneg_right hσe hV),
    hp.trans (mul_le_mul_of_nonneg_right hσe hV),?_,?_⟩
  · intro v
    rw [← not_divisible_by_small_primes_iff]
    exact bracket_pointwise P A k hDis hPrime hP v
  · intro d
    obtain ⟨h₁,h₂⟩ := bracketCoeffs_abs_bound A k hDis hPrime d
    exact ⟨by simpa [n] using h₂,h₁⟩
  · intro d hd
    have hband (i : Fin n) (p : ℕ) (hp : p ∈ A i) :
        (p : ℝ) ≤ X^(dExponent t i.val) := ((dBands_mem (zero_le_one.trans hX.le)).mp hp).2.1
    have hu := mem_union.mpr ((mem_union.mp hd).symm)
    have h := bracketCoeffs_location A k X hX.le (fun i => dExponent t i.val)
      (fun i => div_nonneg ht (by positivity)) hPrime hband hu
    refine ⟨h.1,h.2.trans (Real.rpow_le_rpow_of_exponent_le hX.le (dExponent_budget t ht m n)),
      coeffs_squarefree A k hDis hPrime hu,?_⟩
    intro p hp hpd
    have hpm : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨(native_prime_iff p).mpr hp,hpd,h.1.ne'⟩
    have hb := bracketCoeffs_primeFactors A k hDis hPrime hu hpm
    rw [hP] at hb
    exact (Nat.mem_primesLE.mp hb).1

end GreavesBracket
#print axioms GreavesBracket.dExponent_budget
#print axioms GreavesBracket.dNum_add_one_subpolynomial
#print axioms GreavesBracket.R37_explicit_rough_bracket
