import GreavesSignBudgets
import GreavesRealPrimeTail

/-! Actual retained prime families for the R36 sign argument. -/

open Set Finset Real Filter
open scoped BigOperators Nat.Prime Topology

namespace GreavesMertens

noncomputable abbrev odds := GreavesRealTail.bernoulliOdds

structure PrimeSignData (D h₀ B δ : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ)
    (c : Finset ℕ → ℝ) : Prop where
  initial : S ⊆ Nat.primesLE ⌊D^h₀⌋₊
  exceptions_prime : ∀ p ∈ E, p.Prime
  exceptions_prod : (∏ p ∈ E, (p:ℝ)) ≤ D^(4:ℝ)
  prob : ∀ p ∈ retainedPrimes D S E, 1/((p:ℝ)+1) ≤ θ p ∧ θ p ≤ 1/(p:ℝ)
  level : ∀ A ⊆ retainedPrimes D S E, 1 < packetSize (primePosition D) A → c A = 0
  allowed : ∀ A ⊆ retainedPrimes D S E, packetSize (primePosition D) A < B →
    1+δ < (A.card:ℝ)-packetSize (primePosition D) A → coefficientKernel c A ≤ 0
  norm_U : packetNorm (smallPrimes D S E) (odds θ) (coefficientKernel c) ≤ 1
  norm_C : correctionNorm (smallPrimes D S E) (largePrimes D S E) (odds θ) θ c ≤ 1

theorem split_primes_disjoint (D : ℝ) (S E : Finset ℕ) :
    Disjoint (smallPrimes D S E) (largePrimes D S E) := by
  apply Finset.disjoint_left.mpr
  intro p h₁ h₂
  exact not_lt_of_ge (Finset.mem_filter.mp h₁).2 ((Finset.mem_filter.mp h₂).2)

theorem split_primes_union (D : ℝ) (S E : Finset ℕ) :
    smallPrimes D S E ∪ largePrimes D S E = retainedPrimes D S E := by
  ext p
  simp only [smallPrimes,largePrimes,Finset.mem_union,Finset.mem_filter]
  constructor
  · tauto
  · intro hp
    exact (le_or_gt (primePosition D p) (1/2)).elim (fun h => Or.inl ⟨hp,h⟩) (fun h => Or.inr ⟨hp,h⟩)

theorem position_retained_bounds {D : ℝ} (hD : 1 < D) (S E : Finset ℕ)
    {p : ℕ} (hp : p ∈ retainedPrimes D S E) :
    0 ≤ primePosition D p ∧ primePosition D p ≤ 1 := by
  have hp' := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
  have hD₀ : 0 ≤ D := by linarith
  have hpD : (p:ℝ) ≤ D := (Nat.cast_le.mpr hp'.1).trans (Nat.floor_le hD₀)
  have hl := log_pos hD
  exact ⟨div_nonneg (log_natCast_nonneg _) hl.le,
    (div_le_one hl).mpr (log_le_log (Nat.cast_pos.mpr hp'.2.pos) hpD)⟩

theorem odds_nonneg_retained {D : ℝ} (S E : Finset ℕ) (θ : ℕ → ℝ)
    (hθ : ∀ p ∈ retainedPrimes D S E, 1/((p:ℝ)+1) ≤ θ p ∧ θ p ≤ 1/(p:ℝ)) :
    ∀ p ∈ retainedPrimes D S E, 0 ≤ odds θ p ∧ 0 ≤ θ p := by
  intro p hp
  have hP := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hP.two_le
  have hp₀ : (0:ℝ) < p := by linarith
  have hθ₀ : 0 ≤ θ p := (by positivity : 0 ≤ 1/((p:ℝ)+1)).trans (hθ p hp).1
  have hθ₁ := (hθ p hp).2.trans_lt ((div_lt_iff₀ hp₀).mpr (show 1 < 1*(p:ℝ) by linarith))
  exact ⟨div_nonneg hθ₀ (sub_nonneg.mpr hθ₁.le),hθ₀⟩

theorem retained_large_atom_cap {D : ℝ} (hD : 1 < D) (S E : Finset ℕ) (θ : ℕ → ℝ)
    (hθ : ∀ p ∈ retainedPrimes D S E, θ p ≤ 1/(p:ℝ)) :
    ∀ p ∈ largePrimes D S E, θ p ≤ 1/D^(1/2:ℝ) := by
  intro p hp
  have hD₀ : 0 < D := by linarith
  have hlarge := (Finset.mem_filter.mp hp).2
  have hpl := (lt_div_iff₀ (log_pos hD)).mp hlarge
  rw [← log_rpow hD₀] at hpl
  have hP := Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1
  have hP₀ : (0:ℝ) < p := Nat.cast_pos.mpr hP.pos
  have hpow := (log_lt_log_iff (rpow_pos_of_pos hD₀ _) hP₀).mp hpl
  exact (hθ p (Finset.mem_filter.mp hp).1).trans
    (one_div_le_one_div_of_le (rpow_pos_of_pos hD₀ _) hpow.le)

theorem prime_sign_absolute_tails :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (D h₀ B δ : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ),
      2 ≤ D → PrimeSignData D h₀ B δ S E θ c →
      absolutePacketTail (smallPrimes D S E) (primePosition D) (odds θ) (coefficientKernel c) (B/2)
        ≤ K*exp (-B/2) ∧
      absoluteCorrectionTail (smallPrimes D S E) (largePrimes D S E) (primePosition D) (odds θ) θ c (B/2)
        ≤ K*exp (-B/2) := by
  classical
  obtain ⟨K₀,hK₀⟩ := GreavesRealTail.prime_tail_no_fourier
  let K := max K₀ 0
  refine ⟨K,le_max_right _ _,?_⟩
  intro D h₀ B δ S E θ c hD h
  let X := smallPrimes D S E
  let Y := largePrimes D S E
  let x := primePosition D
  let w := odds θ
  have hD' : 1 < D := by linarith
  have hXr : X ⊆ retainedPrimes D S E := Finset.filter_subset _ _
  have hYr : Y ⊆ retainedPrimes D S E := Finset.filter_subset _ _
  have hX : X ⊆ Nat.primesLE ⌊D⌋₊ := hXr.trans Finset.sdiff_subset
  have hθ p (hp : p ∈ X) : 0 ≤ θ p ∧ θ p ≤ 1/(p:ℝ) :=
    ⟨(odds_nonneg_retained S E θ h.prob p (hXr hp)).2,(h.prob p (hXr hp)).2⟩
  have htail (F : Finset ℕ → ℝ)
      (hF : ∀ A ⊆ X, 1 < packetSize x A → GreavesRealTail.subPacketCoeff F A = 0) :
      absolutePacketTail X x w F (B/2) ≤ (K*exp (-B/2))*packetNorm X w F := by
    have hh := hK₀ D X θ hD hX hθ F (B/2) hF
    let M := ∑ A ∈ X.powerset.filter (fun A => packetSize x A ≤ 2), packetWeight w A*|F A|
    have hn (A : Finset ℕ) (hA : A ∈ X.powerset) : 0 ≤ packetWeight w A*|F A| :=
      mul_nonneg (Finset.prod_nonneg fun p hp => (odds_nonneg_retained S E θ h.prob p
        (hXr (Finset.mem_powerset.mp hA hp))).1) (abs_nonneg _)
    have hM₀ : 0 ≤ M := Finset.sum_nonneg fun A hA => hn A ((Finset.mem_filter.mp hA).1)
    have hM : M ≤ packetNorm X w F :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun A hA _ => hn A hA)
    have hfac : 0 ≤ K*exp (-B/2) := mul_nonneg (le_max_right _ _) (exp_nonneg _)
    have hp : exp (-(B/2))*K₀ ≤ K*exp (-B/2) := by
      have h := mul_le_mul_of_nonneg_left (le_max_left K₀ 0) (exp_nonneg (-(B/2)))
      simpa only [mul_comm,neg_div] using h
    exact (hh.trans (mul_le_mul_of_nonneg_right hp hM₀)).trans (mul_le_mul_of_nonneg_left hM hfac)
  constructor
  · have hF : ∀ A ⊆ X, 1 < packetSize x A →
        GreavesRealTail.subPacketCoeff (coefficientKernel c) A = 0 := by
      intro A hA hsize
      rw [coefficientKernel_mobius]
      exact h.level A (hA.trans hXr) hsize
    exact (htail _ hF).trans
      (by
        have hh := mul_le_mul_of_nonneg_left h.norm_U
          (show 0 ≤ K*exp (-B/2) from mul_nonneg (le_max_right _ _) (exp_nonneg _))
        simpa only [mul_one] using hh)
  · have hF q (hq : q ∈ Y) : ∀ A ⊆ X, 1 < packetSize x A →
        GreavesRealTail.subPacketCoeff (packetCorrection c q) A = 0 := by
      intro A hAX hsize
      have hqA : q ∉ A := fun hp => Finset.disjoint_left.mp (split_primes_disjoint D S E) (hAX hp) hq
      rw [correction_mobius c q A hqA]
      have hsub : insert q A ⊆ retainedPrimes D S E :=
        Finset.insert_subset_iff.mpr ⟨hYr hq,hAX.trans hXr⟩
      have he : packetSize x (insert q A) = x q+packetSize x A := Finset.sum_insert hqA
      rw [h.level _ hsub (by rw [he]; linarith only [hsize,(position_retained_bounds hD' S E (hYr hq)).1]),neg_zero]
    unfold absoluteCorrectionTail
    calc
      _ ≤ ∑ q ∈ Y, θ q*((K*exp (-B/2))*packetNorm X w (packetCorrection c q)) := by
        exact Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (htail _ (hF q hq))
          ((odds_nonneg_retained S E θ h.prob q (hYr hq)).2)
      _ = (K*exp (-B/2))*correctionNorm X Y w θ c := by
        unfold correctionNorm
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        ring
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_left h.norm_C
          (show 0 ≤ K*exp (-B/2) from mul_nonneg (le_max_right _ _) (exp_nonneg _))
        simpa only [mul_one] using hh

#print axioms prime_sign_absolute_tails
end GreavesMertens
