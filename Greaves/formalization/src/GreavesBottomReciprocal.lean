import GreavesActualBandCharge

/-! The divisor sums that control signed Möbius-inversion errors are
bounded by the genuine rough-packet total, not extra scale assumptions. -/
noncomputable section
namespace GreavesFinite
open Finset Filter GreavesReserves
open scoped BigOperators

theorem reciprocal_rough_subset_le (P A : Finset ℕ)
    (h : ∀ d ∈ A, Rough P d) :
    (∑ d ∈ A,(1 : ℝ)/(d : ℝ)) ≤ ∑ S ∈ P.powerset, ∏ p ∈ S,(1 : ℝ)/(p : ℝ) := by
  classical
  have hInj : Set.InjOn Nat.primeFactors ↑A := by
    intro a ha b hb he
    rw [← Nat.prod_primeFactors_of_squarefree (h a ha).1,he,Nat.prod_primeFactors_of_squarefree (h b hb).1]
  calc
    _ = ∑ S ∈ A.image Nat.primeFactors, ∏ p ∈ S, (1 : ℝ)/(p : ℝ) := by
      rw [sum_image hInj]
      apply sum_congr rfl
      intro d hd
      rw [show (d : ℝ) = ∏ p ∈ d.primeFactors,(p : ℝ) by
        rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (h d hd).1]]
      simp [one_div,prod_inv_distrib]
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro S hS
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hS
      exact mem_powerset.mpr (h d hd).2

theorem reciprocal_rough_multiples (P S : Finset ℕ) {l : ℕ}
    (h : ∀ d ∈ S, Rough P d) (hl : 0 < l) :
    (∑ d ∈ S.filter (fun d => l ∣ d), (1 : ℝ)/(d : ℝ)) ≤
      (∑ F ∈ P.powerset, ∏ p ∈ F,(1 : ℝ)/(p : ℝ))/(l : ℝ) := by
  classical
  let D := S.filter (fun d => l ∣ d)
  let f := fun d : ℕ => d/l
  have hI : Set.InjOn f ↑D := by
    intro d hd d' hd' he
    exact (Nat.mul_div_cancel' (mem_filter.mp hd).2).symm.trans
      ((congrArg (fun n => l*n) he).trans (Nat.mul_div_cancel' (mem_filter.mp hd').2))
  have hF (v : ℕ) (hv : v ∈ D.image f) : Rough P v := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
    have hh := h d (mem_filter.mp hd).1
    have hdvd : f d ∣ d := ⟨l,by simpa [f,mul_comm] using (Nat.mul_div_cancel' (mem_filter.mp hd).2).symm⟩
    exact ⟨hh.1.squarefree_of_dvd hdvd,(Nat.primeFactors_mono hdvd hh.1.ne_zero).trans hh.2⟩
  calc
    _ = (1/(l : ℝ))*(∑ v ∈ D.image f,(1 : ℝ)/(v : ℝ)) := by
      rw [sum_image hI,mul_sum]
      apply sum_congr rfl
      intro d hd
      have he : l*f d = d := Nat.mul_div_cancel' (mem_filter.mp hd).2
      have hc : (d : ℝ) = (l : ℝ)*(f d : ℝ) := by exact_mod_cast he.symm
      rw [hc]
      simp [one_div,mul_comm]
    _ ≤ _ := by
      simpa [div_eq_mul_inv,mul_comm] using
        mul_le_mul_of_nonneg_left (reciprocal_rough_subset_le P (D.image f) hF)
          (show 0 ≤ (1 : ℝ)/(l : ℝ) by positivity)

theorem eventually_bottom_reciprocal (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ∃ Cr : ℝ, 0 < Cr ∧ ∀ᶠ X : ℕ in atTop, ∀ (F : Finset ℕ) (Dst : ℕ) (l : ℕ), 0 < l →
      (∑ d ∈ (lowerRough (actualRoughPrimes X t) F Dst).filter (fun d => l ∣ d), (1 : ℝ)/(d : ℝ))
        ≤ Cr/(l : ℝ) := by
  obtain ⟨Cr,hCr,h⟩ := GreavesMertens.rough_packet_estimates_eventually ht ht1
  refine ⟨Cr,hCr,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with X hX
  intro F Dst l hl
  let P := actualRoughPrimes X t
  let S := lowerRough P F Dst
  have hS (d : ℕ) (hd : d ∈ S) : Rough P d :=
    let h := (mem_lowerRough.mp hd).2.2
    ⟨h.1,h.2.trans Finset.sdiff_subset⟩
  exact (reciprocal_rough_multiples P S hS hl).trans
    (div_le_div_of_nonneg_right hX.1 (by positivity))

end GreavesFinite
#print axioms GreavesFinite.reciprocal_rough_multiples
#print axioms GreavesFinite.eventually_bottom_reciprocal
