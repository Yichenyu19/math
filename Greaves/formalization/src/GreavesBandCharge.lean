import GreavesBulkCore

/-! The finite gcd/quotient decomposition converting the band estimate of
R37 law.tex into the lcm reciprocal sum of rounding.tex. -/

noncomputable section
namespace GreavesBulk

open Finset
open scoped BigOperators
open GreavesReserves

def QuotBand (P : Finset ℕ) (Dst X g : ℕ) : Finset ℕ := by
  classical
  exact (Icc 2 X).filter (fun v => Rough P v ∧ Dst < g*v ∧ g*v ≤ X)

/-- Rigorous finite charging of each lcm to a divisor g of d and a rough
cofactor in the corresponding thin band. No distinctness of gcd classes
or squarefree assumptions on the lcm itself are needed. -/
theorem reciprocal_lcm_band_charge (P H : Finset ℕ) (Dst X d J : ℕ) (C ε : ℝ)
    (hd : 0 < d) (hdDst : d ≤ Dst)
    (hH : ∀ r ∈ H, Dst < r ∧ r ≤ X ∧ Rough P r)
    (hD : d.divisors.card ≤ J)
    (hband : ∀ g ∈ d.divisors,
      (∑ v ∈ QuotBand P Dst X g, (1 : ℝ)/(v : ℝ)) ≤ C*ε)
    (hCε : 0 ≤ C*ε) :
    (∑ r ∈ H, (1 : ℝ)/(Nat.lcm d r : ℝ)) ≤ ((J : ℝ)*C)*ε/(d : ℝ) := by
  classical
  let f : ℕ → ℕ × ℕ := fun r => (d.gcd r,r/(d.gcd r))
  let A := d.divisors.biUnion (fun g => ({g} : Finset ℕ) ×ˢ QuotBand P Dst X g)
  have hprod (r : ℕ) : (f r).1*(f r).2 = r :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right d r)
  have hI : (H : Set ℕ).InjOn f := by
    intro r _ s _ h
    have hh : (f r).1*(f r).2 = (f s).1*(f s).2 := congrArg (fun p : ℕ × ℕ => p.1*p.2) h
    simpa [hprod] using hh
  have hsub : H.image f ⊆ A := by
    intro e he
    obtain ⟨r,hr,rfl⟩ := mem_image.mp he
    obtain ⟨hrL,hrX,hrQ⟩ := hH r hr
    have hgd : (f r).1 ∣ d := Nat.gcd_dvd_left d r
    have hrd : (f r).2 ∣ r := ⟨(f r).1, by simpa [Nat.mul_comm] using (hprod r).symm⟩
    have hr0 := Nat.pos_of_ne_zero hrQ.1.ne_zero
    have hvQ : Rough P (f r).2 := ⟨hrQ.1.squarefree_of_dvd hrd,
      (Nat.primeFactors_mono hrd hrQ.1.ne_zero).trans hrQ.2⟩
    have hv₂ : 2 ≤ (f r).2 := by
      have hz : 0 < (f r).2 := Nat.pos_of_ne_zero hvQ.1.ne_zero
      by_contra! hh
      have ho : (f r).2 = 1 := by omega
      have he : (f r).1 = r := by simpa [ho] using hprod r
      rw [he] at hgd
      exact (not_le_of_gt hrL) ((Nat.le_of_dvd hd hgd).trans hdDst)
    have hvX : (f r).2 ≤ X := (Nat.le_of_dvd hr0 hrd).trans hrX
    apply mem_biUnion.mpr
    refine ⟨(f r).1, Nat.mem_divisors.mpr ⟨hgd,hd.ne'⟩, mem_product.mpr ⟨by simp, ?_⟩⟩
    unfold QuotBand
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hv₂,hvX⟩,hvQ,by simpa [hprod] using hrL,by simpa [hprod] using hrX⟩
  have hlcm (r : ℕ) : Nat.lcm d r = d*(f r).2 := by
    have hg : 0 < (f r).1 := Nat.gcd_pos_of_pos_left _ hd
    apply Nat.eq_of_mul_eq_mul_left hg
    calc
      _ = d*r := Nat.gcd_mul_lcm d r
      _ = d*((f r).1*(f r).2) := by rw [hprod]
      _ = _ := by ring
  have hA :
      (∑ e ∈ A, (1 : ℝ)/(e.2 : ℝ)) =
        ∑ g ∈ d.divisors, ∑ v ∈ QuotBand P Dst X g, (1 : ℝ)/(v : ℝ) := by
    unfold A
    rw [sum_biUnion]
    · apply sum_congr rfl
      intro g _
      rw [sum_product]
      simp
    · intro g _ h _ hgh
      refine disjoint_left.mpr ?_
      intro e heg heh
      exact hgh ((mem_singleton.mp (mem_product.mp heg).1).symm.trans (mem_singleton.mp (mem_product.mp heh).1))
  calc
    _ = (1/(d : ℝ)) * (∑ r ∈ H, (1 : ℝ)/((f r).2 : ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      rw [hlcm r, Nat.cast_mul]
      simp [div_eq_mul_inv, mul_comm]
    _ = (1/(d : ℝ)) * (∑ e ∈ H.image f, (1 : ℝ)/(e.2 : ℝ)) := by
      rw [sum_image hI]
    _ ≤ (1/(d : ℝ)) * (∑ e ∈ A, (1 : ℝ)/(e.2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity))
        (by positivity)
    _ = (1/(d : ℝ)) * (∑ g ∈ d.divisors, ∑ v ∈ QuotBand P Dst X g, (1 : ℝ)/(v : ℝ)) := by rw [hA]
    _ ≤ (1/(d : ℝ)) * (∑ _g ∈ d.divisors, C*ε) :=
      mul_le_mul_of_nonneg_left (sum_le_sum hband) (by positivity)
    _ = (1/(d : ℝ)) * ((d.divisors.card : ℝ)*(C*ε)) := by simp
    _ ≤ (1/(d : ℝ)) * ((J : ℝ)*(C*ε)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast hD) hCε) (by positivity)
    _ = _ := by simp only [div_eq_mul_inv, one_mul]; ring

#print axioms reciprocal_lcm_band_charge
end GreavesBulk
