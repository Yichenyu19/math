import GreavesCanonicalGeometry
import GreavesBandCharge
import GreavesRoughWindows
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! The true rough-window estimate fills the bulk theorem's lcm bound.
The constant is chosen before the discarded top-band width epsilon. -/
noncomputable section
namespace GreavesFinite
open Finset Filter GreavesReserves GreavesBulk
open scoped BigOperators

theorem quotient_band_from_real_window (X : ℕ) (t ε : ℝ) (g : ℕ) (hg : 0 < g)
    (C : ℝ) (h : ∑ P ∈ GreavesMertens.window (actualRoughPrimes X t) (fun p => (p : ℝ))
      (((X : ℝ)^(1-ε))/(g : ℝ)) ((X : ℝ)/(g : ℝ)), ∏ p ∈ P, (1 : ℝ)/(p : ℝ) ≤ C) :
    ∑ v ∈ QuotBand (actualRoughPrimes X t) (actualDst X ε) X g, (1 : ℝ)/(v : ℝ) ≤ C := by
  classical
  let Q := QuotBand (actualRoughPrimes X t) (actualDst X ε) X g
  let P := actualRoughPrimes X t
  let W := GreavesMertens.window P (fun p => (p : ℝ)) (((X : ℝ)^(1-ε))/(g : ℝ)) ((X : ℝ)/(g : ℝ))
  have hg0 : 0 < (g : ℝ) := by exact_mod_cast hg
  have hshape (v : ℕ) (hv : v ∈ Q) := Finset.mem_filter.mp hv
  have hsq (v : ℕ) (hv : v ∈ Q) : Squarefree v := (hshape v hv).2.1.1
  have hI : Set.InjOn Nat.primeFactors ↑Q := by
    intro v hv w hw he
    rw [← Nat.prod_primeFactors_of_squarefree (hsq v hv),he,Nat.prod_primeFactors_of_squarefree (hsq w hw)]
  have he (v : ℕ) (hv : v ∈ Q) : ∏ p ∈ v.primeFactors,(p : ℝ) = (v : ℝ) := by
    rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (hsq v hv)]
  have hmem (v : ℕ) (hv : v ∈ Q) : v.primeFactors ∈ W := by
    obtain ⟨hvBound,_,hgL,hgU⟩ := hshape v hv
    have hP : v.primeFactors ⊆ P := (hshape v hv).2.1.2
    have hv1 : 1 < v := (mem_Icc.mp hvBound).1
    have hN : v.primeFactors.Nonempty := by
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
      exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpd,by omega⟩⟩
    refine mem_filter.mpr ⟨mem_powerset.mpr hP,hN,?_,?_⟩
    · rw [he v hv]
      exact (div_lt_iff₀ hg0).mpr (by have hh := Nat.lt_of_floor_lt hgL; simpa [Nat.cast_mul,mul_comm] using hh)
    · rw [he v hv]
      exact (le_div_iff₀ hg0).mpr (by exact_mod_cast (by simpa [mul_comm] using hgU : v*g ≤ X))
  calc
    _ = ∑ P' ∈ Q.image Nat.primeFactors, ∏ p ∈ P', (1 : ℝ)/(p : ℝ) := by
      rw [sum_image hI]
      apply sum_congr rfl
      intro v hv
      simp [one_div,prod_inv_distrib,he v hv]
    _ ≤ ∑ P' ∈ W, ∏ p ∈ P', (1 : ℝ)/(p : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro P' hp
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
      exact hmem v hv
    _ ≤ _ := h

theorem actual_rough_card_divisors {X d : ℕ} {t : ℝ} (hX : 1 < X) (ht : 0 < t)
    (hd : Rough (actualRoughPrimes X t) d) (hdX : d ≤ X) :
    d.divisors.card ≤ 2^(⌈1/t⌉₊ : ℕ) := by
  have hd0 := Nat.pos_of_ne_zero hd.1.ne_zero
  have hr := (actualRough_packet_iff hd0).mp hd
  have hCard := rough_card_bound (show (1:ℝ) < X by exact_mod_cast hX) ht hd.1
    (show (d:ℝ) ≤ X by exact_mod_cast hdX) (fun p hp hpd => (hr.1 p hp hpd).1)
  have hceil : d.primeFactors.card ≤ ⌈1/t⌉₊ := by
    have h := hCard.trans (Nat.le_ceil (1/t))
    exact_mod_cast h
  rw [Nat.card_divisors hd.1.ne_zero]
  calc
    _ ≤ ∏ p ∈ d.primeFactors,(2:ℕ) := by
      apply Finset.prod_le_prod
      intro p hp
      exact Nat.succ_le_succ (hd.1.natFactorization_le_one p)
    _ ≤ _ := by rw [prod_const]; exact Nat.pow_le_pow_right (by norm_num) hceil

theorem uniform_actual_lcm_charge (t : ℝ) (ht : 0 < t) (ht1 : t < 1) :
    ∃ Ct : ℝ, 0 < Ct ∧ ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, d ≤ actualDst X ε → Rough (actualRoughPrimes X t) d →
        ∑ r ∈ actualRoughTop X t ε, (1 : ℝ)/(Nat.lcm d r : ℝ) ≤ Ct*ε/(d : ℝ) := by
  obtain ⟨C,hC,hRough⟩ := GreavesMertens.rough_packet_estimates_eventually ht ht1
  let J : ℕ := 2^(⌈1/t⌉₊ : ℕ)
  let C' := 2*C/t
  have hC' : 0 < C' := by unfold C'; positivity
  refine ⟨(J:ℝ)*C',by dsimp [J]; positivity,?_⟩
  intro ε hε
  have hLog := Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (2*GreavesMertens.mertensConstant/ε))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hRough,
    tendsto_natCast_atTop_atTop.eventually hLog,eventually_gt_atTop (1:ℕ)]
      with X hR hLog hX
  intro d hdDst hdR
  have hX1 : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans hX1
  have hDstX : actualDst X ε ≤ X := by
    have h0 : ((X:ℝ)^(1-ε)) ≤ X := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1.le (show 1-ε ≤ 1 by linarith)
    exact Nat.floor_le_of_le h0
  have hd := Nat.pos_of_ne_zero hdR.1.ne_zero
  refine reciprocal_lcm_band_charge _ _ _ _ _ J C' ε hd hdDst
    (fun r hr => mem_topRough.mp hr) (actual_rough_card_divisors hX ht hdR (hdDst.trans hDstX)) ?_ (by positivity)
  intro g hg
  have hg0 : 0 < g := Nat.pos_of_ne_zero (by intro he; subst g; have hh := (Nat.mem_divisors.mp hg).1; exact hd.ne' (by simpa using hh))
  have hgrp : 0 < (g : ℝ) := by exact_mod_cast hg0
  apply quotient_band_from_real_window X t ε g hg0 (C'*ε)
  have hL : 0 < ((X : ℝ)^(1-ε))/(g : ℝ) := by positivity
  have hLU : ((X : ℝ)^(1-ε))/(g : ℝ) ≤ (X : ℝ)/(g : ℝ) := by
    apply div_le_div_of_nonneg_right _ hgrp.le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1.le (show 1-ε ≤ 1 by linarith)
  have hwidth : Real.log ((X : ℝ)/(g : ℝ)) - Real.log (((X : ℝ)^(1-ε))/(g : ℝ)) ≤ ε*Real.log (X : ℝ) := by
    rw [Real.log_div hx0.ne' hgrp.ne',Real.log_div (Real.rpow_pos_of_pos hx0 _).ne' hgrp.ne',Real.log_rpow hx0]
    nlinarith
  have h' := hR.2 ε _ _ hε.le hL hLU hwidth
  have hErr : 2*GreavesMertens.mertensConstant/(t*Real.log (X : ℝ)) ≤ ε/t := by
    apply (div_le_div_iff₀ (mul_pos ht (Real.log_pos hX1)) ht).mpr
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hLog) ht.le
    nlinarith only [hh]
  refine h'.trans ?_
  have hh := mul_le_mul_of_nonneg_left (add_le_add_left hErr (ε/t)) hC.le
  dsimp [C']
  convert hh using 1 <;> ring

end GreavesFinite
#print axioms GreavesFinite.quotient_band_from_real_window
#print axioms GreavesFinite.actual_rough_card_divisors
#print axioms GreavesFinite.uniform_actual_lcm_charge
