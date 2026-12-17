import GreavesClassScales
import GreavesRoughWindows

/-! R37 e:wall uses exactly the cofactors in the true top band. -/
noncomputable section
namespace GreavesFinite
open Finset Filter
open scoped BigOperators

def GeometricTop (X t ε : ℝ) (r : ℕ) : Prop :=
  Squarefree r ∧ IntervalRoughPrimes ⌊X^t⌋₊ r ∧ X^(1-ε) < (r : ℝ) ∧ (r : ℝ) ≤ X

theorem cofactor_window (top : Finset ℕ) {X t ε : ℝ} (hX : 1 < X) (_hε : 0 ≤ ε)
    (hTop : ∀ r ∈ top, GeometricTop X t ε r) {d : ℕ} (hd : 0 < d) (hdX : (d : ℝ) ≤ X^(1-ε))
    (C : ℝ) (hBound : ∑ P ∈ GreavesMertens.window (GreavesMertens.roughPrimes X t)
        (fun p => (p : ℝ)) (X^(1-ε)/(d : ℝ)) (X/(d : ℝ)), ∏ p ∈ P, (1 : ℝ)/(p : ℝ) ≤ C) :
    ∑ j ∈ topCofactors top d, (1 : ℝ)/(j : ℝ) ≤ C := by
  classical
  have hx0 := zero_lt_one.trans hX
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  let W := GreavesMertens.window (GreavesMertens.roughPrimes X t)
    (fun p => (p : ℝ)) (X^(1-ε)/(d : ℝ)) (X/(d : ℝ))
  have hFacts (j : ℕ) (hj : j ∈ topCofactors top d) :
      Squarefree j ∧ X^(1-ε)/(d : ℝ) < (j : ℝ) ∧ (j : ℝ) ≤ X/(d : ℝ) ∧
        j.primeFactors ∈ W := by
    obtain ⟨hr,hrR,hrLo,hrHi⟩ := hTop (d*j) ((mem_topCofactors hd).mp hj)
    have hSF : Squarefree j := fun p hp => hr p (hp.trans (Nat.dvd_mul_left j d))
    have hjLo : X^(1-ε)/(d : ℝ) < (j : ℝ) := (div_lt_iff₀ hd0).mpr (by
      push_cast at hrLo
      simpa [mul_comm] using hrLo)
    have hjHi : (j : ℝ) ≤ X/(d : ℝ) := (le_div_iff₀ hd0).mpr (by
      push_cast at hrHi
      simpa [mul_comm] using hrHi)
    have hj1 : 1 < j := by
      have h := (le_div_iff₀ hd0).mpr (show 1*(d : ℝ) ≤ X^(1-ε) by simpa using hdX)
      exact_mod_cast h.trans_lt hjLo
    have hN : j.primeFactors.Nonempty := by
      obtain ⟨p,hp,hpd⟩ := interval_has_prime_divisor j hj1
      exact ⟨p,Nat.mem_primeFactors.mpr ⟨(native_prime_iff p).mpr hp,hpd,by omega⟩⟩
    have hprod : ∏ p ∈ j.primeFactors, (p : ℝ) = (j : ℝ) := by
      rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hSF]
    refine ⟨hSF,hjLo,hjHi,mem_filter.mpr ⟨mem_powerset.mpr ?_,hN,by rwa [hprod],by rwa [hprod]⟩⟩
    intro p hp
    obtain ⟨hp',hpd,hj0⟩ := Nat.mem_primeFactors.mp hp
    have hpr := hrR p ((native_prime_iff p).mp hp') (hpd.trans (Nat.dvd_mul_left j d))
    have hpj : (p : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hpd
    have hjX : (j : ℝ) ≤ X := hjHi.trans (div_le_self hx0.le (by exact_mod_cast hd))
    apply (GreavesMertens.mem_primeBand (Real.rpow_nonneg hx0.le _) hx0.le).mpr
    exact ⟨Nat.lt_of_floor_lt hpr,hpj.trans hjX,hp'⟩
  have hInj : Set.InjOn Nat.primeFactors ↑(topCofactors top d) := by
    intro j hj j' hj' he
    rw [← Nat.prod_primeFactors_of_squarefree (hFacts j hj).1,he,
      Nat.prod_primeFactors_of_squarefree (hFacts j' hj').1]
  calc
    _ = ∑ P ∈ (topCofactors top d).image Nat.primeFactors, ∏ p ∈ P, (1 : ℝ)/(p : ℝ) := by
      rw [sum_image hInj]
      apply sum_congr rfl
      intro j hj
      rw [show (j : ℝ) = ∏ p ∈ j.primeFactors, (p : ℝ) by
        rw [← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree (hFacts j hj).1]]
      simp [one_div,prod_inv_distrib]
    _ ≤ ∑ P ∈ W, ∏ p ∈ P, (1 : ℝ)/(p : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro P hP
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hP
      exact (hFacts j hj).2.2.2
    _ ≤ _ := hBound

/-- The literal logarithmic width epsilon produces an O_t(epsilon)
bound uniformly in the short modulus and the top family. -/
theorem eventually_topCofactors_mass (t ε : ℝ) (ht : 0 < t) (ht1 : t < 1) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ (top : Finset ℕ),
      (∀ r ∈ top, GeometricTop X t ε r) → ∀ d : ℕ, 0 < d → (d : ℝ) ≤ X^(1-ε) →
      ∑ j ∈ topCofactors top d, (1 : ℝ)/(j : ℝ) ≤ C*ε := by
  obtain ⟨C,hC,h⟩ := GreavesMertens.rough_packet_estimates_eventually ht ht1
  refine ⟨2*C/t,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop (2*GreavesMertens.mertensConstant/ε))] with X hX₀ hX hLog
  intro top hTop d hd hdX
  have hx0 := zero_lt_one.trans hX
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hL := div_pos (Real.rpow_pos_of_pos hx0 (1-ε)) hd0
  have hU := div_pos hx0 hd0
  have hXe : X^(1-ε) ≤ X := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX.le
      (show 1-ε ≤ 1 by linarith)
  have hLU := div_le_div_of_nonneg_right hXe hd0.le
  have hwidth : Real.log (X/(d : ℝ))-Real.log (X^(1-ε)/(d : ℝ)) ≤ ε*Real.log X := by
    rw [Real.log_div hx0.ne' hd0.ne',Real.log_div (Real.rpow_pos_of_pos hx0 _).ne' hd0.ne',Real.log_rpow hx0]
    nlinarith
  have hErr : 2*GreavesMertens.mertensConstant/(t*Real.log X) ≤ ε/t := by
    apply (div_le_div_iff₀ (mul_pos ht (Real.log_pos hX)) ht).mpr
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hLog) ht.le
    nlinarith only [hh]
  have h' := hX₀.2 ε (X^(1-ε)/(d : ℝ)) (X/(d : ℝ)) hε.le hL hLU hwidth
  apply cofactor_window top hX hε.le hTop hd hdX (2*C/t*ε)
  refine h'.trans ?_
  have hh := mul_le_mul_of_nonneg_left (add_le_add_left hErr (ε/t)) hC.le
  convert hh using 1 <;> ring

end GreavesFinite
#print axioms GreavesFinite.cofactor_window
#print axioms GreavesFinite.eventually_topCofactors_mass
