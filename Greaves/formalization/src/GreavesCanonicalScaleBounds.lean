import GreavesCanonicalGeometry

/-! Finite rough slice sizes and analytic inequalities for the actual
base cutoff, free prime separation and per-row label width. -/
noncomputable section
namespace GreavesFinite
open Finset Filter GreavesReserves
open scoped BigOperators

def ActualFreeBand (X : ℕ) (t : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ (X : ℝ)^(1-t/2) < (p : ℝ) ∧ (p : ℝ) ≤ (X : ℝ)^(1-t/3)

theorem actualRoughPrime_gt_pow {X p : ℕ} {t : ℝ} (hp : p ∈ actualRoughPrimes X t) :
    (X : ℝ)^t < (p : ℝ) := Nat.lt_of_floor_lt (mem_actualRoughPrimes.mp hp).1

theorem eventual_actual_rough_geometry (t ε : ℝ) (_ht : 0 < t) (ht1 : t ≤ 2/3)
    (hε : 0 < ε) (hgap : ε < t/3) :
    ∀ᶠ X : ℕ in atTop,
      1 ≤ actualDst X ε ∧ actualDst X ε ≤ X ∧
      (∀ p ∈ actualRoughPrimes X t, X ≤ actualDst X ε*p) ∧
      (∀ p : ℕ, ActualFreeBand X t p → p ∈ actualRoughPrimes X t ∧
        p ≤ actualDst X ε ∧ ∀ q ∈ actualRoughPrimes X t, p ≠ q → X < p*q) := by
  have h₁ : ∀ᶠ X : ℕ in atTop, (2 : ℝ) ≤ (X : ℝ)^(1-ε) :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop (show 0 < 1-ε by linarith)).eventually
      (eventually_ge_atTop 2))
  have h₂ : ∀ᶠ X : ℕ in atTop, (2 : ℝ) ≤ (X : ℝ)^(t-ε) :=
    tendsto_natCast_atTop_atTop.eventually ((tendsto_rpow_atTop (show 0 < t-ε by linarith)).eventually
      (eventually_ge_atTop 2))
  filter_upwards [eventually_gt_atTop (1 : ℕ),h₁,h₂] with X hX h₁ h₂
  have hx1 : (1 : ℝ) < X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans hx1
  have hDst1 : 1 ≤ actualDst X ε := by
    unfold actualDst
    refine Nat.le_floor ?_
    norm_cast at *
    linarith only [h₁]
  have hDreal : ((actualDst X ε : ℕ) : ℝ) ≤ (X : ℝ)^(1-ε) := Nat.floor_le (by positivity)
  have hDX : actualDst X ε ≤ X := by
    have h' : ((X : ℝ)^(1-ε)) ≤ (X : ℝ) := by
      simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hx1.le
        (show 1-ε ≤ 1 by linarith))
    exact_mod_cast hDreal.trans h'
  have hDlo : ((X : ℝ)^(1-ε))/2 ≤ (actualDst X ε : ℝ) := by
    have h := Nat.lt_floor_add_one ((X : ℝ)^(1-ε))
    exact (show ((X : ℝ)^(1-ε))/2 ≤ ((⌊(X : ℝ)^(1-ε)⌋₊ : ℕ) : ℝ) by linarith only [h,h₁])
  refine ⟨hDst1,hDX,?_,?_⟩
  · intro p hp
    have h := actualRoughPrime_gt_pow hp
    have hmul := mul_le_mul hDlo h.le (by positivity)
      (show 0 ≤ (actualDst X ε : ℝ) by positivity)
    have hXprod : (X : ℝ) ≤ ((X : ℝ)^(1-ε))/2*(X : ℝ)^t := by
      calc
        _ ≤ (X : ℝ)*((X : ℝ)^(t-ε)/2) := by
          simpa using mul_le_mul_of_nonneg_left (show 1 ≤ (X : ℝ)^(t-ε)/2 by linarith only [h₂]) hx0.le
        _ = _ := by
          have he : (X : ℝ)*(X : ℝ)^(t-ε) = (X : ℝ)^(1-ε)*(X : ℝ)^t := by
            rw [← Real.rpow_add hx0,show 1-ε+t=1+(t-ε) by ring,Real.rpow_add hx0,Real.rpow_one]
          nlinarith only [he]
    exact_mod_cast hXprod.trans hmul
  · intro p hp
    have hpd : (p : ℝ) ≤ (X : ℝ)^(1-ε) :=
      hp.2.2.trans (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith))
    have hpDst : p ≤ actualDst X ε := Nat.le_floor hpd
    have hpt : (X : ℝ)^t < p := (Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith : t≤1-t/2)).trans_lt hp.2.1
    refine ⟨mem_actualRoughPrimes.mpr ⟨(Nat.floor_lt (by positivity)).mpr hpt,hpDst.trans hDX,hp.1⟩,
      hpDst,?_⟩
    intro q hq _
    have hq' := actualRoughPrime_gt_pow hq
    have hprod : (X : ℝ)^(1+t/2) < (p : ℝ)*(q : ℝ) := calc
      _ = (X : ℝ)^(1-t/2)*(X : ℝ)^t := by rw [← Real.rpow_add hx0]; congr 1; ring
      _ < _ := mul_lt_mul hp.2.1 hq'.le (Real.rpow_pos_of_pos hx0 _) (by positivity)
    have hlt : (X : ℝ) < (X : ℝ)^(1+t/2) := by
      simpa only [Real.rpow_one] using (Real.rpow_lt_rpow_left_iff hx1).mpr (show 1<1+t/2 by linarith)
    exact_mod_cast hlt.trans hprod

theorem canonical_row_card_bound {X n : ℕ} {t : ℝ} (hX : 1 < X) (ht : 0 < t)
    (h : Rough (actualRoughPrimes X t) n) (hn : n ≤ X) :
    n.primeFactors.card ≤ ⌈1/t⌉₊ := by
  have hn0 := Nat.pos_of_ne_zero h.1.ne_zero
  have hr := (actualRough_packet_iff hn0).mp h
  have he := rough_card_bound (show (1:ℝ) < X by exact_mod_cast hX) ht h.1
    (show (n : ℝ) ≤ X by exact_mod_cast hn) (fun p hp hpd => (hr.1 p hp hpd).1)
  have hh := he.trans (Nat.le_ceil (1/t))
  exact_mod_cast hh

end GreavesFinite
#print axioms GreavesFinite.eventual_actual_rough_geometry
#print axioms GreavesFinite.canonical_row_card_bound
