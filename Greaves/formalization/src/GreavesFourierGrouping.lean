import GreavesFourierShortProgression
import GreavesDyadicWeighted

namespace GreavesFinite

open Finset
open scoped BigOperators

/-- Representative of a nonzero additive frequency in (-1/2,1/2]. -/
def centeredRawFrequency (r a : ℕ) : ℚ :=
  if 2*a ≤ r then (a : ℚ)/r else (a : ℚ)/r - 1

theorem centeredRawFrequency_range {r a : ℕ} (ha : 0 < a) (har : a < r) :
    |centeredRawFrequency r a| ≤ 1/2 ∧ centeredRawFrequency r a ≠ 0 := by
  have hr : (0 : ℚ) < r := by exact_mod_cast ha.trans har
  have h0 : (0 : ℚ) < a := by exact_mod_cast ha
  have hA : (a : ℚ) < r := by exact_mod_cast har
  have hpos : 0 < (a : ℚ)/r := div_pos h0 hr
  have hlt : (a : ℚ)/r < 1 := (div_lt_iff₀ hr).2 (by simpa using hA)
  by_cases h : 2*a ≤ r
  · have hR : 2 * (a : ℚ) ≤ r := by exact_mod_cast h
    have hhalf : (a : ℚ)/r ≤ 1/2 := (div_le_iff₀ hr).2 (by linarith)
    rw [centeredRawFrequency, ite_eq_left h, abs_of_pos hpos]
    exact ⟨hhalf, hpos.ne'⟩
  · have hR : (r : ℚ) < 2 * a := by exact_mod_cast Nat.lt_of_not_ge h
    have hhalf : (1 : ℚ)/2 < (a : ℚ)/r := (lt_div_iff₀ hr).2 (by linarith)
    rw [centeredRawFrequency, ite_eq_right h]
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

theorem centeredRawFrequency_phase (r a : ℕ) :
    rationalFourierPhase (centeredRawFrequency r a) = rationalFourierPhase ((a : ℚ)/r) := by
  unfold centeredRawFrequency
  split
  · rfl
  · rw [sub_eq_add_neg, rationalFourierPhase_add]
    have h : rationalFourierPhase (-1) = 1 :=
      (rationalFourierPhase_eq_one_iff _).2 ⟨-1, by norm_num⟩
    rw [h, mul_one]

theorem centeredRawFrequency_den_dvd {r a : ℕ} (hr : 0 < r) :
    (centeredRawFrequency r a).den ∣ r := by
  unfold centeredRawFrequency
  have hrQ : (r : ℚ) ≠ 0 := by exact_mod_cast hr.ne'
  split
  · have h := Rat.den_dvd (a : ℤ) (r : ℤ)
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at h
    exact Int.natCast_dvd_natCast.mp h
  · have h := Rat.den_dvd ((a : ℤ) - r) (r : ℤ)
    rw [Rat.divInt_eq_div, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
    have he : ((a : ℚ) - r)/r = (a : ℚ)/r - 1 := by field_simp
    rw [he] at h
    exact Int.natCast_dvd_natCast.mp h

theorem centeredRawFrequency_inj_at_denominator {r a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (har : a < r) (hbr : b < r) (he : centeredRawFrequency r a = centeredRawFrequency r b) :
    a = b := by
  have hr : (0 : ℚ) < r := by exact_mod_cast ha.trans har
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  have haR : (a : ℚ) < r := by exact_mod_cast har
  have hbR : (b : ℚ) < r := by exact_mod_cast hbr
  have hPa : 0 < (a : ℚ)/r := div_pos haQ hr
  have hPb : 0 < (b : ℚ)/r := div_pos hbQ hr
  have hLa : (a : ℚ)/r < 1 := (div_lt_iff₀ hr).2 (by simpa using haR)
  have hLb : (b : ℚ)/r < 1 := (div_lt_iff₀ hr).2 (by simpa using hbR)
  by_cases ha' : 2*a ≤ r <;> by_cases hb' : 2*b ≤ r
  · rw [centeredRawFrequency, ite_eq_left ha', centeredRawFrequency, ite_eq_left hb'] at he
    exact_mod_cast (div_left_inj' hr.ne').mp he
  · rw [centeredRawFrequency, ite_eq_left ha', centeredRawFrequency, ite_eq_right hb'] at he
    linarith
  · rw [centeredRawFrequency, ite_eq_right ha', centeredRawFrequency, ite_eq_left hb'] at he
    linarith
  · rw [centeredRawFrequency, ite_eq_right ha', centeredRawFrequency, ite_eq_right hb'] at he
    have hh : (a : ℚ)/r = (b : ℚ)/r := by linarith
    exact_mod_cast (div_left_inj' hr.ne').mp hh

abbrev RawFourierIndex := Sigma (fun _ : ℕ => ℕ)

def rawFourierIndices (M : ℕ) : Finset RawFourierIndex :=
  (Finset.Icc 1 M).sigma (fun r => Finset.Ico 1 r)

def activeFourierFrequencies (M : ℕ) : Finset ℚ :=
  (rawFourierIndices M).image (fun j => centeredRawFrequency j.1 j.2)

def activeFourierFibre (M : ℕ) (x : ℚ) : Finset RawFourierIndex :=
  (rawFourierIndices M).filter (fun j => centeredRawFrequency j.1 j.2 = x)

noncomputable def groupedFourierCoefficient (weight : ℕ → ℂ) (M h : ℕ) (x : ℚ) : ℂ :=
  (∑ j ∈ activeFourierFibre M x, weight j.1 / (j.1 : ℂ)) *
    ∑ k ∈ Finset.range h, rationalFourierPhase x ^ k

/-- Exact centered frequency regrouping; every raw mode is accounted for
    in its unique reduced rational frequency class. -/
theorem short_fourier_test_grouped_expansion (weight : ℕ → ℂ) (M m h : ℕ) :
    (∑ j ∈ Finset.range h, shortFourierTestValue weight M (m+j)) -
      (h : ℂ) * shortFourierZeroMode weight M =
      ∑ x ∈ activeFourierFrequencies M, groupedFourierCoefficient weight M h x *
        rationalFourierPhase x ^ m := by
  rw [short_fourier_test_actual_expansion, Finset.sum_sigma']
  let freq (j : RawFourierIndex) := centeredRawFrequency j.1 j.2
  let F (j : RawFourierIndex) : ℂ :=
    (weight j.1 / (j.1 : ℂ)) * (∑ k ∈ Finset.range h, rationalFourierPhase (freq j)^k) *
      rationalFourierPhase (freq j)^m
  have hF : (∑ j ∈ rawFourierIndices M, F j) =
      ∑ x ∈ activeFourierFrequencies M, ∑ j ∈ activeFourierFibre M x, F j :=
    (Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem freq hj) F).symm
  have hPh : ∀ j : RawFourierIndex, rationalFourierPhase ((j.2 : ℚ)/(j.1 : ℚ)) =
      rationalFourierPhase (freq j) := fun j => (centeredRawFrequency_phase j.1 j.2).symm
  simp_rw [hPh]
  change (∑ j ∈ rawFourierIndices M, F j) = _
  rw [hF]
  apply Finset.sum_congr rfl
  intro x hx
  rw [groupedFourierCoefficient, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hEq : freq j = x := (Finset.mem_filter.mp hj).2
  simp [F, hEq]

private theorem fibreRawFacts {M : ℕ} {x : ℚ} {j : RawFourierIndex}
    (hj : j ∈ activeFourierFibre M x) :
    0 < j.1 ∧ j.1 ≤ M ∧ 0 < j.2 ∧ j.2 < j.1 ∧
      centeredRawFrequency j.1 j.2 = x ∧ x.den ∣ j.1 := by
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp hj
  obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hm
  obtain ⟨hr, hM⟩ := Finset.mem_Icc.mp h1
  obtain ⟨ha, har⟩ := Finset.mem_Ico.mp h2
  exact ⟨hr, hM, ha, har, he, he ▸ centeredRawFrequency_den_dvd hr⟩

/-- At most one raw numerator in a given modulus contributes to a fixed
    centered frequency, and the modulus is a multiple of its denominator. -/
theorem actualFourierFibre_quot_inj {M : ℕ} {x : ℚ} :
    Set.InjOn (fun j : RawFourierIndex => j.1 / x.den) ↑(activeFourierFibre M x) := by
  intro j hj k hk he
  change j.1 / x.den = k.1 / x.den at he
  obtain ⟨hjr, hjM, hja, hjlt, hje, hjd⟩ := fibreRawFacts hj
  obtain ⟨hkr, hkM, hka, hklt, hke, hkd⟩ := fibreRawFacts hk
  have he' : j.1 = k.1 := by
    calc
      _ = x.den * (j.1/x.den) := (Nat.mul_div_cancel' hjd).symm
      _ = x.den * (k.1/x.den) := by rw [he]
      _ = _ := Nat.mul_div_cancel' hkd
  rcases j with ⟨r,a⟩
  rcases k with ⟨s,b⟩
  simp only at *
  subst s
  have hab := centeredRawFrequency_inj_at_denominator hja hka hjlt hklt (hje.trans hke.symm)
  subst b
  rfl

/-- Grouping the raw modes costs only a harmonic sum over the multiples
    of the reduced denominator. -/
theorem groupedFourierWeight_harmonic_bound (weight : ℕ → ℂ) (M : ℕ) (x : ℚ) (L : ℝ)
    (hL : 0 ≤ L) (hLambda : ∀ r : ℕ, 0 < r → r ≤ M → ‖weight r‖ ≤ L) :
    ‖∑ j ∈ activeFourierFibre M x, weight j.1 / (j.1 : ℂ)‖ ≤
      (L / (x.den : ℝ)) * ∑ j ∈ Finset.Icc 1 (M/x.den), (1 : ℝ) / (j : ℝ) := by
  let S := activeFourierFibre M x
  let g (j : RawFourierIndex) := j.1 / x.den
  have hSub : S.image g ⊆ Finset.Icc 1 (M/x.den) := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hr, hM, _, _, _, hDiv⟩ := fibreRawFacts hj
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr hDiv) x.den_pos,
      Nat.div_le_div_right hM⟩
  have hSum : (∑ j ∈ S, (1 : ℝ) / (g j : ℝ)) ≤
      ∑ m ∈ Finset.Icc 1 (M/x.den), (1 : ℝ) / (m : ℝ) := by
    have hEq := Finset.sum_image (s := S) (g := g) (f := fun m : ℕ => (1 : ℝ) / (m : ℝ))
      (show Set.InjOn g ↑S from actualFourierFibre_quot_inj)
    rw [← hEq]
    exact Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)
  calc
    _ ≤ ∑ j ∈ S, ‖weight j.1 / (j.1 : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ S, (L/(x.den : ℝ)) * ((1 : ℝ) / (g j : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hr, hM, _, _, _, hd⟩ := fibreRawFacts hj
      have hR : (j.1 : ℝ) = (x.den : ℝ) * (g j : ℝ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd).symm
      rw [norm_div, Complex.norm_natCast]
      refine (div_le_div_of_nonneg_right (hLambda j.1 hr hM) (by positivity)).trans_eq ?_
      rw [hR]
      ring
    _ = _ * (∑ j ∈ S, (1 : ℝ) / (g j : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hSum (by positivity)

#print axioms short_fourier_test_grouped_expansion
#print axioms actualFourierFibre_quot_inj
#print axioms groupedFourierWeight_harmonic_bound

/-- The manuscript's geometric coefficient estimate, now for the exact
    regrouped coefficients of an actual short progression. -/
theorem groupedFourierCoefficient_majorant (weight : ℕ → ℂ) (M h U : ℕ)
    (x : ℚ) (L : ℝ) (hL : 0 ≤ L)
    (hLambda : ∀ r : ℕ, 0 < r → r ≤ M → ‖weight r‖ ≤ L)
    (hx : x ∈ activeFourierFrequencies M) (hU : 0 < U) (hBand : U ≤ x.num.natAbs) :
    ‖groupedFourierCoefficient weight M h x‖ ≤
      (L * (1 + Real.log (M : ℝ))) * dyadicFourierMajorant h x.den U := by
  obtain ⟨j, hj, hjx⟩ := Finset.mem_image.mp hx
  have hjFibre : j ∈ activeFourierFibre M x := Finset.mem_filter.mpr ⟨hj, hjx⟩
  obtain ⟨hr, hrM, ha, har, he, hDvd⟩ := fibreRawFacts hjFibre
  have hdM : x.den ≤ M := (Nat.le_of_dvd hr hDvd).trans hrM
  have hQ : 0 < M/x.den := Nat.div_pos hdM x.den_pos
  have hM : (0 : ℝ) < M := by exact_mod_cast hr.trans_le hrM
  have hQr : (0 : ℝ) < (M/x.den : ℕ) := by exact_mod_cast hQ
  have hQle : (↑(M/x.den : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.div_le_self M x.den
  have hBound : (∑ j ∈ Finset.Icc 1 (M/x.den), (1 : ℝ)/(j : ℝ)) ≤ 1 + Real.log (M : ℝ) :=
    (recip_nat_harmonic_le_log _ hQ).trans (by linarith [Real.log_le_log hQr hQle])
  have hWeight : ‖∑ j ∈ activeFourierFibre M x, weight j.1 / (j.1 : ℂ)‖ ≤
      (L/(x.den : ℝ)) * (1 + Real.log (M : ℝ)) :=
    (groupedFourierWeight_harmonic_bound weight M x L hL hLambda).trans
      (mul_le_mul_of_nonneg_left hBound (by positivity))
  have hCenterQ := (centeredRawFrequency_range ha har).1
  rw [he] at hCenterQ
  have hCenter : |(x : ℝ)| ≤ 1/2 := by
    have hh : (↑(|x| : ℚ) : ℝ) ≤ (↑(1/2 : ℚ) : ℝ) := Rat.cast_le.mpr hCenterQ
    simpa using hh
  have hRep : (x : ℝ) = (x.num : ℝ) / (x.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den x).symm
  have hRepQ := Rat.num_div_den x
  have hGeom := dyadic_frequency_geom_bound h x.den U x.num x.den_pos hU hBand
    (by rw [← hRep]; exact hCenter)
  rw [hRepQ] at hGeom
  rw [groupedFourierCoefficient, norm_mul]
  have hMin : (0 : ℝ) ≤ min (h : ℝ) ((x.den : ℝ)/(U : ℝ)) :=
    le_min (by positivity) (by positivity)
  refine (mul_le_mul hWeight hGeom (norm_nonneg _) ?_).trans_eq ?_
  · have hNonneg : (0 : ℝ) ≤ 1 + Real.log (M : ℝ) := by
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (hr.trans_le hrM)
      have hh := Real.log_nonneg hM1
      linarith
    positivity
  · dsimp [dyadicFourierMajorant]
    ring

#print axioms groupedFourierCoefficient_majorant

end GreavesFinite

#print axioms GreavesFinite.fibreRawFacts
