import GreavesCutoffIgnore
import GreavesOddSpectrum

open Filter MeasureTheory Set GreavesSecondOrder GreavesMarkedBudget Finset
open scoped ENNReal BigOperators
noncomputable section
namespace GreavesQuadratic

def thinBand (h : ℝ) := Ioo (1:ℝ) (1+h)

def nonpos_at_many_small (D : Kernel) : Prop :=
  ∀ n, ∀ᵐ z ∂positiveBox n, 2 ≤ (smallLabels (1/2) z).card → D n z ≤ 0

lemma two_small_of_thinBand_large_order
    {n : ℕ} (hn : 4 ≤ n) {h : ℝ} (hh : h < 1/2)
    (z : Fin n → ℝ) (hz : ∀ i, 0 ≤ z i) (ht : total z ∈ thinBand h) :
    2 ≤ (smallLabels (1/2) z).card := by
  let S := smallLabels (1/2) z
  by_contra! hS
  change S.card < 2 at hS
  have hlarge : 3 ≤ Sᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  have hpos i (hi : i ∈ Sᶜ) : (1/2 : ℝ) ≤ z i := by
    have hin : i ∉ S := mem_compl.mp hi
    exact (lt_of_not_ge (fun hz => hin (by simpa [S,smallLabels] using hz))).le
  have hsum : (∑ i ∈ Sᶜ, (1/2 : ℝ)) ≤ total z :=
    (sum_le_sum hpos).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hz i))
  rw [sum_const, nsmul_eq_mul] at hsum
  have hn3 : (3 : ℝ) ≤ Sᶜ.card := by exact_mod_cast hlarge
  linarith [ht.2]

lemma thinBand_order_eq_zero_of_ge_four {D : Kernel} (hD : nonpos_at_many_small D)
    {n : ℕ} (hn : 4 ≤ n) {h : ℝ} (hh : h < 1/2) :
    bandOrder (thinBand h) n (ennKernel D n) (undampedWeight n) = 0 := by
  unfold bandOrder
  have hzI : ∀ᵐ z ∂positiveBox n,
      (thinBand h).indicator (fun _ => (1 : ℝ≥0∞)) (total z) *
        (ennKernel D n z * ∏ i, ENNReal.ofReal (z i)⁻¹) * undampedWeight n z = 0 := by
    filter_upwards [positiveBox_ae n,hD n] with z hz hd
    by_cases ht : total z ∈ thinBand h
    · have hd' := hd (two_small_of_thinBand_large_order hn hh z (fun i => (hz i).le) ht)
      rw [ennKernel, ENNReal.ofReal_eq_zero.mpr hd', zero_mul, mul_zero, zero_mul]
    · rw [Set.indicator_of_notMem ht, zero_mul, zero_mul]
  rw [lintegral_congr_ae hzI, lintegral_zero, mul_zero]

lemma thinBand_order_zero (D : Kernel) (h : ℝ) :
    bandOrder (thinBand h) 0 (ennKernel D 0) (undampedWeight 0) = 0 := by
  unfold bandOrder
  have hz (z : Fin 0 → ℝ) : total z ∉ thinBand h := by simp [total,thinBand]
  simp_rw [Set.indicator_of_notMem (hz _), zero_mul, lintegral_zero, mul_zero]

/-- The thin even band has exactly its two-coordinate contribution: zero
is outside the band, and every even order at least four has two small
coordinates and hence zero positive part. -/
theorem thinBand_even_only_order_two {D : Kernel} (hD : nonpos_at_many_small D)
    {h : ℝ} (hh : h < 1/2) :
    evenBandMass (thinBand h) (ennKernel D) undampedWeight =
      bandOrder (thinBand h) 2 (ennKernel D 2) (undampedWeight 2) := by
  unfold evenBandMass
  rw [tsum_eq_single 2]
  · simp
  · intro n hn
    split_ifs with hp
    · by_cases hz : n = 0
      · subst n
        exact thinBand_order_zero D h
      · exact thinBand_order_eq_zero_of_ge_four hD (by omega) hh
    · rfl

#print axioms two_small_of_thinBand_large_order
#print axioms thinBand_even_only_order_two

end GreavesQuadratic
