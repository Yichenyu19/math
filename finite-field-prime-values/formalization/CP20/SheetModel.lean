import CP20.TubeJetModel

/-!
# Analytic sheet coefficients from bounded Taylor series
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NormedField K]
variable {Y G : PowerSeries K} {q : K}

def sheetPsi (q : K) (Y : PowerSeries K) := rescale q (sheetEven Y)
def sheetBeta (q : K) (Y : PowerSeries K) := rescale q (sheetOdd Y)
def sheetUnit (q : K) (Y : PowerSeries K) := rescale q (sheetOdd Y)⁻¹
def sheetDirection (q : K) (Y : PowerSeries K) := -(sheetPsi q Y*sheetUnit q Y)

theorem sheet_inv_product (hc : ‖coeff 1 Y‖ = 1) (q : K) :
    sheetUnit q Y * sheetBeta q Y = 1 := by
  rw [sheetUnit,sheetBeta,← map_mul,PowerSeries.inv_mul_cancel _ (by
    rw [sheetOdd_zero];exact norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)),map_one]

theorem sheet_sums [CharP K 2] {Z : ι → PowerSeries K} {H : Finset ι}
    (hc : ∀ i ∈ H, ‖coeff 1 (Z i)‖ = 1) (hv : Vseries Z H = 0) (q : K) :
    (∑ i ∈ H, sheetUnit q (Z i)) = 0 ∧
    (∑ i ∈ H, sheetDirection q (Z i)*sheetUnit q (Z i)) = 0 := by
  obtain ⟨hD,hV⟩ := sheet_even_sum
    (fun i hi => norm_ne_zero_iff.mp ((hc i hi).trans_ne one_ne_zero)) hv
  constructor
  · rw [← map_zero (rescale q),← hD,map_sum]
    rfl
  simp only [sheetDirection,neg_mul,mul_assoc,sheetPsi,sheetUnit,
    ← sq,← map_mul,Finset.sum_neg_distrib,← map_sum,hV,map_zero,neg_zero]

variable [IsUltrametricDist K]

theorem Cap.inverse_odd (h : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) :
    Cap (sheetOdd Y)⁻¹ 1 :=
  h.odd_series.inverse_unit (by rw [sheetOdd_zero,hc])

theorem Cap.sheet_model {F T : K[X]} {d : ℕ}
    (h : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) (hq : ‖q‖ < 1)
    (hg : JetBound G (F:PowerSeries K) (T:PowerSeries K) ‖q‖)
    (hf : PeakLevel F d) (ht : T.natDegree ≤ d+1) (he : 2 ∣ d) :
    Nonempty (TubeApprox (G*sheetUnit q Y) (sheetDirection q Y) d ‖q‖) := by
  refine model_of_jets hg ((h.inverse_odd hc).rescale_jet hq)
    (h.even_series.rescale_jet hq) ?_ (h.even_series 0) hf ht he hq
  rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_inv,norm_inv,sheetOdd_zero,hc,inv_one]

end CP20.Tate
