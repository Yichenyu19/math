import CP20.TubeOrientation

/-!
# Sheet labels split uniquely into even and odd series in characteristic two
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild
variable {K ι : Type} [NormedField K] {Y : ι → PowerSeries K} {H : Finset ι}

def sheetEven (Y : PowerSeries K) : PowerSeries K := PowerSeries.mk (fun n => coeff (2*n) Y)
def sheetOdd (Y : PowerSeries K) : PowerSeries K := PowerSeries.mk (fun n => coeff (2*n+1) Y)

theorem twice_inj : Function.Injective (fun Y : PowerSeries K => twice Y) := by
  intro A B h
  ext n
  have he := congrArg (coeff (2*n)) h
  simpa only [twice,coeff_expand_mul] using he

theorem sheet_decomposition (Y : PowerSeries K) :
    Y = twice (sheetEven Y) + X*twice (sheetOdd Y) := by
  ext n
  rw [map_add]
  by_cases hn : 2 ∣ n
  · obtain ⟨k,rfl⟩ := hn
    rw [twice,coeff_expand_mul,sheetEven,coeff_mk]
    cases k with
    | zero => rw [mul_zero,coeff_zero_X_mul,add_zero]
    | succ k =>
      rw [show 2*(k+1) = 2*k+1+1 by omega,coeff_succ_X_mul,twice,
        coeff_expand_of_not_dvd _ _ _ (by omega),add_zero]
  obtain ⟨k,rfl⟩ : ∃ k, n = 2*k+1 := ⟨n/2,by omega⟩
  rw [twice,coeff_expand_of_not_dvd _ _ _ hn,zero_add,coeff_succ_X_mul,
    twice,coeff_expand_mul,sheetOdd,coeff_mk]

theorem sheetOdd_zero (Y : PowerSeries K) : constantCoeff (sheetOdd Y) = coeff 1 Y := by
  rw [← coeff_zero_eq_constantCoeff_apply,sheetOdd,coeff_mk,mul_zero,zero_add]

theorem twice_inv {A : PowerSeries K} (ha : constantCoeff A ≠ 0) :
    twice A⁻¹ = (twice A)⁻¹ := by
  have hb : constantCoeff (twice A) ≠ 0 := by rw [twice,constantCoeff_expand];exact ha
  apply mul_left_cancel₀ (show twice A ≠ 0 from fun h => hb (by rw [h,map_zero]))
  rw [PowerSeries.mul_inv_cancel _ hb,twice,twice,← map_mul,PowerSeries.mul_inv_cancel _ ha,map_one]

variable [CharP K 2]

theorem sheet_derivative (Y : PowerSeries K) : derivative Y = twice (sheetOdd Y) := by
  conv_lhs => rw [sheet_decomposition Y]
  rw [map_add,deriv_twice,zero_add,Derivation.leibniz,deriv_twice,derivative_X,
    smul_zero,zero_add,smul_eq_mul,mul_one]

theorem sheet_inverse {Y : PowerSeries K} (h : coeff 1 Y ≠ 0) :
    twice (sheetOdd Y)⁻¹ = (derivative Y)⁻¹ := by
  rw [twice_inv (by rw [sheetOdd_zero];exact h),sheet_derivative]

theorem sheet_even_sum (hc : ∀ i ∈ H, J Y 1 i ≠ 0) (hv : Vseries Y H = 0) :
    (∑ i ∈ H, (sheetOdd (Y i))⁻¹) = 0 ∧
    (∑ i ∈ H, sheetEven (Y i) * ((sheetOdd (Y i))⁻¹)^2) = 0 := by
  have hd := (sheet_admissible hc hv).2.1
  constructor
  · apply twice_inj
    simp only [twice,map_sum,map_zero]
    rw [← hd,Dseries]
    exact Finset.sum_congr rfl (fun i hi => sheet_inverse (hc i hi))
  apply twice_inj
  simp only [twice,map_sum,map_zero]
  rw [← show Vseries Y H - X*Dseries Y H = 0
    by rw [hv,hd,mul_zero,sub_zero],Vseries,Dseries,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hu := PowerSeries.mul_inv_cancel (derivative (Y i))
    (by rw [c_zero];exact hc i hi)
  rw [map_mul,map_pow]
  change twice (sheetEven (Y i))*(twice (sheetOdd (Y i))⁻¹)^2 = _
  rw [sheet_inverse (hc i hi)]
  have he : Y i = twice (sheetEven (Y i)) + X*derivative (Y i) := by
    rw [sheet_derivative];exact sheet_decomposition _
  conv_rhs => lhs;lhs;rw [he]
  rw [add_mul,mul_assoc X,sq,← mul_assoc (derivative (Y i)),hu,one_mul,
    add_sub_cancel_right]

end CP20.Tate
