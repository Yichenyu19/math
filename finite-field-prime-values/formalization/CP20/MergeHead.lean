import CP20.MergeDerivative
import CP20.MergeTrace

/-!
# Leading coefficient polynomials at the centre and their true directional derivatives
-/
noncomputable section
open Polynomial Finset
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] {D : ℕ → PowerSeries K} {m : ℕ}

def headPoly (D : ℕ → PowerSeries K) (j m : ℕ) : K[X] :=
  ∑ k ∈ range (m+1), C (PowerSeries.coeff j (D k))*X^k

theorem head_coeff (D : ℕ → PowerSeries K) (j m i : ℕ) :
    (headPoly D j m).coeff i = if i ≤ m then PowerSeries.coeff j (D i) else 0 := by
  simp only [headPoly,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,mem_range,
    Nat.lt_succ_iff]

theorem head_degree (D : ℕ → PowerSeries K) (j m : ℕ) :
    (headPoly D j m).natDegree ≤ m := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [head_coeff,ite_eq_right (not_le.mpr hi)]

theorem head_integral (hD : ∀ k ≤ m, Cap (D k) 1) (j : ℕ) :
    Cap (headPoly D j m:PowerSeries K) 1 := by
  intro i
  rw [coeff_coe,head_coeff]
  split
  next h => exact hD i h j
  rw [norm_zero];exact zero_le_one

theorem head_peak (hD : ∀ k ≤ m, Cap (D k) 1) (ht : ‖PowerSeries.coeff 0 (D m)‖ = 1)
    (hm : 0 < m) : PeakLevel (headPoly D 0 m) m := by
  have hc : ‖(headPoly D 0 m).coeff m‖ = 1 := by rw [head_coeff,ite_eq_left le_rfl,ht]
  exact ⟨hm,le_antisymm (head_degree _ _ _)
    (le_natDegree_of_ne_zero (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero))),
    head_integral hD 0,hc⟩

theorem head_comp (D : ℕ → PowerSeries K) (B : K[X]) (m : ℕ) :
    commonBase D B m = (headPoly D 0 m).comp B := by
  simp only [commonBase,headPoly,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp]

theorem head_first (q : K) (D : ℕ → PowerSeries K) (B : K[X]) (m : ℕ) :
    commonFirst q D B m = C q*X*(headPoly D 1 m).comp B := by
  simp only [commonFirst,headPoly,Polynomial.sum_comp,mul_comp,C_comp,pow_comp,X_comp,
    Finset.mul_sum,map_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

end CP20.Tate
