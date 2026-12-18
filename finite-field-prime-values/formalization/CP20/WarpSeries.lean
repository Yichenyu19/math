import CP20.Warped

/-!
# The even series in the separated chart, before the sign calculation
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {D : ℕ → PowerSeries K} {Y : PowerSeries K} {g τ : K} {m : ℕ}

def warpCommon (g τ : K) (D : ℕ → PowerSeries K) (m : ℕ) :=
  ∑ k ∈ range (m+1), warped g τ (D k)*X^k

def warpBase (g τ : K) (D : ℕ → PowerSeries K) (m : ℕ) (Y : PowerSeries K) :=
  (warpCommon g τ D m - warped g τ (sheetEven Y)) * warped g τ (sheetOdd Y)⁻¹

def separatedSeries (g τ : K) (D : ℕ → PowerSeries K) (m : ℕ) (Y : PowerSeries K) :=
  warpBase g τ D m Y + C g * chartE τ

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem X_fades : Fades (X:PowerSeries K) := by
  rw [← Polynomial.coe_X];exact fades_poly _

theorem warpCommon_fades (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1) (hD : ∀ k ≤ m, Cap (D k) 1) :
    Fades (warpCommon g τ D m) :=
  Fades.finsum (fun k hk => (warped_fades (hD k (Nat.le_of_lt_succ (mem_range.mp hk)))
    hg ht).mul (X_fades.pow k))

theorem warpCommon_cap (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1) (hD : ∀ k ≤ m, Cap (D k) 1) :
    Cap (warpCommon g τ D m) 1 := by
  intro i
  rw [warpCommon,map_sum]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro k hk
  exact ((warped_cap (hD k (Nat.le_of_lt_succ (mem_range.mp hk))) hg ht).mul_unit
    (X_distinguished K k).bounded) i

theorem warpBase_fades (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1) (hD : ∀ k ≤ m, Cap (D k) 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) :
    Fades (warpBase g τ D m Y) :=
  ((warpCommon_fades hg ht hD).sub (warped_fades hy.even_series hg ht)).mul
    (warped_fades (hy.inverse_odd hc) hg ht)

omit [CompleteSpace K] in
theorem chartCorrection_fades (g : K) (ht : ‖τ‖ < 1) : Fades (C g*chartE τ) := by
  rw [← Polynomial.coe_C];exact (fades_poly _).mul (chartE_fades ht)

theorem separated_fades (hg : ‖g‖ < 1) (ht : ‖τ‖ < 1) (hD : ∀ k ≤ m, Cap (D k) 1)
    (hy : Cap Y 1) (hc : ‖coeff 1 Y‖ = 1) :
    Fades (separatedSeries g τ D m Y) :=
  (warpBase_fades hg ht hD hy hc).add (chartCorrection_fades g ht)

end CP20.Tate
