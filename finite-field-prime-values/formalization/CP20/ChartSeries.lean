import CP20.PaperSingleton
import CP20.WildInverse

/-!
# The inverse chart as a bounded restricted series
-/
noncomputable section
open PowerSeries Filter Topology
namespace CP20.Tate
open CP20.Wild
variable {K : Type} [NormedField K] {τ x g : K}

def chartE (τ : K) : PowerSeries K := by
  classical
  exact PowerSeries.mk (fun n => if n ∈ Set.range (fun j : ℕ => (2:ℕ)^j) then τ^(2*n-1) else 0)

theorem chartE_coeff (τ : K) (j : ℕ) : coeff (2^j) (chartE τ) = τ^(expQ j) := by
  rw [chartE,coeff_mk,ite_eq_left (show 2^j ∈ Set.range (fun j : ℕ => (2:ℕ)^j) from ⟨j,rfl⟩),expQ,pow_succ' 2 j]

theorem chartE_other (τ : K) {n : ℕ} (hn : n ∉ Set.range (fun j : ℕ => (2:ℕ)^j)) :
    coeff n (chartE τ) = 0 := by
  rw [chartE,coeff_mk,ite_eq_right hn]

theorem chartE_geometric (ht : ‖τ‖ < 1) (i : ℕ) : ‖coeff i (chartE τ)‖ ≤ ‖τ‖^i := by
  by_cases hi : i ∈ Set.range (fun j : ℕ => (2:ℕ)^j)
  · obtain ⟨j,rfl⟩ := hi
    rw [chartE_coeff,norm_pow,expQ,pow_succ']
    exact pow_le_pow_of_le_one (norm_nonneg _) ht.le (by change 2^j ≤ 2*2^j-1;have := Nat.two_pow_pos j;omega)
  rw [chartE_other _ hi,norm_zero];positivity

theorem chartE_cap (ht : ‖τ‖ < 1) : Cap (chartE τ) ‖τ‖ := by
  intro i
  by_cases hi : i = 0
  · rw [hi,chartE_other _ (by rintro ⟨j,hj⟩;exact (Nat.two_pow_pos j).ne' hj),norm_zero]
    exact norm_nonneg _
  exact (chartE_geometric ht i).trans (by
    simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg τ) ht.le (show 1 ≤ i by omega))

theorem chartE_fades (ht : ‖τ‖ < 1) : Fades (chartE τ) :=
  squeeze_zero_norm (chartE_geometric ht)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ht)

def chartV (τ : K) := (X:PowerSeries K) + chartE τ ^ 2

def chartW (g τ : K) := C (g^2) * chartV τ

variable [IsUltrametricDist K]

theorem chartV_cap (ht : ‖τ‖ < 1) : Cap (chartV τ) 1 := by
  have hx := bounded_X (K:=K)
  rw [Polynomial.coe_X] at hx
  exact hx.plus (((chartE_cap ht).pow 2).mono (pow_le_one₀ (norm_nonneg _) ht.le))

theorem chartV_fades (ht : ‖τ‖ < 1) : Fades (chartV τ) := by
  rw [chartV,sq]
  have hx : Fades (X:PowerSeries K) := by rw [← Polynomial.coe_X];exact fades_poly _
  exact hx.add ((chartE_fades ht).mul (chartE_fades ht))

theorem chartW_cap (ht : ‖τ‖ < 1) (g : K) : Cap (chartW g τ) ‖g^2‖ :=
  (Cap.C _).mul_unit (chartV_cap ht)

theorem chartW_fades (ht : ‖τ‖ < 1) (g : K) : Fades (chartW g τ) := by
  have hc : Fades (C (g^2)) := by rw [← Polynomial.coe_C];exact fades_poly _
  exact hc.mul (chartV_fades ht)

variable [CompleteSpace K]

theorem chartE_value (ht : ‖τ‖ < 1) (hx : ‖x‖ ≤ 1) : value (chartE τ) x = E τ x := by
  have h : ‖τ^2*x‖ < 1 := by
    rw [norm_mul];exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt (contraction_square ht)
  apply HasSum.tsum_eq
  apply (Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))).hasSum_iff
    (fun n hn => by rw [chartE_other _ hn,zero_mul]) |>.mp
  apply (E_sum h).congr_fun
  intro j;rw [Function.comp_apply,chartE_coeff,eTerm]

theorem chartV_value (ht : ‖τ‖ < 1) (hx : ‖x‖ ≤ 1) :
    value (chartV τ) x = x + (E τ x)^2 := by
  have hx' : Fades (X:PowerSeries K) := by rw [← Polynomial.coe_X];exact fades_poly _
  have he := chartE_fades ht
  rw [chartV,sq,hx'.add_value (he.mul he) hx,he.mul_value he hx,chartE_value ht hx,
    ← Polynomial.coe_X,value_poly _ hx,Polynomial.eval_X,sq]

end CP20.Tate
