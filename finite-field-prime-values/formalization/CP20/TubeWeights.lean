import CP20.PaperTube

/-!
# Scaling the two-centre equation by (w²/g⁴)^m
-/
noncomputable section
open PowerSeries Finset
namespace CP20.Tate
variable {K : Type} [NormedField K] {g w Δ ε : K} {D : ℕ → PowerSeries K} {m : ℕ}

def tubeWeights (ε : K) (D : ℕ → PowerSeries K) (m k : ℕ) :=
  C (ε^(m-k))*D k

theorem value_C_mul (c x : K) (A : PowerSeries K) : value (C c*A) x = c*value A x := by
  simp only [value,coeff_C_mul,mul_assoc,tsum_mul_left]

theorem weights_data [IsUltrametricDist K] (hε : ‖ε‖ ≤ 1)
    (hD : ∀ k ≤ m, Cap (D k) 1) (ht : ‖coeff 0 (D m)‖ = 1) :
    (∀ k ≤ m, Cap (tubeWeights ε D m k) 1) ∧ ‖coeff 0 (tubeWeights ε D m m)‖ = 1 := by
  constructor
  · intro k hk
    refine ((Cap.C _).mono ?_).unit_mul (hD k hk)
    rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hε
  rw [tubeWeights,Nat.sub_self,pow_zero,map_one,one_mul,ht]

theorem weights_bound (hg : 0 < ‖g‖) (hw : ‖w‖ ≤ ‖g‖^2) : ‖w^2/g^4‖ ≤ 1 := by
  rw [norm_div,norm_pow,norm_pow,div_le_one₀ (pow_pos hg _),show 4 = 2*2 by rfl,pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hw _

variable [CharP K 2]

theorem pair_coordinate (hg : g ≠ 0) (hw : w ≠ 0) (Δ x : K) :
    (x^2)^2+(Δ/g)^2*x^2 = (w^2/g^4)*((g*x)*(g*x+Δ)/w)^2 := by
  rw [div_pow _ w,mul_pow,CharTwo.add_sq]
  field_simp

theorem pair_equation (hg : g ≠ 0) (hw : w ≠ 0) (D : ℕ → PowerSeries K) (m : ℕ)
    (Δ x : K) :
    (∑ k ∈ range (m+1), value (tubeWeights (w^2/g^4) D m k) ((g*x)^2)*
        ((x^2)^2+(Δ/g)^2*x^2)^k) =
      (w^2/g^4)^m * ∑ k ∈ range (m+1),
        value (D k) ((g*x)^2)*((g*x)*(g*x+Δ)/w)^(2*k) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [tubeWeights,value_C_mul,pair_coordinate hg hw,mul_pow (w^2/g^4) _ k,pow_mul,
    mul_mul_mul_comm,pow_sub_mul_pow _ (Nat.le_of_lt_succ (mem_range.mp hk)),mul_assoc]

end CP20.Tate
