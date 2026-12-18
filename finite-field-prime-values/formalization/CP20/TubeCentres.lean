import CP20.CommonSeries
import CP20.SheetEquation

/-!
# Evaluating the common-reduction equation on the actual two-centre disc
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NormedField K] {b q x : K} {D : ℕ → PowerSeries K} {m : ℕ}

def twoCentre (b : K) : K[X] :=
  Polynomial.X^2 + Polynomial.C (b^2)*Polynomial.X

theorem centre_low (b : K) : (Polynomial.C (b^2)*Polynomial.X).natDegree < 2 :=
  (Polynomial.natDegree_C_mul_le _ _).trans_lt (by rw [Polynomial.natDegree_X];decide)

theorem centre_degree (b : K) : (twoCentre b).natDegree = 2 := by
  rw [twoCentre,Polynomial.natDegree_add_eq_left_of_natDegree_lt
    (by rw [Polynomial.natDegree_X_pow];exact centre_low _),Polynomial.natDegree_X_pow]

theorem centre_monic (b : K) : (twoCentre b).Monic := by
  rw [Polynomial.Monic,Polynomial.leadingCoeff,centre_degree,twoCentre,Polynomial.coeff_add,
    Polynomial.coeff_eq_zero_of_natDegree_lt (centre_low b),add_zero,Polynomial.coeff_X_pow,
    ite_eq_left rfl]

variable [IsUltrametricDist K]

theorem centre_bounded (hb : ‖b‖ ≤ 1) : Cap (twoCentre b:PowerSeries K) 1 := by
  rw [twoCentre,Polynomial.coe_add,Polynomial.coe_pow,Polynomial.coe_mul,
    Polynomial.coe_C,Polynomial.coe_X]
  refine Cap.plus ?_ ((cap_linear _).mono (disc_square hb))
  have h := (cap_linear (1:K)).pow 2
  rwa [map_one,one_mul,norm_one,one_pow] at h

variable [CompleteSpace K]

theorem common_value (hq : ‖q‖ < 1) (hD : ∀ k ≤ m, Cap (D k) 1) (hx : ‖x‖ ≤ 1) (b : K) :
    value (commonSeries q D (twoCentre b) m) x =
      ∑ k ∈ range (m+1), value (D k) (q*x) * (x^2+b^2*x)^k := by
  have hp (k : ℕ) : Fades ((twoCentre b:PowerSeries K)^k) := by
    rw [← Polynomial.coe_pow];exact fades_poly _
  have hf (k : ℕ) (hk : k ∈ range (m+1)) : Cap (D k) 1 :=
    hD k (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [commonSeries,Fades.sum_value (fun k hk => ((hf k hk).rescale_fades hq).mul (hp k)) hx]
  refine Finset.sum_congr rfl ?_
  intro k hk
  rw [((hf k hk).rescale_fades hq).mul_value (hp k) hx,← Polynomial.coe_pow,
    value_poly _ hx,Polynomial.eval_pow,← show value (D k) (q*x) = value (rescale q (D k)) x
    from ((hf k hk).rescale_sum hq hx).tsum_eq,twoCentre,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow,Polynomial.eval_C,Polynomial.eval_X]

end CP20.Tate
