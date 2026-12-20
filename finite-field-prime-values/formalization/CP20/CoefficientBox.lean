import CP20.DiscPullback

/-!
# The coefficient polydisc of local-pair, in the original T coordinate
-/
noncomputable section
open PowerSeries Finset IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {m n : ℕ}
variable {r : K} {a : PowerSeries K}

abbrev BoxIndex (m n : ℕ) := Fin (m-8+1) × Fin n

def atPosition (r : K) (v : Fin n → integers K) : PowerSeries K :=
  ∑ j : Fin n, C (v j : K)*(X+C r)^j.val

def coefficientBox (a : PowerSeries K) (r : K) (x : BoxIndex m n → integers K) (k : ℕ) :=
  if k = m then a else if hk : k < m-8+1 then atPosition r (fun j => x (⟨k,hk⟩,j)) else 0

theorem position_cap (hr : ‖r‖ ≤ 1) : Cap (X+C r) 1 := by
  have hx : Cap (X:PowerSeries K) 1 := by
    simpa only [pow_one] using (X_distinguished K 1).bounded
  exact hx.plus ((Cap.C _).mono hr)

theorem atPosition_cap (hr : ‖r‖ ≤ 1) (v : Fin n → integers K) : Cap (atPosition r v) 1 := by
  intro i
  rw [atPosition,map_sum]
  apply norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro j _
  have h : Cap ((X+C r)^j.val) 1 := by simpa only [one_pow] using (position_cap hr).pow j.val
  exact (((Cap.C _).mono (v j).property).unit_mul h) i

theorem box_leading (a : PowerSeries K) (r : K) (x : BoxIndex m n → integers K) :
    coefficientBox a r x m = a := by rw [coefficientBox,ite_eq_left rfl]

theorem box_bounded (ha : Cap a 1) (hr : ‖r‖ ≤ 1) (x : BoxIndex m n → integers K)
    (k : ℕ) : Cap (coefficientBox a r x k) 1 := by
  rw [coefficientBox]
  split
  · exact ha
  split
  · exact atPosition_cap hr _
  exact Cap.zero zero_le_one

theorem atPosition_eval [CompleteSpace K] {t : K} (ht : ‖t‖ ≤ 1)
    (r : K) (v : Fin n → integers K) :
    value (atPosition r v) t = ∑ j : Fin n, (v j:K)*(t+r)^j.val := by
  let P := fun j : Fin n => Polynomial.C (v j : K)*(Polynomial.X+Polynomial.C r)^j.val
  have h (j) : C (v j:K)*(X+C r)^j.val = (P j:PowerSeries K) := by
    simp only [P,Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_C,Polynomial.coe_X,
      Polynomial.coe_pow]
  simp only [atPosition,h]
  rw [Fades.sum_value (fun j _ => fades_poly (P j)) ht]
  exact Finset.sum_congr rfl (fun j _ => by
    rw [value_poly _ ht]
    simp only [P,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,
      Polynomial.eval_C,Polynomial.eval_X])

variable [CompleteSpace K] [IsAlgClosed K] [CharP K 2]

theorem box_coeff_analytic (ha : Cap a 1) (hr : ‖r‖ ≤ 1) (k i : ℕ) :
    IntegralAnalytic (fun x : BoxIndex m n → integers K => coeff i (coefficientBox a r x k)) := by
  let R := analyticRing (id : (BoxIndex m n → integers K) → BoxIndex m n → integers K)
  apply analytic_iff.mpr
  by_cases hk : k = m
  · simp only [hk,box_leading];exact R.constant _ (ha _)
  simp only [coefficientBox,ite_eq_right hk]
  by_cases hk' : k < m-8+1
  · simp only [dite_eq_left hk']
    have hcoord (j : Fin n) : R.Mem (fun x => (x (⟨k,hk'⟩,j) : K)) :=
      PolyApprox.coordinate id _
    have hp := R.fixed (position_cap hr)
    exact UniformRing.Series.finsum (R:=R) (s:=univ)
      (a:=fun j : Fin n => fun x => C (x (⟨k,hk'⟩,j):K)*(X+C r)^j.val)
      (fun j _ => (UniformRing.C_series (hcoord j)).mul (hp.pow j.val)) i
  simp only [dite_eq_right hk',map_zero];exact R.zero

end CP20.Tate
