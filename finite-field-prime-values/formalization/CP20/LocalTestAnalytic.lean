import CP20.MergePolydisc

/-!
# Every allowed polynomial test line has integral analytic coefficient functions
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable [IsAlgClosed K] [CharP K 2] {A : K → ℕ → PowerSeries K} {m : ℕ} {a : PowerSeries K}

theorem analytic_polynomial_line {p : K[X]} (h : ∀ x : K, ‖x‖ ≤ 1 → ‖p.eval x‖ ≤ 1) :
    IntegralAnalytic (fun x : Unit → integers K => p.eval (x ())) := by
  let R := analyticRing (id : (Unit → integers K) → Unit → integers K)
  have hz : R.Mem (fun x => (x () : K)) := PolyApprox.coordinate id ()
  have hc (i) : R.Mem (fun _ => p.coeff i) :=
    R.constant _ (by rw [← Polynomial.coeff_coe];exact gauss_bound h i)
  apply analytic_iff.mpr
  simp only [Polynomial.eval_eq_sum_range]
  exact R.sum (u:=fun i x => p.coeff i*(x ():K)^i) _
    (fun i _ => R.mul (hc i) (UniformRing.pow_mem hz i))

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharP K 2] in
theorem LocalTest.coeff_poly (h : LocalTest A a m) {i : ℕ} (hi : i ≤ m) (n : ℕ) :
    ∃ p : K[X], ∀ x, coeff n (A x i) = p.eval x := by
  rcases hi.eq_or_lt with rfl | hi'
  · exact ⟨Polynomial.C (coeff n a),fun x => by rw [h.leading,Polynomial.eval_C]⟩
  obtain ⟨p,q,hq⟩ := h.polynomial i hi'
  refine ⟨if n = 0 then p else if n = 1 then q else 0,?_⟩
  intro x
  rw [hq,map_add,coeff_C,linear_coeff]
  split
  next hn => rw [ite_eq_right (show n ≠ 1 by omega),add_zero]
  rw [zero_add]
  split
  · rfl
  rw [Polynomial.eval_zero]

theorem LocalTest.analytic (h : LocalTest A a m) (i : ℕ) (hi : i ≤ m) (n : ℕ) :
    IntegralAnalytic (fun x : Unit → integers K => coeff n (A (x ()) i)) := by
  obtain ⟨p,hp⟩ := h.coeff_poly hi n
  simp only [hp]
  apply analytic_polynomial_line
  intro x hx
  rw [← hp];exact h.bounded x hx i hi n

end CP20.Tate
