import CP20.ParameterTrace

/-!
# Uniform truncations of all the derivative traces
-/
noncomputable section
open PowerSeries IsUltrametricDist
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild
variable {K T : Type} [NormedField K] {A : PowerSeries K} {x y : K}
variable {b η : ℝ} {n d : ℕ}

def traceTest (A : PowerSeries K) (s n : ℕ) :=
  Polynomial.X^s * (Polynomial.derivative (trunc n A))^(s+1)

theorem degree_trunc (A : PowerSeries K) (n : ℕ) : (trunc n A).natDegree ≤ n := by
  cases n with
  | zero => simp
  | succ n => exact (natDegree_trunc_lt _ _).le

theorem trace_degree (A : PowerSeries K) (s n : ℕ) :
    (traceTest A s n).natDegree ≤ s+(s+1)*n := by
  refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add
    (Polynomial.natDegree_X_pow _).le (Polynomial.natDegree_pow_le.trans ?_))
  exact Nat.mul_le_mul_left _ ((Polynomial.natDegree_derivative_le _).trans
    ((Nat.sub_le _ _).trans (degree_trunc _ _)))

theorem UniformRing.Series.pow {R : UniformRing T K} {P : T → PowerSeries K}
    (ha : R.Series P) (s : ℕ) : R.Series (fun x => P x ^ s) := by
  induction s with
  | zero => simpa only [pow_zero] using R.X_series 0
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul ha

variable [IsUltrametricDist K]

theorem UniformRing.Series.test {R : UniformRing T K} {P : T → PowerSeries K}
    (ha : R.Series P) (s n : ℕ) :
    R.Series (fun x => (traceTest (P x) s n : PowerSeries K)) := by
  simp only [traceTest,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X,← derivative_coe]
  exact (R.X_series _).mul ((ha.trunc n).deriv.pow _)

theorem Near.pow (h : Near b x y) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (m : ℕ) :
    Near b (x^m) (y^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero];exact Near.refl ((norm_nonneg _).trans h) _
  | succ m ih =>
    rw [pow_succ,pow_succ]
    exact ih.prod h (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hy) hx

variable [CompleteSpace K]

theorem Factor.test_near (p : Factor A d η) (s : ℕ) (ha : Cap A 1)
    (h : Cap ((trunc n A:PowerSeries K)-A) b) :
    Near b (traceList A s (discRoots A d)) (evalSum (discRoots A d) (traceTest A s n)) := by
  apply Near.sum h.nonneg
  intro x hx
  have hu := p.root_unit hx
  have h1 := h.flip.deriv
  rw [map_sub] at h1
  have h2 := (fades_poly (trunc n A)).deriv
  have hd := p.fades.deriv
  have hh := (hd.near h2 h1 hu).pow (hd.value_bound ha.deriv hu)
    (h2.value_bound (cap_of_trunc ha n).deriv hu) (s+1)
  rw [derivative_coe,value_poly _ hu] at hh
  rw [derivTraceTerm,traceTest,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_pow]
  exact hh.unit_left (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hu)

end CP20.Tate
