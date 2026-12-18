import CP20.SignExpansion

/-!
# Uniformly closed integral function rings and formal-series families

Working over arbitrary parameter sets allows all operations to be checked
before passing to any particular multivariate polynomial model.
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Tate
variable {K T : Type} [NormedField K]

structure UniformRing (T K : Type) [NormedField K] where
  Mem : (T → K) → Prop
  constant : ∀ c : K, ‖c‖ ≤ 1 → Mem (fun _ => c)
  add : ∀ {f g}, Mem f → Mem g → Mem (fun x => f x + g x)
  sub : ∀ {f g}, Mem f → Mem g → Mem (fun x => f x - g x)
  mul : ∀ {f g}, Mem f → Mem g → Mem (fun x => f x * g x)
  limit : ∀ {f}, (∀ ε > (0:ℝ), ∃ g, Mem g ∧ ∀ x, Near ε (f x) (g x)) → Mem f

def UniformTail (A : T → PowerSeries K) : Prop :=
  ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ x n, N ≤ n → ‖coeff n (A x)‖ ≤ ε

namespace UniformRing
variable {R : UniformRing T K} {A B : T → PowerSeries K} {f : T → K}

def Series (R : UniformRing T K) (A : T → PowerSeries K) : Prop :=
  ∀ n, R.Mem (fun x => coeff n (A x))

theorem zero (R : UniformRing T K) : R.Mem (fun _ => 0) :=
  R.constant 0 (by simp)

theorem one (R : UniformRing T K) : R.Mem (fun _ => 1) :=
  R.constant 1 norm_one.le

theorem sum {ι : Type} {u : ι → T → K} (s : Finset ι) (h : ∀ i ∈ s, R.Mem (u i)) :
    R.Mem (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using R.zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact R.add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem Series.add (ha : R.Series A) (hb : R.Series B) :
    R.Series (fun x => A x + B x) := by
  intro n
  simp only [map_add]
  exact R.add (ha n) (hb n)

theorem Series.sub (ha : R.Series A) (hb : R.Series B) :
    R.Series (fun x => A x - B x) := by
  intro n
  simp only [map_sub]
  exact R.sub (ha n) (hb n)

theorem Series.mul (ha : R.Series A) (hb : R.Series B) :
    R.Series (fun x => A x * B x) := by
  intro n
  simp only [coeff_mul]
  exact R.sum (u:=fun (p : ℕ × ℕ) x => coeff p.1 (A x) * coeff p.2 (B x)) _ (fun p _ =>
    R.mul (ha _) (hb _))

theorem C_series (h : R.Mem f) : R.Series (fun x => C (f x)) := by
  intro n
  simp only [coeff_C]
  by_cases hn : n = 0
  · simpa only [ite_eq_left hn] using h
  simp only [ite_eq_right hn];exact R.zero

theorem X_series (R : UniformRing T K) (n : ℕ) : R.Series (fun _ => X^n) := by
  intro k
  simp only [coeff_X_pow]
  exact R.constant _ (by split <;> simp)

theorem Series.trunc (ha : R.Series A) (N : ℕ) :
    R.Series (fun x => (PowerSeries.trunc N (A x) : PowerSeries K)) := by
  intro n
  simp only [Polynomial.coeff_coe,coeff_trunc]
  by_cases hn : n < N
  · simp only [ite_eq_left hn];exact ha _
  simp only [ite_eq_right hn];exact R.zero

variable [IsUltrametricDist K]

theorem Series.deriv (ha : R.Series A) :
    R.Series (fun x => derivative (A x)) := by
  intro n
  simp only [coeff_derivative,← Nat.cast_succ]
  exact R.mul (ha _) (R.constant _ (IsUltrametricDist.norm_natCast_le_one K _))

omit [IsUltrametricDist K] in
theorem Series.inv (ha : R.Series A) (hc : ∀ x, constantCoeff (A x) = 1) :
    R.Series (fun x => (A x)⁻¹) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    simp only [coeff_inv n,hc,inv_one]
    by_cases hn : n = 0
    · simp only [ite_eq_left hn];exact R.one
    simp only [ite_eq_right hn]
    refine R.mul (R.constant _ (by simp)) ?_
    refine R.sum (u:=fun (p : ℕ × ℕ) x => if p.2 < n then
      coeff p.1 (A x) * coeff p.2 (A x)⁻¹ else 0) _ ?_
    intro p _
    by_cases hp : p.2 < n
    · simp only [ite_eq_left hp];exact R.mul (ha _) (ih _ hp)
    simp only [ite_eq_right hp];exact R.zero

end UniformRing
end CP20.Tate
