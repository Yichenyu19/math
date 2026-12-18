import CP20.ReciprocalGuard

/-!
# Products over the full multiset of roots of unity

In characteristic two these roots need not be distinct. Using the
multiset, with multiplicities, gives the same identity for every n>0.
-/
noncomputable section
open IsUltrametricDist PowerSeries
open scoped Polynomial
namespace CP20.Tate
open CP20.Wild (rev revProd rev_factor ps_char)
variable {K : Type} [NormedField K] {A B : PowerSeries K} {x : K}
variable {d n m : ℕ} {η u v : ℝ}

def unity (K : Type) [NormedField K] (n : ℕ) : List K :=
  ((Polynomial.X^n-Polynomial.C (1:K)).roots).toList

def orbitProduct (l : List K) (A : PowerSeries K) :=
  (l.map fun z => rescale z A).prod

theorem orbit_one (l : List K) : orbitProduct l 1 = 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change rescale x 1 * orbitProduct l 1 = 1
    rw [map_one,one_mul,ih]

theorem orbit_mul (l : List K) (A B : PowerSeries K) :
    orbitProduct l (A*B) = orbitProduct l A * orbitProduct l B := by
  induction l with
  | nil => simp [orbitProduct]
  | cons x l ih =>
    change rescale x (A*B)*orbitProduct l (A*B) =
      rescale x A*orbitProduct l A*(rescale x B*orbitProduct l B)
    rw [map_mul,ih,mul_mul_mul_comm]

theorem norm_unity (hn : 0 < n) (hx : x ∈ unity K n) : ‖x‖ = 1 := by
  rw [unity,Multiset.mem_toList,
    Polynomial.mem_roots (Polynomial.monic_X_pow_sub_C _ hn.ne').ne_zero,
    Polynomial.IsRoot,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_C,sub_eq_zero] at hx
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne',← norm_pow,hx,norm_one]

theorem Guard.orbit [IsUltrametricDist K] (hu : 0 ≤ u) (hv : 0 ≤ v) (h : Guard u v m A B)
    (l : List K) (hl : ∀ z ∈ l, ‖z‖ = 1) :
    Guard u v m (orbitProduct l A) (orbitProduct l B) := by
  induction l with
  | nil =>
    intro i
    change Atom u v m i (coeff i (1:PowerSeries K)) (coeff i 1)
    refine Atom.diagonal hu hv (Cap.one _) ?_
    intro he
    rw [coeff_one,ite_eq_right (by omega)]
  | cons x l ih =>
    exact Guard.mul hu hv (h.rescaled (hl x (by simp)))
      (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))

theorem rescale_constant (z x : K) : rescale z (C x) = C x := by
  ext n
  rw [coeff_rescale,coeff_C]
  split
  · subst n;rw [pow_zero,one_mul]
  rw [mul_zero]

theorem orbit_linear_aux (l : List K) (x : K) :
    orbitProduct l (1-C x*X) = rescale x (revProd l) := by
  induction l with
  | nil => simp [orbitProduct,revProd]
  | cons z l ih =>
    change rescale z (1-C x*X)*orbitProduct l (1-C x*X) =
      rescale x ((1-C z*X)*revProd l)
    rw [ih,map_mul,map_sub,map_sub,map_one,map_one,map_mul,map_mul,rescale_constant,
      rescale_constant,rescale_X,rescale_X,mul_left_comm (C x) (C z)]

variable [IsAlgClosed K]

theorem rev_unity (K : Type) [NormedField K] [IsAlgClosed K] (hn : 0 < n) :
    revProd (unity K n) = 1-X^n := by
  have he := rev_factor (F:=Polynomial.X^n-Polynomial.C (1:K)) (Multiset.coe_toList _)
  rw [Polynomial.natDegree_X_pow_sub_C,(Polynomial.monic_X_pow_sub_C _ hn.ne').leadingCoeff,
    map_one,map_one,one_mul,rev,Polynomial.reflect_sub,Polynomial.reflect_monomial,
    Polynomial.revAt_le le_rfl,Nat.sub_self,pow_zero,Polynomial.reflect_one,
    Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_pow,Polynomial.coe_X] at he
  unfold unity
  rw [map_one]
  exact he.symm

theorem orbit_linear (hn : 0 < n) (x : K) :
    orbitProduct (unity K n) (1-C x*X) = 1-C (x^n)*X^n := by
  rw [orbit_linear_aux,rev_unity _ hn,map_sub,map_one,map_pow,rescale_X,mul_pow,map_pow]

variable [CharP K 2]
attribute [local instance] ps_char

theorem orbit_twice_linear (hn : 0 < n) (x : K) :
    orbitProduct (unity K n) (twice (1-C x*X)) = 1-C (x^n)*X^(2*n) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  have hs : twice (1-C x*X) = (1-C z*X)^2 := by
    rw [twice,map_sub,map_one,map_mul,expand_C,expand_X,CharTwo.sub_eq_add,
      CharTwo.sub_eq_add,CharTwo.add_sq,one_pow,mul_pow,← map_pow,hz]
  rw [hs,sq,orbit_mul,orbit_linear hn,← sq,CharTwo.sub_eq_add,CharTwo.add_sq,one_pow,
    mul_pow,← map_pow,← pow_mul,← pow_mul,mul_comm n 2,pow_mul,hz,CharTwo.sub_eq_add]

end CP20.Tate
