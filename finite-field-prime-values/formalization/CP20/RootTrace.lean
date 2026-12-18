import CP20.EulerOdd

/-!
# Trace of arbitrary polynomials on the full root multiset

Work in K[[X]] at infinity with reversed polynomials. This avoids
Laurent-series coercions, and never assumes separability.
-/
noncomputable section
open PowerSeries Finset
open scoped Polynomial
namespace CP20.Wild
variable {K : Type} [Field K] {F G : K[X]} {m d : ℕ} {l : List K}

def geometric (x : K) : PowerSeries K := PowerSeries.mk (fun n => x^n)
def geomSum (l : List K) := (l.map geometric).sum
def revProd (l : List K) := (l.map fun x => 1-C x*X).prod
def evalSum (l : List K) (G : K[X]) := (l.map fun x => G.eval x).sum

theorem geometric_inverse (x : K) : (1-C x*X)*geometric x = 1 := by
  ext i
  rw [sub_mul,one_mul,mul_assoc,map_sub,coeff_C_mul]
  cases i with
  | zero => rw [coeff_zero_X_mul,mul_zero,sub_zero,geometric,coeff_mk,pow_zero,coeff_zero_one]
  | succ i =>
    rw [coeff_succ_X_mul,geometric,coeff_mk,coeff_mk,pow_succ',sub_self,
      coeff_one,ite_eq_right (Nat.succ_ne_zero _)]

theorem coefficient_eval (x : K) (hg : G.natDegree ≤ d) :
    coeff d (rev d G * geometric x) = G.eval x := by
  rw [mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (geometric x)*coeff j (rev d G)),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hg)]
  refine Finset.sum_congr rfl ?_
  intro i hi
  rw [Finset.mem_range] at hi
  rw [rev_coeff _ (Nat.sub_le _ _),Nat.sub_sub_self (by omega),geometric,coeff_mk,mul_comm]

theorem evalSum_eq (l : List K) (hg : G.natDegree ≤ d) :
    evalSum l G = coeff d (rev d G * geomSum l) := by
  induction l with
  | nil => simp [evalSum,geomSum]
  | cons x l ih =>
    change G.eval x + evalSum l G = coeff d (rev d G * (geometric x + geomSum l))
    rw [mul_add,map_add,coefficient_eval x hg,ih]

theorem rev_list (l : List K) :
    ((l.map fun x => Polynomial.X - Polynomial.C x).prod.reverse : PowerSeries K) =
      revProd l := by
  induction l with
  | nil => simp [revProd,Polynomial.reverse,Polynomial.reflect_one]
  | cons x l ih =>
    have hr : ((Polynomial.X - Polynomial.C x).reverse : PowerSeries K) = 1 - C x*X := by
      rw [Polynomial.reverse,Polynomial.natDegree_X_sub_C,Polynomial.reflect_sub,
        Polynomial.reflect_one_X,Polynomial.reflect_C,pow_one,Polynomial.coe_sub,
        Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_X,Polynomial.coe_C]
    rw [List.map_cons,List.prod_cons,Polynomial.reverse_mul_of_domain,Polynomial.coe_mul,hr,ih]
    rfl

theorem rev_factor [IsAlgClosed K] (hl : (↑l : Multiset K) = F.roots) :
    rev F.natDegree F = C F.leadingCoeff * revProd l := by
  change (F.reverse : PowerSeries K) = _
  conv_lhs => rw [Roots.list_factor hl]
  rw [Polynomial.reverse_mul_of_domain,Polynomial.reverse_C,Polynomial.coe_mul,
    Polynomial.coe_C,rev_list]

variable [CharP K 2]
attribute [local instance] ps_char

theorem rev_log (l : List K) :
    euler (revProd l) = revProd l*(geomSum l + l.length) := by
  induction l with
  | nil => simp [revProd,geomSum,euler,Derivation.map_one_eq_zero]
  | cons x l ih =>
    have he : euler (1-C x*X) = (1-C x*X)*(geometric x+1) := by
      rw [mul_add,geometric_inverse,mul_one,euler,map_sub,Derivation.map_one_eq_zero,
        Derivation.leibniz,derivative_X,derivative_C,smul_zero,add_zero,smul_eq_mul,
        mul_one,zero_sub,mul_neg,mul_comm X,← add_sub_assoc,CharTwo.add_self_eq_zero,zero_sub]
    change euler ((1-C x*X)*revProd l) =
      (1-C x*X)*revProd l*(geometric x + geomSum l + ((l.length+1 : ℕ) : PowerSeries K))
    rw [euler_mul,he,ih,Nat.cast_add,Nat.cast_one]
    ring

theorem geomSum_eq [IsAlgClosed K] (hl : (↑l : Multiset K) = F.roots)
    (hf : F ≠ 0) (hm : F.natDegree = m) (he : 2 ∣ m) :
    geomSum l = euler (rev m F)*(rev m F)⁻¹ := by
  have hp : constantCoeff (rev m F) ≠ 0 := by
    rw [rev_const hm];exact Polynomial.leadingCoeff_ne_zero.mpr hf
  have hw : rev m F = C F.leadingCoeff * revProd l := hm ▸ rev_factor hl
  have hg : euler (rev m F) = geomSum l * rev m F := by
    rw [hw,euler_mul,euler_C,zero_mul,zero_add,rev_log,Roots.root_length hl,hm,
      (CharP.cast_eq_zero_iff (PowerSeries K) 2 _).mpr he,add_zero]
    ring
  rw [hg,mul_assoc,PowerSeries.mul_inv_cancel _ hp,mul_one]

theorem trace_at_infinity [IsAlgClosed K] (hl : (↑l : Multiset K) = F.roots)
    (hm : F.natDegree = m) (hp : 0 < m) (he : 2 ∣ m) (hg : G.natDegree ≤ d) :
    evalSum l G = coeff d (rev d G * (euler (rev m F)*(rev m F)⁻¹)) := by
  have hf : F ≠ 0 := fun h => by rw [h,Polynomial.natDegree_zero] at hm;omega
  rw [evalSum_eq l hg,geomSum_eq hl hf hm he]

end CP20.Wild
