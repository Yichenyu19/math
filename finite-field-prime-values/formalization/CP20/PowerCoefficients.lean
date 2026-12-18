import CP20.UnityProduct

/-!
# Power sums and second elementary power sums as two coefficients
-/
noncomputable section
open PowerSeries
namespace CP20.Tate
open CP20.Wild (rev revProd rev_factor ps_char)
open CP20.Roots (ps pairs)
variable {K : Type} [NormedField K] {n k d : ℕ}

def powerProduct (l : List K) (n k : ℕ) :=
  (l.map fun z => 1-C (z^n)*X^k).prod

def doublePower (l : List K) (n : ℕ) :=
  pairs (fun x y => x^n*y^n) l

theorem power_cons (l : List K) (x : K) (n k : ℕ) :
    powerProduct (x::l) n k = (1-C (x^n)*X^k)*powerProduct l n k := rfl

theorem double_cons (l : List K) (x : K) (n : ℕ) :
    doublePower (x::l) n = x^n*ps l n + doublePower l n := by
  rw [doublePower,pairs,List.sum_map_mul_left]
  rfl

theorem ps_zero (l : List K) : ps l 0 = l.length := by simp [ps]

theorem power_const (l : List K) (n : ℕ) (hk : 0 < k) :
    coeff 0 (powerProduct l n k) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply]
  induction l with
  | nil => simp [powerProduct]
  | cons x l ih =>
    rw [power_cons,map_mul,map_sub,map_mul,map_one,map_pow constantCoeff X k,constantCoeff_X,
      zero_pow hk.ne',mul_zero,sub_zero,one_mul,ih]

theorem power_lt (l : List K) (n : ℕ) {j : ℕ} (hj : 0 < j) (hk : j < k) :
    coeff j (powerProduct l n k) = 0 := by
  induction l with
  | nil =>
    change coeff j (1:PowerSeries K) = 0
    rw [coeff_one,ite_eq_right hj.ne']
  | cons x l ih =>
    rw [power_cons,sub_mul,one_mul,map_sub,ih,mul_assoc,coeff_C_mul,
      coeff_X_pow_mul',ite_eq_right hk.not_ge,mul_zero,sub_zero]

variable [CharP K 2]
attribute [local instance] ps_char

theorem double_zero (l : List K) (hl : l.length = 2*d) : doublePower l 0 = (d:K) := by
  induction d generalizing l with
  | zero =>
    have he : l = [] := List.length_eq_zero_iff.mp (by omega)
    rw [he,Nat.cast_zero];rfl
  | succ d ih =>
    match l with
    | [] | [_] => simp only [List.length_nil,List.length_cons] at hl;omega
    | x::y::l =>
      simp only [List.length_cons] at hl
      have hd : l.length = 2*d := by omega
      rw [double_cons,double_cons,ps_zero,ps_zero,List.length_cons,hd,
        pow_zero,pow_zero,one_mul,one_mul,ih l hd,Nat.cast_add,Nat.cast_one,
        (CharP.cast_eq_zero_iff K 2 _).mpr (dvd_mul_right _ _),zero_add,zero_add,
        Nat.cast_succ,add_comm]

theorem power_first (l : List K) (n : ℕ) (hk : 0 < k) :
    coeff k (powerProduct l n k) = ps l n := by
  induction l with
  | nil =>
    change coeff k (1:PowerSeries K) = 0
    rw [coeff_one,ite_eq_right hk.ne']
  | cons x l ih =>
    rw [power_cons,sub_mul,one_mul,map_sub,ih,mul_assoc,coeff_C_mul,
      coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,power_const l _ hk,mul_one,
      CharTwo.sub_eq_add,add_comm]
    rfl

theorem power_second (l : List K) (n : ℕ) (hk : 0 < k) :
    coeff (2*k) (powerProduct l n k) = doublePower l n := by
  induction l with
  | nil =>
    change coeff (2*k) (1:PowerSeries K) = 0
    rw [coeff_one,ite_eq_right (by omega)]
  | cons x l ih =>
    rw [power_cons,sub_mul,one_mul,map_sub,ih,mul_assoc,coeff_C_mul,
      coeff_X_pow_mul',ite_eq_left (by omega),show 2*k-k = k by omega,
      power_first l _ hk,CharTwo.sub_eq_add,add_comm,double_cons]

variable [IsAlgClosed K]

omit [CharP K 2] in
theorem orbit_powers (hn : 0 < n) (l : List K) :
    orbitProduct (unity K n) (revProd l) = powerProduct l n n := by
  induction l with
  | nil => exact orbit_one _
  | cons x l ih =>
    change orbitProduct _ ((1-C x*X)*revProd l) = _
    rw [orbit_mul,orbit_linear hn,ih,power_cons]

theorem orbit_even_powers (hn : 0 < n) (l : List K) :
    orbitProduct (unity K n) (twice (revProd l)) = powerProduct l n (2*n) := by
  induction l with
  | nil =>
    change orbitProduct _ (expand 2 _ 1) = 1
    rw [map_one,orbit_one]
  | cons x l ih =>
    change orbitProduct _ (expand 2 _ ((1-C x*X)*revProd l)) = _
    rw [map_mul]
    change orbitProduct _ (twice (1-C x*X)*twice (revProd l)) = _
    rw [orbit_mul,orbit_twice_linear hn,ih,power_cons]

end CP20.Tate
