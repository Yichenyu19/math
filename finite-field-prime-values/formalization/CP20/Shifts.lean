import CP20.Classes
import CP20.FourSigns
import CP20.Orthogonal

/-!
# Admissible translations on a short polynomial progression

Low shifts have one degree class modulo four. Their differences match
middle shifts in the four-point identity. Odd tags, used only to count
the low-derivative exception, do not preserve the derivative.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Difference
open Roots Classes
variable {K : Type} [Field K] [CharP K 2]

theorem derivative_even {F : K[X]} (h : F.derivative ≠ 0) :
    F.derivative.natDegree % 2 = 0 := by
  by_contra he
  have hz : ((F.derivative.natDegree : K)+1) = 0 := by
    rw [← Nat.cast_succ,CharP.cast_eq_zero_iff K 2]
    omega
  apply leadingCoeff_ne_zero.mpr h
  rw [← coeff_natDegree,coeff_derivative,hz,mul_zero]

def low (S : K[X]) (e : ℕ) (P : K[X]) : K[X] := (S*X^e*P^2)^2

theorem low_add (S : K[X]) (e : ℕ) (P Q : K[X]) :
    low S e (P+Q) = low S e P + low S e Q := by
  rw [low,CharTwo.add_sq,mul_add,CharTwo.add_sq]
  rfl

theorem low_derivative (S : K[X]) (e : ℕ) (P : K[X]) : (low S e P).derivative = 0 := by
  simp [low,derivative_sq,CharTwo.two_eq_zero]

omit [CharP K 2] in
theorem low_dvd (S : K[X]) (e : ℕ) (P : K[X]) : S ∣ low S e P :=
  dvd_pow (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (by decide)

omit [CharP K 2] in
theorem low_degree {S P : K[X]} (hs : S ≠ 0) (e : ℕ) (hp : P ≠ 0) :
    low S e P ≠ 0 ∧ (low S e P).natDegree = 2*S.natDegree+2*e+4*P.natDegree := by
  have hx := pow_ne_zero e (X_ne_zero (R:=K))
  refine ⟨pow_ne_zero _ (mul_ne_zero (mul_ne_zero hs hx) (pow_ne_zero _ hp)),?_⟩
  rw [low,natDegree_pow,natDegree_mul (mul_ne_zero hs hx) (pow_ne_zero _ hp),
    natDegree_mul hs hx,natDegree_X_pow,natDegree_pow]
  omega

def middle (S : K[X]) (h : ℕ) (a : K) : K[X] := C a * (S * X^h)^2

theorem middle_props {S : K[X]} (hs : S.Monic) (h : ℕ) {a : K} (ha : a ≠ 0) :
    S ∣ middle S h a ∧ (middle S h a).derivative = 0 ∧
    (middle S h a).natDegree = 2*(S.natDegree+h) ∧ (middle S h a).leadingCoeff = a := by
  unfold middle
  refine ⟨dvd_mul_of_dvd_right (dvd_pow (dvd_mul_right _ _) (by decide)) _,?_,?_,?_⟩
  · simp [derivative_mul,derivative_sq,CharTwo.two_eq_zero]
  · rw [natDegree_C_mul ha,natDegree_pow,hs.natDegree_mul (monic_X_pow _),natDegree_X_pow]
  · simp [leadingCoeff_mul,leadingCoeff_pow,hs.leadingCoeff]

theorem choose_parity {d : ℕ} (hd : d%2=0) (b : ℕ) :
    ∃ e ≤ 1, (2 + 3*d + (2*b + 2*e)) % 4 = 0 := by
  by_cases h : (2+3*d+2*b)%4=0
  · exact ⟨0,by decide,by omega⟩
  · exact ⟨1,by decide,by omega⟩

theorem choose_middle {n W d b l : ℕ} (hn : 64 ≤ n)
    (hw : 99*n ≤ 100*W) (hb : 100*b ≤ n) (hd : 7*n ≤ 8*d) (hd' : d < n)
    (hl : 6*l ≤ n) (hp : (2+3*d+l)%4 = 0) :
    ∃ h : ℕ, l < 2*(b+h) ∧ 2*(b+h) < W ∧
      2 + 3*d + l + 2*(2*(b+h)) = 4*n := by
  exact ⟨(4*n-(2+3*d+l+4*b))/4,by omega,by omega,by omega⟩

def tag (S : K[X]) (n : ℕ) (P : K[X]) : K[X] :=
  X * (S * X^((7*n+15)/16) * P)^2

theorem tag_add (S : K[X]) (n : ℕ) (P Q : K[X]) :
    tag S n (P+Q) = tag S n P + tag S n Q := by
  rw [tag,mul_add,CharTwo.add_sq,mul_add]
  rfl

theorem tag_degree {S P : K[X]} (hs : S ≠ 0) (n : ℕ) (hp : P ≠ 0) :
    (tag S n P).natDegree = 1 + 2*(S.natDegree+(7*n+15)/16+P.natDegree) ∧
    7*n ≤ 8*(tag S n P).derivative.natDegree := by
  have hx := pow_ne_zero ((7*n+15)/16) (X_ne_zero (R:=K))
  have he : ((S*X^((7*n+15)/16)*P)^2).natDegree =
      2*(S.natDegree+(7*n+15)/16+P.natDegree) := by
    rw [natDegree_pow,natDegree_mul (mul_ne_zero hs hx) hp,natDegree_mul hs hx,natDegree_X_pow]
  unfold tag
  constructor
  · rw [natDegree_mul X_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hs hx) hp)),
      natDegree_X, he]
  · rw [derivative_mul,derivative_sq,show (2:K) = 0 from CharTwo.two_eq_zero,derivative_X]
    simp only [_root_.map_zero, zero_mul, mul_zero, add_zero, one_mul,he]
    omega

omit [CharP K 2] in
theorem tag_dvd (S : K[X]) (n : ℕ) (P : K[X]) : S ∣ tag S n P :=
  dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (by decide)) _

variable [Fintype K]

omit [CharP K 2] in
theorem low_bound {S P : K[X]} {n e : ℕ} (hs : S ≠ 0)
    (hb : 100*S.natDegree ≤ n) (he : e ≤ 1) (hp : P ∈ short K (2*(n/64))) :
    6*(low S e P).natDegree ≤ n := by
  by_cases h : P = 0
  · simp [h,low]
  · have hd := (natDegree_lt_iff_degree_lt h).mpr (mem_short.mp hp)
    rw [(low_degree hs e h).2]
    omega

theorem tag_bound {S P : K[X]} {n W : ℕ} (hs : S ≠ 0) (hn : 64 ≤ n)
    (hw : 99*n ≤ 100*W) (hb : 100*S.natDegree ≤ n) (hp : P ∈ short K (n/64)) :
    (tag S n P).natDegree < W := by
  by_cases h : P = 0
  · simp [h,tag]; omega
  · have hd := (natDegree_lt_iff_degree_lt h).mpr (mem_short.mp hp)
    rw [(tag_degree hs n h).1]
    omega

end CP20.Difference
