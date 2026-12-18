import CP20.Diagonal

/-!
# The inverse fourth-power dependence of Berlekamp's root sum

Rather than passing to Witt vectors, expand the fourth power of
the divided difference of F. Off-diagonal terms are power sums and
the diagonal terms are the reciprocal-product coefficients computed above.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Roots
variable {L : Type} [Field L]

/-- Divided difference of the monomial of degree k. Remove opposite
endpoints at the same time so that no division by two is involved. -/
def secant : ℕ → L → L → L
  | 0, _, _ => 0
  | 1, _, _ => 1
  | k+2, x, y => x^(k+1) + y^(k+1) + x*y*secant k x y

theorem secant_mul (k : ℕ) (x y : L) :
    secant k x y * (x-y) = x^k-y^k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [secant]
  | one => simp [secant]
  | more k ih _ =>
    rw [secant, add_mul, mul_assoc (x*y), ih]
    ring

def slope (F : L[X]) (x y : L) :=
  ∑ k ∈ Finset.range (F.natDegree+1), F.coeff k * secant k x y

theorem slope_mul (F : L[X]) (x y : L) :
    slope F x y * (x-y) = F.eval x - F.eval y := by
  rw [slope,Finset.sum_mul,eval_eq_sum_range,eval_eq_sum_range,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_assoc,secant_mul,mul_sub]

def shell (k u : ℕ) (x y : L) :=
  x^(4*u+1) * y^(4*u+1) * (secant k x y)^4

/-- Independent of the coefficient c of the quadratic form. -/
def residue (F : L[X]) : ℕ → ℕ → L
  | 0, _ => 0
  | 1, u => diagonalTerm F (4*u+1)
  | k+2, u => residue F k (u+1)

def offset (F : L[X]) : L :=
  ∑ k ∈ Finset.range (F.natDegree+1), (F.coeff k)^4 * residue F k 0

variable [CharP L 2]

theorem fourth_add (x y : L) : (x+y)^4 = x^4+y^4 :=
  map_add (iterateFrobenius L 2 2) x y

theorem fourth_sum {ι : Type} (s : Finset ι) (v : ι → L) :
    (∑ i ∈ s, v i)^4 = ∑ i ∈ s, (v i)^4 :=
  map_sum (iterateFrobenius L 2 2) v s

theorem shell_step (k u : ℕ) (x y : L) :
    shell (k+2) u x y =
    (x^(4*u+1)*y^(4*(u+k+1)+1)+x^(4*(u+k+1)+1)*y^(4*u+1)) +
      shell k (u+1) x y := by
  rw [shell,secant,fourth_add,fourth_add,shell]
  ring

theorem shell_sum [IsAlgClosed L] {F : L[X]} (hn : 0 < F.natDegree)
    {c : L} (hc : c ≠ 0) {l : List L} (hl : (↑l : Multiset L) = (value F c).roots)
    (hd : l.Nodup) (k u : ℕ) (hk : k+2*u ≤ F.natDegree) :
    pairs (shell k u) l = residue F k u +
      if k+2*u = F.natDegree then ((k/2 : ℕ):L)*(c^2/F.leadingCoeff^2)^2 else 0 := by
  induction k using Nat.twoStepInduction generalizing u with
  | zero =>
    have hz : pairs (fun _ _ => (0 : L)) l = 0 := by
      clear hl hd
      induction l with
      | nil => rfl
      | cons x xs ih => simp [pairs,ih]
    unfold shell
    simp [secant,residue,hz]
  | one =>
    have he := diagonal hn hc hl (d := 4*u+1) (by omega) (by omega)
    unfold shell
    simp [secant,residue,he]
  | more k ih _ =>
    have hstep : shell (k+2) u =
        fun x y : L => (x^(4*u+1)*y^(4*(u+k+1)+1)+x^(4*(u+k+1)+1)*y^(4*u+1)) +
          shell k (u+1) x y := funext fun x => funext fun y => shell_step k u x y
    rw [hstep, pairs_add, off_diagonal hn hc hl hd (by omega) (by omega) hk,
      ih (u+1) (by omega), residue, show k+2*(u+1) = k+2+2*u by omega,
      show (k+2)/2 = k/2+1 by omega, Nat.cast_add,Nat.cast_one]
    split <;> ring

theorem secant_entry {F : L[X]} {c x y : L}
    (hx : x ∈ (value F c).roots) (hy : y ∈ (value F c).roots) (hne : x ≠ y) :
    c^4 * (x*y/(x+y)^2) = x*y*(slope F x y)^4 := by
  have hroot (z : L) (hz : z ∈ (value F c).roots) : F.eval z ^ 2 = c^2*z := by
    have he := (isRoot_of_mem_roots hz)
    rwa [IsRoot.def,value,eval_add,eval_pow,eval_mul,eval_C,eval_X,CharTwo.add_eq_zero] at he
  have he := congrArg (fun a : L => a^2) (slope_mul F x y)
  simp only [CharTwo.sub_eq_add,mul_pow,CharTwo.add_sq,hroot x hx,hroot y hy,← mul_add] at he
  have hs : slope F x y ^ 2 * (x+y) = c^2 :=
    mul_right_cancel₀ (add_ne_zero_of_ne hne) (by rw [mul_assoc,← sq,CharTwo.add_sq]; exact he)
  have hh : slope F x y ^ 4 * (x+y)^2 = c^4 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul, ← mul_pow,hs,pow_mul]
  rw [← hh]
  have hne' := add_ne_zero_of_ne hne
  field_simp

theorem sum_entries {F : L[X]}
    {c : L} {l : List L} (hl : (↑l : Multiset L) = (value F c).roots)
    (hd : l.Nodup) :
    c^4 * berlekamp l =
      ∑ k ∈ Finset.range (F.natDegree + 1), (F.coeff k)^4 * pairs (shell k 0) l := by
  rw [berlekamp,← pairs_scale]
  simp_rw [← pairs_scale]
  rw [← pairs_sum]
  refine pairs_congr ?_ hd
  intro x hx y hy hne
  have hm (z : L) (hz : z ∈ l) : z ∈ (value F c).roots := by rwa [← hl, Multiset.mem_coe]
  rw [secant_entry (hm x hx) (hm y hy) hne, slope, fourth_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [shell,mul_pow]
  ring

/-- The offset depends on F alone. No choice of square roots or lifts. -/
theorem berlekamp_value [IsAlgClosed L] {F : L[X]} (hn : 0 < F.natDegree)
    {c : L} (hc : c ≠ 0) {l : List L} (hl : (↑l : Multiset L) = (value F c).roots)
    (hd : l.Nodup) :
    berlekamp l = ((F.natDegree / 2 : ℕ) : L) + (c⁻¹)^4 * offset F := by
  have ha : F.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (fun h => by rw [h,natDegree_zero] at hn; omega)
  have he : c^4 * berlekamp l = offset F + ((F.natDegree / 2 : ℕ) : L)*c^4 := by
    rw [sum_entries hl hd,offset]
    have hS := Finset.sum_ite_eq' (Finset.range (F.natDegree+1)) F.natDegree
      (fun _ => ((F.natDegree / 2 : ℕ) : L)*c^4)
    rw [ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self _))] at hS
    rw [← hS]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k + 2*0 ≤ F.natDegree := by have := Finset.mem_range.mp hk; omega
    rw [shell_sum hn hc hl hd k 0 hk0, mul_zero, add_zero, mul_add]
    by_cases h : k = F.natDegree
    · subst k
      simp only [ite_true,coeff_natDegree]
      field_simp
    · simp [h]
  apply mul_left_cancel₀ (pow_ne_zero 4 hc)
  rw [he,mul_add,← mul_assoc,← mul_pow,mul_inv_cancel₀ hc,one_pow,one_mul]
  ring

end CP20.Roots
