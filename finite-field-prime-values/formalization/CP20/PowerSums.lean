import CP20.Frobenius
import Mathlib.LinearAlgebra.Lagrange

/-!
# Power sums from Lagrange interpolation, in the original characteristic

If P has degree N, nonzero constant derivative d and leading coefficient a,
the sums of powers below N-1 vanish and the sum at N-1 is d/a. The
symmetrised off-diagonal mixed sums used in §2 reduce to these alone.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Roots
variable {L : Type} [Field L]

def ps (l : List L) (k : ℕ) : L := (l.map fun x => x ^ k).sum

theorem list_factor [IsAlgClosed L] {p : L[X]} {l : List L}
    (hl : (↑l : Multiset L) = p.roots) :
    p = C p.leadingCoeff * (l.map fun x => X - C x).prod := by
  have h := (IsAlgClosed.splits p).eq_prod_roots
  rw [← hl,Multiset.map_coe,Multiset.prod_coe] at h
  exact h

theorem root_length [IsAlgClosed L] {p : L[X]} {l : List L}
    (hl : (↑l : Multiset L) = p.roots) : l.length = p.natDegree := by
  rw [← Multiset.coe_card,hl,IsAlgClosed.card_roots_eq_natDegree]

theorem ps_lagrange [IsAlgClosed L] {p : L[X]} {l : List L} {d : L}
    (hl : (↑l : Multiset L) = p.roots) (hd : l.Nodup)
    (hder : derivative p = C d) (hd0 : d ≠ 0) {k : ℕ} (hk : k < p.natDegree) :
    ps l k = if k = p.natDegree-1 then d / p.leadingCoeff else 0 := by
  let s := l.toFinset
  have hcard : s.card = p.natDegree := (List.toFinset_card_of_nodup hd).trans (root_length hl)
  have hfac : p = C p.leadingCoeff * Lagrange.nodal s id := by
    rw [Lagrange.nodal, List.prod_toFinset _ hd]
    exact list_factor hl
  have hp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr
    (by intro h; rw [h,natDegree_zero] at hk; omega)
  have hden : ∀ i ∈ s, (∏ j ∈ s.erase i, (i - j)) = d / p.leadingCoeff := by
    intro i hi
    have h := congrArg (fun P => eval i (derivative P)) hfac
    change eval i (derivative p) = eval i (derivative _) at h
    rw [hder,eval_C,derivative_C_mul,eval_mul,eval_C] at h
    have hei := Lagrange.eval_nodal_derivative_eval_node_eq (v := (id : L → L)) hi
    rw [Lagrange.eval_nodal] at hei
    change eval i (derivative (Lagrange.nodal s id)) = (∏ j ∈ s.erase i, (i-j)) at hei
    rw [hei,mul_comm] at h
    exact (eq_div_iff hp).mpr h.symm
  have hx : ((X : L[X]) ^ k).degree < s.card := by
    rw [hcard,degree_X_pow]; exact_mod_cast hk
  have h := Lagrange.coeff_eq_sum (s := s) (v := (id : L → L)) (Set.injOn_id _) hx
  rw [coeff_X_pow,hcard] at h
  have hu : ∑ i ∈ s, eval (id i) ((X : L[X])^k) / ∏ j ∈ s.erase i, (id i - id j) =
      ps l k / (d / p.leadingCoeff) := by
    rw [ps,← List.sum_toFinset _ hd]
    simp only [div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by simp [hden i hi, div_eq_mul_inv]
  rw [hu] at h
  have he := (div_eq_iff (div_ne_zero hd0 hp)).mp h.symm
  rw [he]
  by_cases hk' : k = p.natDegree - 1
  · simp [hk']
  · simp [hk',Ne.symm hk']

theorem leading_value (F : L[X]) (hn : 0 < F.natDegree) {c : L} (hc : c ≠ 0) :
    (value F c).leadingCoeff = F.leadingCoeff ^ 2 := by
  rw [value, leadingCoeff_add_of_degree_lt', leadingCoeff_pow]
  apply degree_lt_degree
  rw [natDegree_C_mul_X _ (pow_ne_zero 2 hc), natDegree_pow]
  omega

variable [CharP L 2]

theorem ps_value [IsAlgClosed L] {F : L[X]} (hn : 0 < F.natDegree)
    {c : L} (hc : c ≠ 0) {l : List L} (hl : (↑l : Multiset L) = (value F c).roots)
    (hd : l.Nodup) {k : ℕ} (hk : k < 2 * F.natDegree) :
    ps l k = if k = 2 * F.natDegree - 1 then c ^ 2 / F.leadingCoeff ^ 2 else 0 := by
  rw [ps_lagrange hl hd (value_derivative F c) (pow_ne_zero 2 hc)
    (by rwa [value_degree F hn hc] : k < (value F c).natDegree),
    value_degree F hn hc, leading_value F hn hc]

theorem ps_twice (l : List L) (u : ℕ) : ps l (2*u) = (ps l u)^2 := by
  induction l with
  | nil => simp [ps]
  | cons a l ih =>
    simp only [ps,List.map_cons,List.sum_cons,CharTwo.add_sq] at *
    rw [ih, mul_comm 2, pow_mul]

/-- Cross terms of two different monomials, without dividing by 2. -/
theorem pairs_cross_ps (l : List L) (u v : ℕ) :
    pairs (fun x y => x^u*y^v + x^v*y^u) l =
      ps l u * ps l v + ps l (u+v) := by
  induction l with
  | nil => simp [ps,pairs]
  | cons x l ih =>
    rw [pairs,List.sum_map_add,List.sum_map_mul_left,List.sum_map_mul_left,ih]
    simp only [ps,List.map_cons,List.sum_cons,pow_add]
    rw [add_mul,mul_add,mul_add]
    generalize x^u = a
    generalize x^v = b
    generalize (l.map fun y => y^u).sum = s
    generalize (l.map fun y => y^v).sum = t
    generalize (l.map fun y => y^u*y^v).sum = z
    rw [show a*b + a*t + (s*b+s*t) + (a*b + z) =
        a*t + b*s + (s*t + z) + (a*b + a*b) by ring, CharTwo.add_self_eq_zero,add_zero]

theorem off_diagonal [IsAlgClosed L] {F : L[X]} (hn : 0 < F.natDegree)
    {c : L} (hc : c ≠ 0) {l : List L} (hl : (↑l : Multiset L) = (value F c).roots)
    (hd : l.Nodup) {u v k : ℕ} (hu : u < v) (he : u+v+1 = k) (hk : k ≤ F.natDegree) :
    pairs (fun x y => x^(4*u+1)*y^(4*v+1) + x^(4*v+1)*y^(4*u+1)) l =
      if k = F.natDegree then (c ^ 2 / F.leadingCoeff ^ 2) ^ 2 else 0 := by
  have hu' : 4*u+1 < 2*F.natDegree-1 := by omega
  rw [pairs_cross_ps, ps_value hn hc hl hd (by omega : 4*u+1 < 2*F.natDegree),
    ite_eq_right hu'.ne,zero_mul,zero_add,
    show 4*u+1+(4*v+1) = 2*(2*k-1) by omega,ps_twice,
    ps_value hn hc hl hd (by omega : 2*k-1 < 2*F.natDegree)]
  simp only [show (2*k-1 = 2*F.natDegree-1) ↔ k = F.natDegree by omega]
  split <;> simp

end CP20.Roots
