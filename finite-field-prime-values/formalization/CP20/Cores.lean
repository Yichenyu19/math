import CP20.PerfectCoefficients

/-!
# The canonical separable core Q(T,X) = R(T,X^(p^h))

The construction is over K[T], not just its fraction field; in
particular the identities specialize at every polynomial input.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Fixed
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

structure Core (p : ℕ) (Q : K[X][X]) where
  height : ℕ
  base : K[X][X]
  expand_eq : expand K[X] (p^height) base = Q
  outer_ne : derivative base ≠ 0

theorem core_exists (p : ℕ) [Fact p.Prime] [CharP K p]
    {Q : K[X][X]} (hd : 0 < Q.natDegree) : Nonempty (Core p Q) := by
  have hp : p.Prime := Fact.out
  by_cases h : derivative Q = 0
  · let A := contract p Q
    have he : expand K[X] p A = Q := expand_contract p h hp.ne_zero
    have hn : A.natDegree * p = Q.natDegree := by rw [← natDegree_expand,he]
    have ha : 0 < A.natDegree := Nat.pos_of_ne_zero (fun hz => by rw [hz,zero_mul] at hn;omega)
    have hl : A.natDegree < Q.natDegree := by
      rw [← hn]
      exact (Nat.lt_mul_iff_one_lt_right ha).mpr hp.one_lt
    obtain ⟨r⟩ := core_exists p ha
    refine ⟨⟨r.height+1,r.base,?_,r.outer_ne⟩⟩
    rw [pow_succ',expand_mul,r.expand_eq,he]
  · exact ⟨⟨0,Q,by rw [pow_zero,expand_one],h⟩⟩
termination_by Q.natDegree

theorem power_derivative (p : ℕ) [Fact p.Prime] [CharP K p]
    {h : ℕ} (hh : h ≠ 0) (R : K[X][X]) :
    derivative (expand K[X] (p^h) R) = 0 := by
  rw [derivative_expand,Nat.cast_pow,CharP.cast_eq_zero,zero_pow hh,zero_mul,mul_zero]

namespace Core
variable {Q : K[X][X]}

theorem unique (r s : Core p Q) : r = s := by
  have hp : p.Prime := Fact.out
  have hle (a b : Core p Q) : a.height ≤ b.height := by
    by_contra! he
    obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le he.le
    have hm' : m ≠ 0 := by omega
    have hh := a.expand_eq.trans b.expand_eq.symm
    rw [hm,pow_add,expand_mul,expand_inj (pow_pos hp.pos _)] at hh
    exact b.outer_ne (hh ▸ power_derivative p hm' a.base)
  have hh := le_antisymm (hle r s) (hle s r)
  have he := r.expand_eq.trans s.expand_eq.symm
  rw [hh,expand_inj (pow_pos hp.pos _)] at he
  cases r;cases s
  simp only at hh he
  congr

omit [CharP K p] [Fact p.Prime] in
theorem degree (r : Core p Q) : Q.natDegree = r.base.natDegree * p^r.height := by
  exact (congrArg natDegree r.expand_eq).symm.trans (natDegree_expand _ _)

omit [CharP K p] [Fact p.Prime] in
theorem positive (r : Core p Q) : 0 < r.base.natDegree := by
  apply Nat.pos_of_ne_zero
  intro h
  exact r.outer_ne (by rw [eq_C_of_natDegree_eq_zero h,derivative_C])

omit [CharP K p] in
theorem irreducible (r : Core p Q) (hi : Irreducible Q) : Irreducible r.base :=
  of_irreducible_expand (pow_ne_zero r.height (Fact.out : p.Prime).ne_zero)
    (by rw [r.expand_eq];exact hi)

omit [CharP K p] in
theorem primitive (r : Core p Q) (hi : Irreducible Q) : r.base.IsPrimitive :=
  (r.irreducible hi).isPrimitive r.positive.ne'

omit [CharP K p] in
theorem resultant_outer (r : Core p Q) (hi : Irreducible Q) :
    r.base.resultant (derivative r.base) ≠ 0 :=
  outer_resultant (r.primitive hi) (r.irreducible hi) r.positive r.outer_ne

omit [CharP K p] [Fact p.Prime] in
theorem evaluate (r : Core p Q) (Y : K[X]) :
    Q.eval Y = r.base.eval (Y^(p^r.height)) := by
  have h := congrArg (eval Y) r.expand_eq
  rw [expand_eq_comp_X_pow,eval_comp,eval_pow,eval_X] at h
  exact h.symm

theorem outer_zero_iff (r : Core p Q) : derivative Q = 0 ↔ r.height ≠ 0 := by
  constructor
  · intro h hz
    have he := r.expand_eq
    rw [hz,pow_zero,expand_one] at he
    exact r.outer_ne (by rw [he,h])
  · intro hh
    exact (congrArg derivative r.expand_eq).symm.trans (power_derivative p hh r.base)

omit [CharP K p] in
theorem inner_expand (r : Core p Q) : expand K[X] (p^r.height) (inner r.base) = inner Q := by
  have hp := pow_pos (Fact.out : p.Prime).pos r.height
  ext i : 1
  rw [coeff_inner,← congrArg (fun P => P.coeff i) r.expand_eq,coeff_expand hp,coeff_expand hp]
  split
  · exact coeff_inner _ _
  · rw [map_zero]

theorem resultant_inner [Finite K] (r : Core p Q) (hi : Irreducible Q)
    (hh : r.height ≠ 0) : r.base.resultant (inner r.base) ≠ 0 := by
  refine inner_resultant (r.primitive hi) (r.irreducible hi) fun he => ?_
  exact inner_ne (p:=p) hi (r.outer_zero_iff.mpr hh)
    (by rw [← r.inner_expand,he,map_zero])

theorem specialize (r : Core p Q) (hh : r.height ≠ 0)
    {Y S : K[X]} (hs : Covers S (r.base.resultant (inner r.base)))
    (ha : IsCoprime S (Q.eval Y)) : (Q.eval Y).Separable := by
  rw [separable_def,derivative_inseparable (r.outer_zero_iff.mpr hh),
    ← r.inner_expand,expand_eq_comp_X_pow,eval_comp,eval_pow,eval_X,r.evaluate]
  rw [r.evaluate] at ha
  exact coprime_eval r.positive hs ha

end Core
end CP20.Fixed
