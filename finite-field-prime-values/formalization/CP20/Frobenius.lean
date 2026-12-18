import CP20.Pairs
import CP20.Arithmetic
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A characteristic-two Pellet sign argument, without lifting (CP20, §2)

For a prime factor of degree d we construct the ordered list of its d roots
by iterating q-Frobenius. Its period is exactly d by the finite-field
factorization of X^(q^j) - X. Moving its first entry to the end adds d-1
to the orientation statistic in characteristic two. Under concatenation
the cross terms are Frobenius invariant. The resulting statement concerns
the actual number of normalized factors.
-/

noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid
namespace CP20.Roots

variable {K L : Type} [Field K] [Fintype K] [Field L]
  [Algebra K L] [Algebra.IsAlgebraic K L]

def fr (K L : Type) [Field K] [Fintype K] [Field L]
    [Algebra K L] [Algebra.IsAlgebraic K L] : L →+* L :=
  (FiniteField.frobeniusAlgEquivOfAlgebraic K L).toRingEquiv.toRingHom

theorem fr_apply (x : L) : fr K L x = x ^ Fintype.card K := rfl

theorem fr_iterate (j : ℕ) (x : L) : (fr K L)^[j] x = x ^ Fintype.card K ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply',fr_apply,ih,← pow_mul,pow_succ]

theorem fr_period {p : K[X]} (hp : Irreducible p) {x : L} (hx : aeval x p = 0)
    (j : ℕ) : (fr K L)^[j] x = x ↔ p.natDegree ∣ j := by
  rw [fr_iterate, hp.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X,
    ← hp.dvd_iff_aeval_eq_zero hx]
  simp [sub_eq_zero]

theorem fr_mem {p : K[X]} (hp : Irreducible p) {x : L} (hx : aeval x p = 0)
    (j : ℕ) : (fr K L)^[j] x ∈ p.aroots L := by
  rw [mem_aroots]
  refine ⟨hp.ne_zero,?_⟩
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    change aeval ((FiniteField.frobeniusAlgEquivOfAlgebraic K L) _) p = _
    rw [aeval_algHom_apply, ih, map_zero]

theorem fr_early_injective {p : K[X]} (hp : Irreducible p) {x : L} (hx : aeval x p = 0)
    {i j : ℕ} (hi : i < p.natDegree) (hj : j < p.natDegree)
    (he : (fr K L)^[i] x = (fr K L)^[j] x) : i = j := by
  have key : ∀ a b : ℕ, a < b → b < p.natDegree →
      (fr K L)^[a] x ≠ (fr K L)^[b] x := by
    intro a b hab hb heq
    have he' : (fr K L)^[a] ((fr K L)^[b-a] x) = (fr K L)^[a] x := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hab.le, heq]
    have hdiv := (fr_period hp hx (b-a)).mp (((fr K L).injective.iterate a) he')
    have hl := Nat.le_of_dvd (by omega : 0 < b-a) hdiv
    omega
  rcases lt_trichotomy i j with h|h|h
  · exact (key i j h hj he).elim
  · exact h
  · exact (key j i h hi he.symm).elim

theorem prime_root_order (L : Type) [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [IsAlgClosed L] {p : K[X]} (hp : Irreducible p) :
    ∃ (x : L) (l : List L), (↑(x :: l) : Multiset L) = p.aroots L ∧
      (x :: l).Nodup ∧ (x :: l).map (fr K L) = l ++ [x] := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_aeval_eq_zero L p (degree_pos_of_irreducible hp).ne'
  let u : ℕ → L := fun j => (fr K L)^[j] x
  let w := (List.range p.natDegree).map u
  have hw : w.Nodup :=
    List.nodup_range.map_on fun _ hi _ hj => fr_early_injective hp hx
      (List.mem_range.mp hi) (List.mem_range.mp hj)
  have hr : (↑w : Multiset L) = p.aroots L := by
    apply Multiset.eq_of_le_of_card_le
    · rw [Multiset.le_iff_subset (Multiset.coe_nodup.mpr hw)]
      intro y hy
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp (show y ∈ w from hy)
      exact fr_mem hp hx j
    · simp [w,IsAlgClosed.card_aroots_eq_natDegree]
  obtain ⟨d,hd⟩ := Nat.exists_eq_succ_of_ne_zero hp.natDegree_pos.ne'
  let l := (List.range d).map (u ∘ Nat.succ)
  have hw' : w = x :: l := by
    unfold w
    rw [hd,List.range_succ_eq_map,List.map_cons,List.map_map]
    rfl
  have rot : w.map (fr K L) = l ++ [x] := by
    have hf : (fr K L) ∘ u = u ∘ Nat.succ := by
      funext j
      exact (Function.iterate_succ_apply' (fr K L) j x).symm
    have hend : u (Nat.succ d) = x := by
      rw [← hd]
      exact (fr_period hp hx _).mpr dvd_rfl
    unfold w
    rw [hd,List.range_succ,List.map_append,List.map_append,List.map_map,hf]
    change l ++ [fr K L (u d)] = _
    rw [show fr K L (u d) = u (Nat.succ d) from congrFun hf d, hend]
  rw [hw'] at hr hw rot
  exact ⟨x,l,hr,hw,rot⟩

section CharTwo
variable [CharP L 2]

/-- The signed permutation is represented additively in characteristic two. -/
structure SignOrder (p : K[X]) (l : List L) : Prop where
  roots : (↑l : Multiset L) = p.aroots L
  stable : (l.map (fr K L)).Perm l
  sign : fr K L (orient l) + orient l =
    (p.natDegree : L) + ((normalizedFactors p).card : L)

theorem prime_sign (L : Type) [Field L] [CharP L 2] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] {p : K[X]} (hp : Irreducible p) :
    ∃ l : List L, SignOrder p l := by
  obtain ⟨x,l,hr,hd,rot⟩ := prime_root_order L hp
  refine ⟨x :: l, hr, ?_, ?_⟩
  · rw [rot]
    exact List.perm_append_comm
  · have hdeg := congrArg Multiset.card hr
    rw [IsAlgClosed.card_aroots_eq_natDegree,Multiset.coe_card,List.length_cons] at hdeg
    rw [orient_map,rot,orient_rotation x l (List.nodup_cons.mp hd).1,← hdeg,
      normalizedFactors_irreducible hp,Multiset.card_singleton,Nat.cast_add,add_assoc,
      CharTwo.add_self_eq_zero,add_zero]

theorem sign_append {p q : K[X]} {l k : List L} (hp : p ≠ 0) (hq : q ≠ 0)
    (hl : SignOrder p l) (hk : SignOrder q k) : SignOrder (p*q) (l++k) := by
  constructor
  · rw [← Multiset.coe_add,hl.roots,hk.roots,aroots_mul (mul_ne_zero hp hq)]
  · rw [List.map_append]
    exact hl.stable.append hk.stable
  · have e₁ := hl.sign
    have e₂ := hk.sign
    rw [orient_map] at e₁ e₂
    rw [orient_map,List.map_append,orient,orient,pairs_append,pairs_append,
      crossTerms_perm entry hl.stable hk.stable,
      natDegree_mul hp hq,normalizedFactors_mul hp hq, Multiset.card_add,
      Nat.cast_add,Nat.cast_add,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero,
      add_add_add_comm]
    change orient _ + orient _ + (orient _ + orient _) = _
    rw [e₁,e₂,add_add_add_comm]

theorem sign_order (L : Type) [Field L] [CharP L 2] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] (p : K[X]) (hp : p ≠ 0) :
    ∃ l : List L, SignOrder p l := by
  induction p using induction_on_prime with
  | h₁ => exact (hp rfl).elim
  | h₂ p hu =>
    have h0 := natDegree_eq_zero_of_isUnit hu
    have hr : p.aroots L = 0 := Multiset.card_eq_zero.mp
      (IsAlgClosed.card_aroots_eq_natDegree.trans h0)
    refine ⟨[],by simp [hr],by simp,?_⟩
    simp [orient,pairs,h0,(associated_one_iff_isUnit.mpr hu).normalizedFactors_eq]
  | h₃ p q hpn hq ih =>
    obtain ⟨l,hl⟩ := prime_sign L hq.irreducible
    obtain ⟨k,hk⟩ := ih hpn
    exact ⟨_,sign_append hq.ne_zero hpn hl hk⟩

/-- For a separable polynomial the orbit calculation is compatible with
Berlekamp's root expression on a genuine duplicate-free root list. -/
theorem sign_order_separable (L : Type) [Field L] [CharP L 2] [Algebra K L]
    [Algebra.IsAlgebraic K L] [IsAlgClosed L] {p : K[X]} (hp : p.Separable) :
    ∃ l : List L, SignOrder p l ∧ l.Nodup ∧ (orient l)^2 + orient l = berlekamp l := by
  obtain ⟨l,hl⟩ := sign_order L p hp.squarefree.ne_zero
  have hd : l.Nodup := by
    rw [← Multiset.coe_nodup,hl.roots,aroots_def]
    exact nodup_roots hp.map
  exact ⟨l,hl,hd,orient_as l hd⟩

end CharTwo
end CP20.Roots
