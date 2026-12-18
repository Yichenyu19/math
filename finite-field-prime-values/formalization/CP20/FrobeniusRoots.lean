import CP20.ResidualPairs

/-!
# Multiplicity and cardinality for the Frobenius-expanded residual pencil
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Monodromy
variable {E : Type} [Field E] {P : E[X]} {n p : ℕ}

theorem expanded_roots [ExpChar E p] [IsAlgClosed E] (hP : P.Separable) :
    Fintype.card (Letters (expand E (p^n) P)) = P.natDegree := by
  rw [Fintype.card_coe,roots_expand_pow,Multiset.toFinset_nsmul _ _
    (pow_ne_zero _ (expChar_ne_zero E p)),Multiset.toFinset_card_of_nodup,
    Multiset.card_map,IsAlgClosed.card_roots_eq_natDegree]
  exact (nodup_roots hP).map (iterateFrobeniusEquiv E p n).symm.injective

theorem expanded_mult [ExpChar E p] (hP : P.Separable)
    {z : E} (hz : (expand E (p^n) P).IsRoot z) :
    rootMultiplicity z (expand E (p^n) P) = p^n := by
  have hz' : P.IsRoot (z^(p^n)) := by
    rwa [IsRoot,expand_eq_comp_X_pow,eval_comp,eval_pow,eval_X] at hz
  have ho := (rootMultiplicity_pos hP.ne_zero).mpr hz'
  have hl := rootMultiplicity_le_one_of_separable hP (z^(p^n))
  rw [rootMultiplicity_expand_pow,show rootMultiplicity (z^(p^n)) P = 1 from by omega,mul_one]

def artin (E : Type) [Field E] : E[X] := X^2-X

theorem artin_degree : (artin E).natDegree = 2 := by
  rw [artin,natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow,natDegree_X]
  decide

theorem artin_separable [CharP E 2] [IsAlgClosed E] (hP : P.Separable) :
    (P.comp (artin E)).Separable := by
  have hd : derivative (artin E) = -1 := by
    rw [artin,Polynomial.derivative_sub,derivative_X_pow,derivative_X,CharP.cast_eq_zero E 2,
      map_zero,zero_mul,zero_sub]
  rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed E E] at hP ⊢
  intro z
  rw [coe_aeval_eq_eval,eval_comp,derivative_comp,hd,eval_mul,eval_neg,eval_one,eval_comp]
  have he := hP ((artin E).eval z)
  rw [coe_aeval_eq_eval] at he
  exact he.imp_right (mul_ne_zero (neg_ne_zero.mpr one_ne_zero))

theorem artin_expand [CharP E 2] :
    P.comp (artin E ^ (2^n)) = expand E (2^n) (P.comp (artin E)) := by
  rw [expand_eq_comp_X_pow,comp_assoc,artin,sub_comp,pow_comp,X_comp,sub_pow_char_pow]
  rw [← pow_mul,← pow_mul,mul_comm]

theorem artin_sizes [CharP E 2] [IsAlgClosed E] (hP : P.Separable) :
    Fintype.card (Letters (P.comp (artin E ^ (2^n)))) = 2*P.natDegree ∧
    ∀ z, (P.comp (artin E ^ (2^n))).IsRoot z →
      rootMultiplicity z (P.comp (artin E ^ (2^n))) = 2^n := by
  rw [artin_expand]
  refine ⟨?_,fun _ h => expanded_mult (artin_separable hP) h⟩
  rw [expanded_roots (artin_separable hP),natDegree_comp,artin_degree,mul_comm]

end CP20.Monodromy
