import CP20.FrobeniusRoots

/-!
# Section 6: the true Gauss residue equation of the two-centre middle disc

This concerns the polynomial after reduction. It makes no claim that
a particular analytic cover reduces to it or that a fibre functor
transports its automorphisms.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Monodromy
variable {K E : Type} [Field K] [Field E] [Algebra K E] {m t n : ℕ}
variable {a : K}

theorem pencil_degree (ht : 0 < t) (hm : t ≤ m) (ha : a ≠ 0) (x : Fin t → E) :
    (pencil (C a*X^m) x).natDegree = m := by
  have hl : (parameters x).natDegree < t := by
    by_cases h : parameters x = 0
    · simpa [h] using ht
    have hd := parameters_short x
    rw [degree_eq_natDegree h] at hd
    exact Nat.cast_lt.mp hd
  rw [pencil,natDegree_add_eq_left_of_natDegree_lt,natDegree_map,natDegree_C_mul_X_pow m a ha]
  rw [natDegree_map,natDegree_C_mul_X_pow m a ha]
  exact hl.trans_le hm

def middle (a : K) (m n : ℕ) (x : Fin t → E) : E[X] :=
  (pencil (C a*X^m) x).comp ((artin E)^(2^n))

theorem middle_eq (x : Fin t → E) :
    middle a m n x = C (algebraMap K E a) * (artin E) ^ (2^n * m) +
      ∑ j, C (x j) * (artin E) ^ (2^n * j.val) := by
  simp only [middle,pencil,parameters,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X,add_comp,C_mul_comp,pow_comp,X_comp,sum_comp,pow_mul]

theorem middle_root (x : Fin t → E) (z : E) :
    (middle a m n x).IsRoot z ↔
      (pencil (C a*X^m) x).IsRoot (aeval z ((artin K)^(2^n))) := by
  simp only [middle,IsRoot,eval_comp,eval_pow,artin,eval_sub,eval_X,
    _root_.map_pow,aeval_sub,aeval_X]

def separate (z w : E) : Prop := z^2-z ≠ w^2-w

theorem distinct_artin_nodes [CharP E 2] {z w : E} (h : separate z w) :
    aeval z ((artin K)^(2^n)) ≠ aeval w ((artin K)^(2^n)) := by
  simp only [artin,_root_.map_pow,aeval_sub,aeval_X]
  exact (iterateFrobenius E 2 n).injective.ne h

theorem middle_residue [CharP E 2] [IsAlgClosed E] (ht : 2 ≤ t) (hm : t ≤ m)
    (ha : a ≠ 0) {x : Fin t → E} (hx : IsTranscendenceBasis K x) :
    let F := middle a m n x
    Fintype.card (Letters F) = 2*m ∧
    (∀ z, F.IsRoot z → rootMultiplicity z F = 2^n) ∧
    ∀ z w z' w', F.IsRoot z → F.IsRoot w → F.IsRoot z' → F.IsRoot w' →
      separate z w → separate z' w' →
      ∃ σ : E ≃ₐ[K] E, (∀ i, σ (x i) = x i) ∧ σ z = z' ∧ σ w = w' := by
  have hP := pencil_separable (H:=C a*X^m) ht hx
  obtain ⟨hc,hu⟩ := artin_sizes (n:=n) hP
  rw [pencil_degree (by omega) hm ha] at hc
  refine ⟨hc,hu,fun z w z' w' hz hw hz' hw' h h' => ?_⟩
  exact residual_pair ht hx (distinct_artin_nodes h) (distinct_artin_nodes h')
    ((middle_root x z).mp hz) ((middle_root x w).mp hw)
    ((middle_root x z').mp hz') ((middle_root x w').mp hw')

theorem paper_middle [CharP K 2] (hm : 9 ≤ m) (ha : a ≠ 0) :
    let x := coordinate K (m-7)
    let F := middle a m n x
    Fintype.card (Letters F) = 2*m ∧
    (∀ z, F.IsRoot z → rootMultiplicity z F = 2^n) ∧
    ∀ z w z' w', F.IsRoot z → F.IsRoot w → F.IsRoot z' → F.IsRoot w' →
      separate z w → separate z' w' →
      ∃ σ : Ambient K (m-7) ≃ₐ[K] Ambient K (m-7),
        (∀ i, σ (x i) = x i) ∧ σ z = z' ∧ σ w = w' :=
  middle_residue (by omega) (by omega) ha (coordinate_basis K (m-7))

end CP20.Monodromy
