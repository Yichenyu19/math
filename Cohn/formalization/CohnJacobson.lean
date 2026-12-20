import CohnDerivative

/-! 用递归李字和有限和定义 Jacobson 元，固定左伴随的符号约定。 -/
noncomputable section
namespace Cohn
open Polynomial

section Words

variable {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
  [LieRing M] [LieAlgebra K M]

def word (a b : L) : ℕ → ℕ → L
  | 0, 0 => a
  | 0, _ + 1 => 0
  | n + 1, 0 => ⁅b, word a b n 0⁆
  | n + 1, i + 1 => ⁅a, word a b n i⁆ + ⁅b, word a b n (i + 1)⁆

def jac (w : ℕ → K) (p : ℕ) (a b : L) : L :=
  ∑ i ∈ Finset.range (p - 1), w i • word a b (p - 1) i

lemma map_word (f : L →ₗ⁅K⁆ M) (a b : L) (n i : ℕ) :
    f (word a b n i) = word (f a) (f b) n i := by
  induction n generalizing i with
  | zero => cases i <;> simp [word]
  | succ n ih => cases i <;> simp only [word, LieHom.map_add, LieHom.map_lie, ih]

lemma map_jac (f : L →ₗ⁅K⁆ M) (w : ℕ → K) (p : ℕ) (a b : L) :
    f (jac w p a b) = jac w p (f a) (f b) := by
  unfold jac
  change f.toLinearMap _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change f (w i • _) = _
    rw [LieHom.map_smul, map_word]

end Words

section Expansion

variable {B : Type*} [Ring B]

def pencil (a b : B) : B[X] := C a * X + C b

private lemma coeff_ad (a b : B) (n i : ℕ) :
    (adIter (pencil a b) (C a) n).coeff i = word a b n i := by
  induction n generalizing i with
  | zero => cases i <;> simp [adIter, word, coeff_C]
  | succ n ih =>
    rw [adIter]
    generalize hu : adIter (pencil a b) (C a) n = u at *
    cases i <;>
      simp only [pencil, add_mul, mul_add, mul_assoc (C a) X u, ← mul_assoc u (C a) X,
        coeff_add, coeff_sub, coeff_C_mul, coeff_mul_X, coeff_X_mul, coeff_mul_C,
        coeff_X_mul_zero, coeff_mul_X_zero, ih, word, LieRing.of_associative_ring_bracket,
        sub_self, mul_zero, zero_add, add_sub_add_comm]

lemma word_as_coeff (a b : B) (p : ℕ) [Fact p.Prime] [CharP B p] (i : ℕ) :
    word a b (p - 1) i = (i + 1) • ((pencil a b) ^ p).coeff (i + 1) := by
  have hd : derivative (pencil a b) = C a := by simp [pencil, derivative_mul]
  have he := derivative_prime (pencil a b) p
  rw [hd] at he
  rw [← coeff_ad, ← he, coeff_derivative, nsmul_eq_mul, ← Nat.cast_succ,
    (Nat.cast_commute (i + 1) _).eq]

private lemma deg_pencil (a b : B) : (pencil a b).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans (by simpa using (natDegree_X_le (R := B)))
  · simp

private lemma sum_coeff (a b : B) (p : ℕ) :
    (∑ i ∈ Finset.range (p + 1), ((pencil a b) ^ p).coeff i) = (a + b) ^ p := by
  let f := eval₂RingHom' (RingHom.id B) (1 : B) (fun z ↦ Commute.one_right _)
  have hd : (pencil a b ^ p).natDegree < p + 1 := by
    refine Nat.lt_succ_of_le (natDegree_pow_le.trans ?_)
    simpa using Nat.mul_le_mul_left p (deg_pencil a b)
  have he := congrArg f (as_sum_range_C_mul_X_pow' _ hd)
  rw [map_pow] at he
  simpa only [f, eval₂RingHom'_apply, eval₂_id, eval_finset_sum, eval_mul_X_pow,
    pencil, eval_add, eval_mul_X, eval_C, one_pow, mul_one] using he.symm

lemma jac_expansion {K : Type*} [CommRing K] [Algebra K B] (a b : B)
    (p : ℕ) [hp : Fact p.Prime] [CharP B p] (w : ℕ → K)
    (hw : ∀ i, i + 1 < p → w i * ((i + 1 : ℕ) : K) = 1) :
    jac w p a b + b ^ p + a ^ p = (a + b) ^ p := by
  let P := pencil a b ^ p
  have h0 : P.coeff 0 = b ^ p := by
    dsimp only [P]
    rw [← constantCoeff_apply, map_pow, constantCoeff_apply]
    simp [pencil]
  have ht : P.coeff p = a ^ p := by
    simpa [pencil, coeff_C] using coeff_pow_of_natDegree_le (m := p) (deg_pencil a b)
  have hs : jac w p a b = ∑ i ∈ Finset.range (p - 1), P.coeff (i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [word_as_coeff, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      hw i (by omega), one_smul]
  rw [hs, ← h0, ← ht, ← sum_coeff, Finset.sum_range_succ]
  have hmid := Finset.sum_range_succ' P.coeff (p - 1)
  rw [Nat.sub_add_cancel hp.out.pos] at hmid
  exact congrArg (· + P.coeff p) hmid.symm

end Expansion
end Cohn

