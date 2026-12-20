import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! 原问题的截断多项式环。变量编号 0、1、2 分别对应 y₁、y₂、y₃。 -/
noncomputable section
namespace Cohn
open MvPolynomial

variable (k : Type*) [Field k] (p : ℕ)

def truncIdeal : Ideal (MvPolynomial (Fin 3) k) :=
  Ideal.span (Set.range fun i : Fin 3 ↦ (X i : MvPolynomial (Fin 3) k) ^ p)

abbrev Trunc := MvPolynomial (Fin 3) k ⧸ truncIdeal k p

def y (i : Fin 3) : Trunc k p := Ideal.Quotient.mk (truncIdeal k p) (X i)

def scalar : k →+* Trunc k p := (Ideal.Quotient.mk (truncIdeal k p)).comp C

def weights (i : ℕ) : Trunc k p := scalar k p (((i + 1 : ℕ) : k)⁻¹)

lemma y_pow (i : Fin 3) : y k p i ^ p = 0 := by
  unfold y
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

lemma p_zero [CharP k p] : (p : Trunc k p) = 0 := by
  rw [← map_natCast (scalar k p) p, CharP.cast_eq_zero k p, map_zero]

lemma weights_spec [CharP k p] (i : ℕ) (hi : i + 1 < p) :
    weights k p i * ((i + 1 : ℕ) : Trunc k p) = 1 := by
  have hn : ((i + 1 : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) hi
  unfold weights
  rw [← map_natCast (scalar k p) (i + 1), ← map_mul, inv_mul_cancel₀ hn, map_one]

private lemma ideal_as_monomials :
    truncIdeal k p = Ideal.span
      ((fun s ↦ monomial s (1 : k)) '' (Set.range fun i : Fin 3 ↦ Finsupp.single i p)) := by
  unfold truncIdeal
  congr 1
  ext z
  simp [Set.mem_image, Set.mem_range, X_pow_eq_monomial]

lemma monomial_survives (hp : 2 ≤ p) :
    y k p 1 ^ (p - 1) * y k p 0 * y k p 2 ^ (p - 1) ≠ 0 := by
  classical
  unfold y
  rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, Ne, Ideal.Quotient.eq_zero_iff_mem,
    ideal_as_monomials, X_pow_eq_monomial, X_pow_eq_monomial,
    show (X 0 : MvPolynomial (Fin 3) k) = monomial (Finsupp.single 0 1) (1 : k)
      from by simpa using (X_pow_eq_monomial (R := k) (n := (0 : Fin 3)) (e := 1)),
    monomial_mul, monomial_mul, one_mul, one_mul, mem_ideal_span_monomial_image]
  intro h
  let d := Finsupp.single (1 : Fin 3) (p - 1) + Finsupp.single 0 1 + Finsupp.single 2 (p - 1)
  obtain ⟨s, ⟨i, rfl⟩, hs⟩ := h d (by simp [support_monomial, d])
  have hle := hs i
  rw [Finsupp.single_eq_same] at hle
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> simp [d] at hle <;> omega

end Cohn

