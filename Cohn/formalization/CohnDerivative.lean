import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Lie.OfAssociative

/-! 特征 p 下的非交换导数恒等式。变量与所有系数交换。 -/

noncomputable section
namespace Cohn
open Polynomial

variable {B : Type*} [Ring B]

def adIter (x y : B) : ℕ → B
  | 0 => y
  | n + 1 => x * adIter x y n - adIter x y n * x

private def left (x : B) : AddMonoid.End B := AddMonoidHom.mulLeft x
private def right (x : B) : AddMonoid.End B := AddMonoidHom.mulRight x

private lemma endChar (p : ℕ) [CharP B p] : CharP (AddMonoid.End B) p := by
  have castApp (n : ℕ) (x : B) : (n : AddMonoid.End B) x = (n : B) * x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, Nat.cast_succ, add_mul, one_mul]
      change (n : AddMonoid.End B) x + x = _
      rw [ih]
  constructor
  intro n
  rw [← CharP.cast_eq_zero_iff B p n]
  constructor
  · intro h
    simpa only [castApp, mul_one, AddMonoidHom.zero_apply] using
      DFunLike.congr_fun h (1 : B)
  · intro h
    apply DFunLike.ext; intro x
    rw [castApp, h, zero_mul]
    rfl

private lemma left_pow (x : B) (n : ℕ) : left x ^ n = left (x ^ n) := by
  induction n with
  | zero => apply DFunLike.ext; intro z; rw [pow_zero, pow_zero]; exact (one_mul z).symm
  | succ n ih =>
    rw [pow_succ, pow_succ, ih]
    apply DFunLike.ext; intro z
    exact (mul_assoc (x ^ n) x z).symm

private lemma right_pow (x : B) (n : ℕ) : right x ^ n = right (x ^ n) := by
  induction n with
  | zero => apply DFunLike.ext; intro z; rw [pow_zero, pow_zero]; exact (mul_one z).symm
  | succ n ih =>
    rw [pow_succ, pow_succ' x, ih]
    apply DFunLike.ext; intro z
    exact mul_assoc z x (x ^ n)

private lemma iter_eq (x y : B) (n : ℕ) :
    adIter x y n = ((left x - right x) ^ n) y := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [adIter, ih, pow_succ']; rfl

theorem ad_prime (x y : B) (p : ℕ) [Fact p.Prime] [CharP B p] :
    adIter x y p = x ^ p * y - y * x ^ p := by
  letI := endChar (B := B) p
  have h : Commute (left x) (right x) := by
    show left x * right x = right x * left x
    apply DFunLike.ext; intro z
    exact (mul_assoc x z x).symm
  rw [iter_eq, sub_pow_char_of_commute p h, left_pow, right_pow]
  rfl

private def diff : AddMonoid.End B[X] := derivative.toAddMonoidHom

private lemma comm_diff (x : B[X]) :
    left x * (-diff) - (-diff) * left x = left (derivative x) := by
  apply DFunLike.ext; intro z
  change x * (-derivative z) - (-derivative (x * z)) = derivative x * z
  rw [derivative_mul, mul_neg, sub_neg_eq_add, add_comm, add_neg_cancel_right]

private lemma iter_diff (x : B[X]) (n : ℕ) :
    adIter (left x) (-diff) (n + 1) = left (adIter x (derivative x) n) := by
  induction n with
  | zero => exact comm_diff x
  | succ n ih =>
    rw [adIter, ih, adIter]
    apply DFunLike.ext; intro z
    let u := adIter x (derivative x) n
    change x * (u * z) - u * (x * z) = (x * u - u * x) * z
    rw [sub_mul, mul_assoc, mul_assoc]

theorem derivative_prime (x : B[X]) (p : ℕ) [hp : Fact p.Prime] [CharP B p] :
    derivative (x ^ p) = adIter x (derivative x) (p - 1) := by
  letI := endChar (B := B[X]) p
  have h := iter_diff x (p - 1)
  rw [Nat.sub_add_cancel hp.out.pos, ad_prime, left_pow, comm_diff] at h
  have he : derivative (x ^ p) * 1 = adIter x (derivative x) (p - 1) * 1 :=
    DFunLike.congr_fun h 1
  simpa only [mul_one] using he

end Cohn

