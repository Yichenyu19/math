import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# A point bound from polynomial separators

Suppose each point in a finite set can be distinguished from all the
others by a polynomial of total degree at most d. In m variables the
number of such points is at most 2^(m+2d), by the monomial count.
The field need not be finite.
-/
noncomputable section
open scoped Classical
open MvPolynomial
namespace CP20.Separation
variable {K ι α : Type} [Field K] [Fintype ι] [Fintype α]

def powers (ι : Type) [Fintype ι] (d : ℕ) : Finset (ι →₀ ℕ) :=
  (Finset.range (d+1)).biUnion fun n => Finset.univ.finsuppAntidiag n

theorem support_subset {f : MvPolynomial ι K} {d : ℕ} (hf : f.totalDegree ≤ d) :
    f.support ⊆ powers ι d := by
  intro u hu
  exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr
    (Nat.lt_succ_of_le ((le_totalDegree hu).trans hf)),
    Finset.mem_finsuppAntidiag'.mpr ⟨rfl,Finset.subset_univ _⟩⟩

theorem powers_bound (ι : Type) [Fintype ι] (d : ℕ) :
    (powers ι d).card ≤ 2^(Fintype.card ι+2*d) := by
  refine Finset.card_biUnion_le.trans ?_
  have h : ∀ n ∈ Finset.range (d+1), ((Finset.univ : Finset ι).finsuppAntidiag n).card ≤
      2^(Fintype.card ι+d) := by
    intro n hn
    have := Finset.mem_range.mp hn
    rw [Finset.card_finsuppAntidiag_nat_eq_choose,Finset.card_univ]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine (Finset.sum_le_card_nsmul _ _ _ h).trans ?_
  rw [Finset.card_range,smul_eq_mul,show Fintype.card ι+2*d=d+(Fintype.card ι+d) by omega,pow_add _ d]
  exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n:=d))

theorem eval_full {f : MvPolynomial ι K} {d : ℕ} (hf : f.totalDegree ≤ d) (x : ι → K) :
    eval x f = ∑ u : ↥(powers ι d), f.coeff u.val * ∏ i ∈ u.val.support, x i ^ u.val i := by
  rw [eval_eq,Finset.sum_coe_sort (powers ι d)
    (fun u => f.coeff u * ∏ i ∈ u.support, x i ^ u i)]
  exact Finset.sum_subset (support_subset hf) fun u _ hu => by
    rw [notMem_support_iff.mp hu,zero_mul]

theorem separator_bound (x : α → ι → K) (f : α → MvPolynomial ι K) {d : ℕ}
    (hd : ∀ a, (f a).totalDegree ≤ d) (hn : ∀ a, eval (x a) (f a) ≠ 0)
    (hz : ∀ a b, a ≠ b → eval (x b) (f a) = 0) :
    Fintype.card α ≤ 2^(Fintype.card ι+2*d) := by
  let c := fun a (u : ↥(powers ι d)) => (f a).coeff u.val
  have hi : LinearIndependent K c := by
    rw [Fintype.linearIndependent_iff]
    intro g hg a
    have he : ∑ b, g b * eval (x a) (f b) = 0 := by
      simp_rw [fun b => eval_full (hd b) (x a),Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun u _ => ?_
      simp_rw [← mul_assoc,← Finset.sum_mul]
      have h := congrFun hg u
      simp only [c,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h
      rw [h,zero_mul]
    rw [Finset.sum_eq_single a (fun b _ h => by rw [hz b a h,mul_zero])
      (fun h => False.elim (h (Finset.mem_univ a)))] at he
    exact (mul_eq_zero.mp he).resolve_right (hn a)
  have h := hi.fintype_card_le_finrank
  rw [Module.finrank_pi,Fintype.card_coe] at h
  exact h.trans (powers_bound ι d)

end CP20.Separation
