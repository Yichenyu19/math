import CP20.SquareDescent

/-!
# Repeated roots and good places for a general tuple

At any repeated prime of a product, exactly one factor is divisible,
it is separable in the outer variable and its outer derivative is a
unit modulo the prime. The same is therefore true of the derivative
of the product.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Fixed
open Classes Divisor Separation
variable {K ι : Type} [Field K] [Fintype ι] {p : ℕ} [Fact p.Prime] [CharP K p]
variable {Q : ι → K[X][X]} {r : ∀ i, Core p (Q i)} {S Y P : K[X]}

theorem Good.regular_factor (h : Good r S) {i : ι} (hd : 0 < (Q i).natDegree)
    (ha : IsCoprime S ((∏ i, Q i).eval Y)) (hp : Irreducible P)
    (hh : P^2 ∣ (Q i).eval Y) : IsCoprime P ((derivative (Q i)).eval Y) := by
  have hp' : P ∣ (Q i).eval Y := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hh
  have he : p^(r i).height = 1 := by
    by_contra hne
    exact hp.not_isUnit (h.simple ha hne P (by rwa [← pow_two]))
  have hz : (r i).base = Q i := by simpa only [he,expand_one] using (r i).expand_eq
  have hc : Covers S ((Q i).resultant (derivative (Q i))) := by
    intro L hl hdv
    apply h.2.2 i L hl
    rw [Core.bad,hz]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdv _) _
  exact (coprime_eval hd hc (adm_each ha i)).of_isCoprime_of_dvd_left hp'

theorem Good.regular_prime (h : Good r S) (hd : ∀ i, 0 < (Q i).natDegree)
    (ha : IsCoprime S ((∏ i, Q i).eval Y)) (hp : Irreducible P)
    (hh : P^2 ∣ (∏ i, Q i).eval Y) :
    IsCoprime P ((derivative (∏ i, Q i)).eval Y * S) := by
  have hp' : P ∣ (∏ i, Q i).eval Y := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hh
  refine IsCoprime.mul_right ?_ (ha.symm.of_isCoprime_of_dvd_left hp')
  rw [eval_prod] at hp'
  obtain ⟨i,hi,he⟩ := (hp.prime.dvd_finsetProd_iff _).mp hp'
  let R := ∏ j ∈ Finset.univ.erase i, Q j
  have hr : IsCoprime P (R.eval Y) := by
    unfold R
    rw [eval_prod]
    exact IsCoprime.prod_right fun j hj =>
      (h.pairwise hd ha (Finset.mem_erase.mp hj).1.symm).of_isCoprime_of_dvd_left he
  have hf : ∏ i, Q i = Q i * R := (Finset.mul_prod_erase _ _ hi).symm
  rw [hf,eval_mul] at hh
  have hc := h.regular_factor (hd i) ha hp (hr.pow_left.dvd_of_dvd_mul_right hh)
  rw [hf,derivative_mul,eval_add,eval_mul,eval_mul]
  exact coprime_congr (by rw [add_sub_cancel_left];exact dvd_mul_of_dvd_left he _) (hc.mul_right hr)

theorem Good.smooth_square (h : Good r S) (hd : ∀ i, 0 < (Q i).natDegree)
    (ha : IsCoprime S ((∏ i, Q i).eval Y)) {H : ℕ}
    (hsq : HasSquare ((∏ i, Q i).eval Y) H) :
    SmoothSquare (∏ i, Q i) S H Y := by
  obtain ⟨M,hm,hH,hw⟩ := hsq
  refine ⟨M,hm,hH,hw,coprime_at_primes hm.ne_zero ?_⟩
  intro L hl
  obtain ⟨hi,_,hl'⟩ := (mem_primes hm.ne_zero).mp hl
  exact h.regular_prime hd ha hi ((pow_dvd_pow_of_dvd hl' 2).trans hw)

end CP20.Fixed
