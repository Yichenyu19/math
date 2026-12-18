import CP20.ResidueMap

/-!
# The restricted monic Möbius coefficient in a quadratic family

For a squarefree divisor M, squaring is injective modulo M.  The
residue theorem thus counts exactly the solutions to M | Y² + c² X.
Non-squarefree M need no estimate since their Möbius weight is zero.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Divisor
variable {K : Type} [Field K] [Fintype K]

def muRestricted (S : K[X]) (j : ℕ) : ℤ :=
  ∑ M ∈ monics K j with IsCoprime S M, mobius M

theorem muRestricted_one (K : Type) [Field K] [Fintype K] (j : ℕ) :
    muRestricted (1:K[X]) j = muSum K j := by
  simp [muRestricted,muSum,isCoprime_one_left]

end CP20.Divisor

namespace CP20.Quadratic
open Divisor Classes
variable {K : Type} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
theorem value_congr {Y Z M : K[X]} (h : M ∣ Y-Z) (c : K) :
    M ∣ value Y c - value Z c := by
  rw [value,value,add_sub_add_right_eq_sub,sq_sub_sq]
  exact dvd_mul_of_dvd_right h _

omit [Fintype K] in
theorem value_congr_iff {M : K[X]} (hm : Squarefree M) (c : K) (Y Z : K[X]) :
    M ∣ value Y c - value Z c ↔ M ∣ Y-Z := by
  rw [value,value,add_sub_add_right_eq_sub,CharTwo.sub_eq_add,CharTwo.sub_eq_add,
    ← CharTwo.add_sq,hm.dvd_pow_iff_dvd (show 2 ≠ (0:ℕ) by decide)]

omit [CharP K 2] in
theorem coprime_in_class {S F Y : K[X]} {D : ℕ} (hs : S ≠ 0) {c : K}
    (ha : IsCoprime S (value F c)) (hy : Y ∈ progression F S D) :
    IsCoprime S (value Y c) :=
  coprime_congr (value_congr ((mem_class_iff hs).mp hy).1 c) ha

theorem value_card {F S M : K[X]} {D : ℕ} (hS : S.Monic) (hM : M.Monic)
    (hsq : Squarefree M) (hc : IsCoprime S M) (hd : M.natDegree ≤ D) (c : K) :
    ((progression F S D).filter (fun Y => M ∣ normalize (value Y c))).card =
      Fintype.card K ^ (D-M.natDegree) := by
  have h := residue_card (F:=F) hS hM hc hd (fun Y => value Y c)
    (value_congr_iff hsq c) 0
  simp_rw [sub_zero] at h
  simpa using h

theorem B_class {F S : K[X]} {D j : ℕ} (hs : S.Monic)
    {c : K} (hc : c ≠ 0) (ha : IsCoprime S (value F c)) (hj : j ≤ D) :
    ∑ Y ∈ progression F S D, B (normalize (value Y c)) j =
      (Fintype.card K:ℤ)^(D-j) * muRestricted S j := by
  simp_rw [fun Y => B_monic_filter (monic_normalize (value_squarefree Y hc).ne_zero) j]
  rw [Finset.sum_comm,muRestricted,Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  obtain ⟨hm,hd⟩ := mem_monics.mp hM
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  by_cases hsm : IsCoprime S M
  · rw [ite_eq_left hsm]
    by_cases hq : Squarefree M
    · rw [value_card hs hm hq hsm (by omega),hd,Nat.cast_pow]
    · rw [mobius_of_not_squarefree hq,mul_zero,mul_zero]
  · have he : ((progression F S D).filter fun Y => M ∣ normalize (value Y c)) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro Y hY hdiv
      exact hsm ((coprime_in_class hs.ne_zero ha hY).of_isCoprime_of_dvd_right
        ((normalize_associated _).dvd_iff_dvd_right.mp hdiv))
    rw [he]; simp [hsm]

theorem B_class_zero {F : K[X]} {D j : ℕ} {c : K} (hc : c ≠ 0) (hj : j ≤ D)
    (hlo : 2 ≤ j) :
    ∑ Y ∈ progression F 1 D, B (normalize (value Y c)) j = 0 := by
  rw [B_class monic_one hc isCoprime_one_left hj,muRestricted_one,complete_cancellation K hlo,mul_zero]

end CP20.Quadratic
