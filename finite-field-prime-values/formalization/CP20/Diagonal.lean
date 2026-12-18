import CP20.Reciprocal

/-!
# The diagonal terms are independent of the linear coefficient

Write m=2n-1. In a product of factors A_z + b_z X^m, with A_z even,
the first-order term has odd support. At weight 2m the only extra
contribution is the elementary symmetric function of degree two of the
b_z. When d=m and d≡1 mod 4, all b_z are equal and binom(d,2)=0
in the field. This is a finite polynomial identity, not an asymptotic.
-/

noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Roots
variable {L : Type} [Field L] [CharP L 2]

theorem odd_coeff_zero {P : L[X]} (hp : derivative P = 0) {i : ℕ} (hi : Odd i) :
    P.coeff i = 0 := by
  obtain ⟨k,rfl⟩ := hi
  have h := coeff_derivative P (2*k)
  rw [hp,coeff_zero,Nat.cast_mul,Nat.cast_ofNat,show (2:L) = 0 from CharTwo.two_eq_zero,zero_mul,zero_add,mul_one] at h
  exact h.symm

omit [CharP L 2] in
/-- Expanding only through order 2 in the perturbation X^m. -/
theorem perturbation (A : L → L[X]) (b : L → L) (m : ℕ) (hm : 0 < m)
    (hA : ∀ z, derivative (A z) = 0) (h1 : ∀ z, (A z).eval 0 = 1) (Z : List L) :
    ∃ D T : L[X],
      (Z.map fun z => A z + X^m * C (b z)).prod =
        (Z.map A).prod + X^m * D + X^(2*m) * T ∧
      derivative D = 0 ∧
      (∀ a : L, (∀ z ∈ Z, b z = a) →
        D.eval 0 = (Z.length : L)*a ∧ T.eval 0 = ((Z.length.choose 2 : ℕ) : L)*a^2) := by
  have hbase (Y : List L) : derivative (Y.map A).prod = 0 ∧ ((Y.map A).prod).eval 0 = 1 := by
    induction Y with
    | nil => simp
    | cons z Y ih => simp [derivative_mul,hA,h1,ih.1,ih.2]
  induction Z with
  | nil => exact ⟨0,0,by simp⟩
  | cons z Z ih =>
    obtain ⟨D,T,he,hd,hv⟩ := ih
    refine ⟨A z * D + C (b z) * (Z.map A).prod,
      A z * T + C (b z) * D + X^m * C (b z) * T, ?_, ?_, ?_⟩
    · rw [List.map_cons,List.prod_cons,he,List.map_cons,List.prod_cons,two_mul,pow_add]
      ring
    · simp [derivative_mul, hA, hd, (hbase Z).1]
    · intro a ha
      have hz : b z = a := ha z (by simp)
      obtain ⟨hd0,ht0⟩ := hv a (fun y hy => ha y (by simp [hy]))
      simp only [eval_add,eval_mul,eval_C,eval_pow,eval_X,h1,hz,hd0,ht0,(hbase Z).2,
        zero_pow hm.ne',List.length_cons, Nat.choose_succ_succ,Nat.choose_one_right,
        Nat.cast_add,Nat.cast_one]
      constructor <;> ring

theorem choose_two_vanish {d : ℕ} (hd : d % 4 = 1) : ((d.choose 2 : ℕ) : L) = 0 := by
  rw [CharP.cast_eq_zero_iff L 2,Nat.choose_two_right]
  obtain ⟨k,hk⟩ : ∃ k : ℕ, d-1 = 2 * (2*k) := ⟨d/4, by omega⟩
  rw [hk,← mul_assoc,mul_comm d 2,mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
  exact dvd_mul_of_dvd_right (dvd_mul_right 2 k) d

theorem perturbation_coeff {m d : ℕ} (hm : Odd m) (hd : d % 4 = 1)
    (h : d ≤ m) (A : L → L[X]) (b : L → L)
    (hA : ∀ z, derivative (A z) = 0) (h1 : ∀ z, (A z).eval 0 = 1)
    (Z : List L) (hz : Z.length = d)
    (hb : d = m → ∃ a, ∀ z ∈ Z, b z = a) :
    (Z.map fun z => A z + X^m * C (b z)).prod.coeff (2*d) =
      (Z.map A).prod.coeff (2*d) := by
  have hmod := Nat.odd_iff.mp hm
  obtain ⟨D,T,he,hd0,hv⟩ := perturbation A b m (by omega) hA h1 Z
  have hD : (X^m * D).coeff (2*d) = 0 := by
    rw [coeff_X_pow_mul']
    split
    · exact odd_coeff_zero hd0 (by rw [Nat.odd_iff]; omega)
    · rfl
  have hT : (X^(2*m) * T).coeff (2*d) = 0 := by
    rw [coeff_X_pow_mul']
    split
    · have heq : d = m := by omega
      obtain ⟨a,ha⟩ := hb heq
      rw [heq,Nat.sub_self,coeff_zero_eq_eval_zero,(hv a ha).2,hz,choose_two_vanish hd,zero_mul]
    · rfl
  rw [he,coeff_add,coeff_add,hD,hT,add_zero,add_zero]

/-- This expression depends on F and d, but not on c. -/
def diagonalTerm (F : L[X]) (d : ℕ) : L :=
  ((unity L d).map (evenPart F)).prod.coeff (2*d)

theorem diagonal [IsAlgClosed L] {F : L[X]} (hn : 0 < F.natDegree)
    {c : L} (hc : c ≠ 0) {l : List L} (hl : (↑l : Multiset L) = (value F c).roots)
    {d : ℕ} (hd : d % 4 = 1) (h : d ≤ 2*F.natDegree-1) :
    pairs (fun x y => x^d * y^d) l = diagonalTerm F d := by
  have hF : F ≠ 0 := fun hh => by rw [hh,natDegree_zero] at hn; omega
  have hd0 : 0 < d := by omega
  rw [← lifted_second l hd0,← unity_filter l hd0]
  simp only [reciprocal_value hn hc hl]
  refine perturbation_coeff (m := 2*F.natDegree-1) (by rw [Nat.odd_iff]; omega)
    hd h (evenPart F) (fun z => (c/F.leadingCoeff)^2 * z^(2*F.natDegree-1))
    (evenPart_derivative F) (evenPart_zero F hF) _ (unity_length _) ?_
  intro hdm
  refine ⟨(c/F.leadingCoeff)^2,?_⟩
  intro z hz
  rw [← hdm,mem_unity hd0 hz,mul_one]

end CP20.Roots
