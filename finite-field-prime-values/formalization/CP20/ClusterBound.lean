import CP20.FrobeniusRoots

/-!
# The other sheets split into strictly smaller clusters

A degree-two inner polynomial need not be separable. In particular
this estimate works for a double residue centre.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Monodromy
variable {E : Type} [Field E] {P B : E[X]} {a b : E}
variable {p n l u e j : ℕ}

theorem composition_mult (z : E) :
    rootMultiplicity z (P.comp B) ≤ rootMultiplicity (B.eval z) P * B.natDegree := by
  by_cases h0 : P.comp B = 0
  · rw [h0,rootMultiplicity_zero]
    exact Nat.zero_le _
  have hp : P ≠ 0 := by
    intro h
    apply h0
    rw [h,zero_comp]
  obtain ⟨q,hq,hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hp (B.eval z)
  let d := rootMultiplicity (B.eval z) P
  have hf : P.comp B = (B-C (B.eval z))^d * q.comp B := by
    calc
      _ = _ := congrArg (fun f : E[X] => f.comp B) hq
      _ = _ := by rw [mul_comp,pow_comp,sub_comp,X_comp,C_comp]
  have hm : ¬(q.comp B).IsRoot z := by
    rw [IsRoot,eval_comp]
    exact fun h => hq' (dvd_iff_isRoot.mpr h)
  rw [hf] at h0 ⊢
  rw [rootMultiplicity_mul h0,rootMultiplicity_eq_zero hm,add_zero]
  have hh := natDegree_le_of_dvd (pow_rootMultiplicity_dvd _ z) (left_ne_zero_of_mul h0)
  rwa [natDegree_pow,natDegree_X_sub_C,mul_one,natDegree_pow,natDegree_sub_C] at hh

theorem two_term_separable [CharP E p] (hl : ¬ p ∣ l) (ha : a ≠ 0) (hb : b ≠ 0) :
    (C a * X^l + C b).Separable := by
  have he : C a * X^l + C b = C a * (X^l - C (-b/a)) := by
    rw [mul_sub,← _root_.map_mul,mul_div_cancel₀ _ ha,map_neg,sub_neg_eq_add]
  rw [he]
  exact Separable.unit_mul (isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha))
    (separable_X_pow_sub_C' p l _ hl (div_ne_zero (neg_ne_zero.mpr hb) ha))

theorem two_term_cluster [CharP E p] [Fact p.Prime] (hl : ¬ p ∣ l)
    (ha : a ≠ 0) (hb : b ≠ 0) (B : E[X]) (z : E) :
    rootMultiplicity z (C a*B^(l*p^n)+C b) ≤ p^n * B.natDegree := by
  let Q := C a * X^l + C b
  have he : C a*B^(l*p^n)+C b = (expand E (p^n) Q).comp B := by
    rw [expand_eq_comp_X_pow,comp_assoc,show Q = _ from rfl,add_comp,mul_comp,C_comp,C_comp,
      pow_comp,X_comp,pow_comp,X_comp,← pow_mul,mul_comm l]
  rw [he]
  refine (composition_mult _).trans (Nat.mul_le_mul_right _ ?_)
  rw [rootMultiplicity_expand_pow]
  exact (Nat.mul_le_mul_left _ (rootMultiplicity_le_one_of_separable
    (two_term_separable hl ha hb) _)).trans_eq (mul_one _)

theorem sheet_lengths (hp : p.Prime) (hl : l.Prime) (hpl : p < l)
    (he : e = p^j) (hle : 2*e < l) :
    ∃ d n : ℕ, ¬p ∣ d ∧ e*(2*l*p^u) = d*p^n ∧ 2*p^n < 2*l*p^u := by
  have h1 : ¬p ∣ l := fun h => hpl.ne ((Nat.prime_dvd_prime_iff_eq hp hl).mp h)
  have hu : 0 < p^u := pow_pos hp.pos _
  by_cases h : p = 2
  · refine ⟨l,j+u+1,h1,?_,?_⟩
    · rw [pow_succ,pow_add,← he,h]
      ring
    rw [pow_succ,pow_add,← he,h]
    calc
      _ = 2*(2*e)*2^u := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hle (by decide))
        (pow_pos (by decide) _)
  refine ⟨2*l,j+u,?_,?_,?_⟩
  · intro hd
    exact (hp.dvd_mul.mp hd).elim (fun h2 => h ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)) h1
  · rw [pow_add,← he]
    ring
  rw [pow_add,← he,← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hu

theorem other_sheet_small [CharP E p] (hp : p.Prime) (hl : l.Prime) (hpl : p < l)
    (he : e = p^j) (hle : 2*e < l) (ha : a ≠ 0) (hb : b ≠ 0)
    (hB : B.natDegree ≤ 2) (z : E) :
    rootMultiplicity z (C a*B^(e*(2*l*p^u))+C b) < 2*l*p^u := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,k,hd,hk,hk'⟩ := sheet_lengths (u:=u) hp hl hpl he hle
  rw [hk]
  refine (two_term_cluster hd ha hb B z).trans_lt ?_
  rw [mul_comm]
  exact (Nat.mul_le_mul_right _ hB).trans_lt hk'

end CP20.Monodromy
