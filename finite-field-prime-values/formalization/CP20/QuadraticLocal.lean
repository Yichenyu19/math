import CP20.JointMean
import CP20.MiddleRange

/-!
# Exact local factors for the quadratic tuples (§2)

Every form has one root in every residue field. Distinct forms have
disjoint roots except at the prime X of the coefficient ring. The
letter X denotes T in the inner ring and the outer polynomial variable
in the outer ring.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Quadratic
open Classes
variable {K ι : Type} [Field K] [Fintype K] [CharP K 2] [Fintype ι]

def form (c : K) : K[X][X] := X^2 + C (C (c^2) * X)

omit [Fintype K] [CharP K 2] in
theorem form_eval (Y : K[X]) (c : K) : (form c).eval Y = value Y c := by
  simp [form,value]

omit [Fintype K] [CharP K 2] in
theorem form_monic (c : K) : (form c).Monic := monic_X_pow_add_C _ (by decide)

theorem nu_form (c : K) {P : K[X]} (hm : P.Monic) (hp : Irreducible P) :
    nu (form c) P = 1 := by
  have h := residue_card (F:=0) monic_one hm isCoprime_one_left le_rfl
    (fun Y => value Y c) (value_congr_iff hp.squarefree c) 0
  have he : progression 0 1 P.natDegree = short K P.natDegree := by
    simp [progression]
  rw [he,Nat.sub_self,pow_zero] at h
  simp only [sub_zero] at h
  simp only [nu,bad,form_eval]
  exact h

omit [Fintype K] in
theorem common_root {Y P : K[X]} (hm : P.Monic) (hp : Irreducible P)
    {c d : K} (hcd : c ≠ d) (hc : P ∣ value Y c) (hd : P ∣ value Y d) : P = X := by
  have hh : c^2-d^2 ≠ 0 := by
    rw [CharTwo.sub_eq_add,← CharTwo.add_sq,← CharTwo.sub_eq_add]
    exact pow_ne_zero _ (sub_ne_zero.mpr hcd)
  have h := dvd_sub hc hd
  rw [value,value,add_sub_add_left_eq_sub,← sub_mul,← map_sub,
    (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hh)).dvd_mul_left] at h
  exact eq_of_monic_of_associated hm monic_X (hp.associated_of_dvd irreducible_X h)

omit [CharP K 2] in
theorem bad_product (Q : ι → K[X][X]) {P : K[X]} (hp : Irreducible P) :
    bad (∏ i, Q i) P = Finset.univ.biUnion (fun i => bad (Q i) P) := by
  ext Y
  simp only [bad,Finset.mem_filter,eval_prod,hp.prime.dvd_finsetProd_iff,Finset.mem_biUnion,
    Finset.mem_univ,true_and,exists_and_left]

theorem nu_away {c : ι → K} (hi : Function.Injective c) {P : K[X]}
    (hm : P.Monic) (hp : Irreducible P) (hx : P ≠ X) :
    nu (∏ i, form (c i)) P = Fintype.card ι := by
  have h : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      (fun i => bad (form (c i)) P) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun Y hY hZ => ?_
    have h1 := (Finset.mem_filter.mp hY).2
    have h2 := (Finset.mem_filter.mp hZ).2
    rw [form_eval] at h1 h2
    exact hx (common_root hm hp (hi.ne hij) h1 h2)
  rw [nu,bad_product _ hp,Finset.card_biUnion h]
  change (∑ i, nu (form (c i)) P) = _
  simp [fun a => nu_form a hm hp]

theorem nu_at_X [Nonempty ι] (c : ι → K) :
    nu (∏ i, form (c i)) X = 1 := by
  have he : bad (∏ i, form (c i)) X = bad (form (0:K)) X := by
    ext Y
    have hh (a : K) : X ∣ (form a).eval Y ↔ X ∣ Y^2 := by
      rw [form_eval,value,dvd_add_left (dvd_mul_left X _)]
    simp only [bad,Finset.mem_filter,eval_prod,prime_X.dvd_finsetProd_iff,Finset.mem_univ,
      true_and,hh,exists_const]
  rw [nu,he]
  exact nu_form 0 monic_X irreducible_X

theorem no_local_obstruction {c : ι → K} (hc : ∀ i, c i ≠ 0) (hi : Function.Injective c)
    {P : K[X]} (hm : P.Monic) (hp : Irreducible P) :
    nu (∏ i, form (c i)) P < Fintype.card K ^ P.natDegree := by
  have hcard : Fintype.card ι < Fintype.card K :=
    Fintype.card_lt_of_injective_not_surjective c hi (fun h => by
      obtain ⟨i,he⟩ := h 0; exact hc i he)
  refine lt_of_le_of_lt ?_ (hcard.trans_le (Nat.le_self_pow hp.natDegree_pos.ne' _))
  rw [nu,bad_product _ hp]
  refine Finset.card_biUnion_le.trans ?_
  change (∑ i, nu (form (c i)) P) ≤ _
  simp [fun a => nu_form a hm hp]

end CP20.Quadratic
