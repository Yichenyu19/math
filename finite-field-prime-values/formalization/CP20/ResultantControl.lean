import CP20.Admissibility
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Fixed bad places for an arbitrary tuple (§1)

Use the actual Sylvester resultant over K[T], its Bezout relation, and
Gauss's lemma over K(T). Only the prime support, not the multiplicities,
of each fixed resultant must enter the old modulus.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Fixed
variable {K ι : Type} [Field K]

def Covers (S R : K[X]) : Prop := ∀ P : K[X], Irreducible P → P ∣ R → P ∣ S

theorem covers_of_dvd {S R : K[X]} (h : R ∣ S) : Covers S R :=
  fun _ _ hd => hd.trans h

theorem Covers.enlarge {S T R : K[X]} (h : Covers S R) (hd : S ∣ T) : Covers T R :=
  fun _ hi hp => (h _ hi hp).trans hd

theorem resultant_ne {Q R : K[X][X]} (hq : Q.IsPrimitive) (hi : Irreducible Q)
    (h : ¬Q ∣ R) : Q.resultant R ≠ 0 := by
  have hm := (hq.irreducible_iff_irreducible_map_fraction_map (K:=RatFunc K)).mp hi
  have hd := (hq.dvd_iff_fraction_map_dvd_fraction_map (RatFunc K) (q:=R)).not.mp h
  have hc := hm.coprime_iff_not_dvd.mpr hd
  intro hz
  have he : (Q.map (algebraMap K[X] (RatFunc K))).resultant
      (R.map (algebraMap K[X] (RatFunc K))) = 0 := by
    rw [natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K),
      natDegree_map_eq_of_injective (RatFunc.algebraMap_injective K),resultant_map_map,hz,map_zero]
  exact (resultant_eq_zero_iff.mp he).2 hc

theorem pair_resultant {Q R : K[X][X]} (hq : Q.IsPrimitive) (hi : Irreducible Q)
    (hr : Irreducible R) (h : ¬Associated Q R) : Q.resultant R ≠ 0 :=
  resultant_ne hq hi (fun hd => h (hi.associated_of_dvd hr hd))

theorem outer_resultant {Q : K[X][X]} (hq : Q.IsPrimitive) (hi : Irreducible Q)
    (hd : 0 < Q.natDegree) (he : derivative Q ≠ 0) : Q.resultant (derivative Q) ≠ 0 :=
  resultant_ne hq hi (fun h => (natDegree_derivative_lt hd.ne').not_ge (natDegree_le_of_dvd h he))

theorem common_divisor {Q R : K[X][X]} (hd : 0 < Q.natDegree) {Y P : K[X]}
    (hq : P ∣ Q.eval Y) (hr : P ∣ R.eval Y) : P ∣ Q.resultant R := by
  obtain ⟨A,B,_,_,he⟩ := exists_mul_add_mul_eq_C_resultant Q R le_rfl le_rfl (Or.inl hd.ne')
  have hh := congrArg (eval Y) he
  rw [eval_add,eval_mul,eval_mul,eval_C] at hh
  rw [← hh]
  exact dvd_add (dvd_mul_of_dvd_left hq _) (dvd_mul_of_dvd_left hr _)

theorem coprime_eval {Q R : K[X][X]} (hd : 0 < Q.natDegree) {Y S : K[X]}
    (h : Covers S (Q.resultant R)) (ha : IsCoprime S (Q.eval Y)) :
    IsCoprime (Q.eval Y) (R.eval Y) := by
  have hh (P : K[X]) (hp : Irreducible P) (hq : P ∣ Q.eval Y) (hr : P ∣ R.eval Y) : False :=
    hp.coprime_iff_not_dvd.mp
      (ha.of_isCoprime_of_dvd_left (h P hp (common_divisor hd hq hr))) hq
  exact isCoprime_of_irreducible_dvd (fun he =>
    hh X irreducible_X (by simp [he.1]) (by simp [he.2])) hh

def PairCover (S : K[X]) (Q : ι → K[X][X]) : Prop :=
  ∀ i j, i ≠ j → Covers S ((Q i).resultant (Q j))

theorem pairwise_eval {Q : ι → K[X][X]} (hd : ∀ i, 0 < (Q i).natDegree)
    {Y S : K[X]} (h : PairCover S Q) (ha : ∀ i, IsCoprime S ((Q i).eval Y)) :
    Pairwise (fun i j => IsCoprime ((Q i).eval Y) ((Q j).eval Y)) :=
  fun i j hij => coprime_eval (hd i) (h i j hij) (ha i)

theorem exists_pair_cover [Fintype ι] {Q : ι → K[X][X]}
    (hq : ∀ i, (Q i).IsPrimitive) (hi : ∀ i, Irreducible (Q i))
    (hp : Pairwise (fun i j => ¬ Associated (Q i) (Q j))) :
    ∃ S : K[X], S.Monic ∧ PairCover S Q := by
  let A := fun i j => if i = j then 1 else (Q i).resultant (Q j)
  let R := ∏ i, ∏ j, A i j
  have hr : R ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j _ => ?_
    by_cases h : i=j
    · simp [A,h]
    · simpa only [A,ite_eq_right h] using pair_resultant (hq i) (hi i) (hi j) (hp h)
  refine ⟨normalize R,monic_normalize hr,fun i j hij => covers_of_dvd ?_⟩
  have hh : A i j ∣ R := (Finset.dvd_prod_of_mem (A i) (Finset.mem_univ j)).trans
    (Finset.dvd_prod_of_mem (fun i => ∏ j, A i j) (Finset.mem_univ i))
  rw [show A i j = (Q i).resultant (Q j) from ite_eq_right hij] at hh
  exact (normalize_associated R).dvd_iff_dvd_right.mpr hh

end CP20.Fixed
