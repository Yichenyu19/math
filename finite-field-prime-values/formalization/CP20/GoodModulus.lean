import CP20.Cores
import CP20.JointMean

/-!
# Simultaneous fixed modulus and the square-one condition

This is the fixed algebraic bad-place list in §1, before further
local signs or ramification-depth conditions are imposed.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Fixed
open Classes Parity
variable {K ι : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]

def Core.bad {Q : K[X][X]} (r : Core p Q) :=
  Q.leadingCoeff * r.base.resultant (derivative r.base) *
    (if r.height = 0 then 1 else r.base.resultant (inner r.base))

theorem Core.bad_ne_zero [Finite K] {Q : K[X][X]} (r : Core p Q) (hi : Irreducible Q) :
    r.bad ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hi.ne_zero)
    (r.resultant_outer hi)) ?_
  split
  · exact one_ne_zero
  · rename_i h
    exact r.resultant_inner hi h

def Good {Q : ι → K[X][X]} (r : ∀ i, Core p (Q i)) (S : K[X]) : Prop :=
  S.Monic ∧ PairCover S Q ∧ ∀ i, Covers S (r i).bad

variable {Q : ι → K[X][X]} {r : ∀ i, Core p (Q i)} {S T : K[X]}

omit [Fact p.Prime] [CharP K p] in
theorem Good.enlarge (h : Good r S) (ht : T.Monic) (hd : S ∣ T) :
    Good r T := ⟨ht,fun i j hij => (h.2.1 i j hij).enlarge hd,fun i => (h.2.2 i).enlarge hd⟩

theorem good_exists [Finite K] [Fintype ι] (r : ∀ i, Core p (Q i))
    (hd : ∀ i, 0 < (Q i).natDegree) (hi : ∀ i, Irreducible (Q i))
    (hp : Pairwise (fun i j => ¬Associated (Q i) (Q j))) : ∃ S, Good r S := by
  obtain ⟨L,hl,h⟩ := exists_pair_cover (fun i => (hi i).isPrimitive (hd i).ne') hi hp
  let T := L * ∏ i, (r i).bad
  have ht : T ≠ 0 := mul_ne_zero hl.ne_zero (Finset.prod_ne_zero_iff.mpr
    fun i _ => (r i).bad_ne_zero (hi i))
  have hm : L ∣ normalize T := (normalize_associated T).dvd_iff_dvd_right.mpr (dvd_mul_right _ _)
  refine ⟨normalize T,monic_normalize ht,fun i j hij => (h i j hij).enlarge hm,fun i => ?_⟩
  exact covers_of_dvd ((normalize_associated T).dvd_iff_dvd_right.mpr
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j => (r j).bad) (Finset.mem_univ i)) L))

omit [Fact p.Prime] [CharP K p] in
theorem Good.inner (h : Good r S) {i : ι} (hh : (r i).height ≠ 0) :
    Covers S ((r i).base.resultant (Fixed.inner (r i).base)) := by
  intro P hp hd
  apply h.2.2 i P hp
  rw [Core.bad,ite_eq_right hh]
  exact dvd_mul_of_dvd_right hd _

variable [Fintype ι]

omit [Fact p.Prime] [CharP K p] in
theorem adm_each {Y : K[X]} (ha : IsCoprime S ((∏ i, Q i).eval Y)) (i : ι) :
    IsCoprime S ((Q i).eval Y) := by
  rw [eval_prod] at ha
  exact IsCoprime.prod_right_iff.mp ha _ (Finset.mem_univ i)

theorem Good.simple (h : Good r S) {Y : K[X]} (ha : IsCoprime S ((∏ i, Q i).eval Y))
    {i : ι} (hh : p^(r i).height ≠ 1) :
    Squarefree ((Q i).eval Y) := by
  have h0 : (r i).height ≠ 0 := fun he => hh (by rw [he,pow_zero])
  exact ((r i).specialize h0 (h.inner h0) (adm_each ha i)).squarefree

theorem Good.valid {V : Type} [AddCommGroup V] [Module B V]
    (h : Good r S) {Y : K[X]} (ha : IsCoprime S ((∏ i, Q i).eval Y)) (v : ι → V) :
    Valid (relations (fun i => p^(r i).height) v) (signs Q Y) :=
  valid_admissible (fun _ he => h.simple ha he)

theorem Good.correction {V : Type} [AddCommGroup V] [Module B V]
    (h : Good r S) {Y : K[X]} (ha : IsCoprime S ((∏ i, Q i).eval Y)) (v : ι → V) :
    let R := relations (fun i => p^(r i).height) v
    Parity.correction R (signs Q Y) = if Match R (signs Q Y) then
      (2:ℤ)^Module.finrank B R else 0 :=
  correction_eq (h.valid ha v)

omit [Fact p.Prime] [CharP K p] in
theorem Good.pairwise (h : Good r S) (hd : ∀ i, 0 < (Q i).natDegree)
    {Y : K[X]} (ha : IsCoprime S ((∏ i, Q i).eval Y)) :
    Pairwise (fun i j => IsCoprime ((Q i).eval Y) ((Q j).eval Y)) :=
  pairwise_eval hd h.2.1 (adm_each ha)

end CP20.Fixed
