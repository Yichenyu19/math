import CP20.PeriodicMass

/-!
# A closed formula for squarefree simultaneous divisibility (§11)

The assignment A sends a form i to its set of prime divisors to impose.
A prime may occur at most once in total. At every new prime the
residue field root count is the actual value nu, not a degree bound.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Euler
open Classes Divisor
variable {K ι : Type} [Field K] [Fintype K] [Fintype ι]

def places (S : K[X]) (D : ℕ) :=
  (((Finset.range (D+1)).biUnion (monics K)).filter
    fun P => Irreducible P ∧ ¬P ∣ S)

theorem mem_places {S P : K[X]} {D : ℕ} :
    P ∈ places S D ↔ P.Monic ∧ Irreducible P ∧ ¬P ∣ S ∧ P.natDegree ≤ D := by
  simp only [places,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_range,mem_monics]
  constructor
  · rintro ⟨⟨j,hj,hm,rfl⟩,hi,h⟩
    exact ⟨hm,hi,h,by omega⟩
  · rintro ⟨hm,hi,h,hd⟩
    exact ⟨⟨_,Nat.lt_succ_of_le hd,hm,rfl⟩,hi,h⟩

def accepts (Q : ι → K[X][X]) (A : ι → Finset K[X]) (Y : K[X]) : Prop :=
  ∀ i, ∀ P ∈ A i, P ∣ (Q i).eval Y

def separate (A : ι → Finset K[X]) : Prop := Pairwise fun i j => Disjoint (A i) (A j)

abbrev Slot (A : ι → Finset K[X]) := Σ i, ↥(A i)

def slotPrime {A : ι → Finset K[X]} (u : Slot A) : K[X] := u.2.val

omit [Fintype K] [Fintype ι] in
theorem slot_injective {A : ι → Finset K[X]} (ha : separate A) :
    Function.Injective (slotPrime (A:=A)) := by
  rintro ⟨i,P,hP⟩ ⟨j,R,hR⟩ h
  change P=R at h
  subst R
  have he : i=j := by
    by_contra hneq
    exact Finset.disjoint_left.mp (ha hneq) hP hR
  subst j
  rfl

theorem slot_count {F S : K[X]} {D : ℕ} (hs : S.Monic) (Q : ι → K[X][X])
    {A : ι → Finset K[X]} (ha : separate A) (hp : ∀ i, A i ⊆ places S D)
    (hw : (∑ i, weight (A i)) ≤ D) :
    ((progression F S D).filter (accepts Q A)).card =
      (∏ i, ∏ P ∈ A i, nu (Q i) P) * Fintype.card K ^ (D-∑ i, weight (A i)) := by
  let M := slotPrime (A:=A)
  let L := ∏ u, M u
  let H := fun u : Slot A => fun Y : K[X] => M u ∣ (Q u.1).eval Y
  have hp' (u : Slot A) := mem_places.mp (hp u.1 u.2.property)
  have hm (u : Slot A) : (M u).Monic := (hp' u).1
  have hi (u : Slot A) : Irreducible (M u) := (hp' u).2.1
  have hL : L.Monic := monic_prod_of_monic _ M (fun u _ => hm u)
  have hc : IsCoprime S L :=
    IsCoprime.prod_right fun u _ => ((hi u).coprime_iff_not_dvd.mpr (hp' u).2.2.1).symm
  have hpair : Pairwise (fun u v => IsCoprime (M u) (M v)) := by
    intro u v huv
    refine (hi u).coprime_iff_not_dvd.mpr fun hd => huv (slot_injective ha ?_)
    exact eq_of_monic_of_associated (hm u) (hm v) ((hi u).associated_of_dvd (hi v) hd)
  have he : L.natDegree = ∑ i, weight (A i) := by
    unfold L
    rw [natDegree_prod_of_monic _ M (fun u _ => hm u),Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort (A i) natDegree
  have hh (u : Slot A) : Period (M u) (H u) := eval_period _ _
  have hit : accepts Q A = (fun Y => ∀ u ∈ Finset.univ, H u Y) := by
    funext Y
    exact propext ⟨fun h u _ => h _ _ u.2.property,fun h i P hP =>
      h ⟨i,P,hP⟩ (Finset.mem_univ _)⟩
  rw [hit,period_count hs hL hc (he.le.trans hw) (prod_period hh Finset.univ),he]
  have hmass := mass_prod hm hpair hh Finset.univ
  rw [hmass,Fintype.prod_sigma (fun u => mass (M u) (H u))]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_coe_sort (A i) (nu (Q i))]
  refine Finset.prod_congr rfl fun P _ => ?_
  apply congrArg Finset.card
  ext Y
  simp only [bad,H,M,slotPrime,Finset.mem_filter]

omit [Fintype ι] in
theorem separate_of_accepts {Q : ι → K[X][X]} {Y S : K[X]} {D : ℕ}
    (hpair : Pairwise (fun i j => IsCoprime ((Q i).eval Y) ((Q j).eval Y)))
    {A : ι → Finset K[X]} (hp : ∀ i, A i ⊆ places S D) (ha : accepts Q A Y) :
    separate A := by
  intro i j hij
  refine Finset.disjoint_left.mpr fun P hi hj => ?_
  have h := (hpair hij).of_isCoprime_of_dvd_left (ha i P hi)
  exact (mem_places.mp (hp i hi)).2.1.not_isUnit (h.isUnit_of_dvd (ha j P hj))

end CP20.Euler
