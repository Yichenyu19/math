import CP20.Arithmetic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The actual monic divisor sums in §3

The input polynomial may have arbitrary repeated irreducible factors.
We enumerate its monic divisors via all submultisets, and then prove,
rather than assume, that the Möbius sum equals a sum over subsets
of the distinct prime factors.
-/

noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid
namespace CP20.Divisor
variable {K : Type} [Field K]

def divisors (Y : K[X]) : Finset K[X] :=
  (normalizedFactors Y).powerset.toFinset.image Multiset.prod

def primes (Y : K[X]) : Finset K[X] := (normalizedFactors Y).toFinset

def B (Y : K[X]) (j : ℕ) : ℤ :=
  ∑ M ∈ divisors Y with M.natDegree = j, mobius M

def block (S : Finset K[X]) : K[X] := ∏ P ∈ S, P

def weight (S : Finset K[X]) : ℕ := ∑ P ∈ S, P.natDegree

theorem mem_primes {Y P : K[X]} (hY : Y ≠ 0) :
    P ∈ primes Y ↔ Irreducible P ∧ P.Monic ∧ P ∣ Y := by
  rw [primes,Multiset.mem_toFinset,Polynomial.mem_normalizedFactors_iff hY]

theorem factor_identity {Y : K[X]} (hY : Y.Monic) :
    (normalizedFactors Y).prod = Y :=
  eq_of_monic_of_associated
    (by
      simpa using monic_multiset_prod_of_monic (normalizedFactors Y) id
        (fun _ h => ((Polynomial.mem_normalizedFactors_iff hY.ne_zero).mp h).2.1))
    hY (prod_normalizedFactors hY.ne_zero)

theorem mem_divisors {Y M : K[X]} (hY : Y.Monic) :
    M ∈ divisors Y ↔ M.Monic ∧ M ∣ Y := by
  rw [divisors,Finset.mem_image]
  simp only [Multiset.mem_toFinset, Multiset.mem_powerset]
  constructor
  · rintro ⟨S,hs,rfl⟩
    have hm : ∀ P ∈ S, P.Monic := fun P hP =>
      ((Polynomial.mem_normalizedFactors_iff hY.ne_zero).mp (Multiset.subset_of_le hs hP)).2.1
    exact ⟨by simpa using monic_multiset_prod_of_monic S id hm,
      (factor_identity hY) ▸ Multiset.prod_dvd_prod_of_le hs⟩
  · rintro ⟨hm,hd⟩
    exact ⟨normalizedFactors M,
      (dvd_iff_normalizedFactors_le_normalizedFactors hm.ne_zero hY.ne_zero).mp hd,
      factor_identity hm⟩

theorem block_props {Y : K[X]} (hY : Y.Monic) {S : Finset K[X]} (hs : S ⊆ primes Y) :
    (block S).Monic ∧ block S ∣ Y ∧ normalizedFactors (block S) = S.val ∧
      (block S).natDegree = weight S ∧ mobius (block S) = (-1:ℤ)^S.card := by
  have hf : ∀ P ∈ S, Irreducible P ∧ P.Monic ∧ P ∣ Y :=
    fun _ h => (mem_primes hY.ne_zero).mp (hs h)
  have hm : ∀ P ∈ S, P.Monic := fun _ h => (hf _ h).2.1
  have hmon : (block S).Monic := monic_prod_of_monic _ _ hm
  have hb : block S = S.val.prod := by rw [block,Finset.prod_val]; rfl
  have hn : normalizedFactors (block S) = S.val := by
    rw [hb,normalizedFactors_prod_eq S.val (fun _ h => (hf _ h).1)]
    exact (Multiset.map_congr rfl (g := id) (fun P h => (hm P h).normalize_eq_self)).trans
      (Multiset.map_id _)
  have hs' : S.val ≤ normalizedFactors Y :=
    (Multiset.le_iff_subset S.nodup).mpr (fun _ h => Multiset.mem_toFinset.mp (hs h))
  have hsq := (squarefree_iff_nodup_normalizedFactors hmon.ne_zero).mpr (hn.symm ▸ S.nodup)
  refine ⟨hmon,(dvd_iff_normalizedFactors_le_normalizedFactors hmon.ne_zero hY.ne_zero).mpr
    (hn.symm ▸ hs'),hn, natDegree_prod_of_monic S _ hm,?_⟩
  rw [mobius,ite_eq_left hsq,hn,Finset.card_val]

theorem primes_subset {Y M : K[X]} (hY : Y.Monic) (hM : M.Monic) (h : M ∣ Y) :
    primes M ⊆ primes Y := by
  intro P hp
  obtain ⟨hi,hm,hd⟩ := (mem_primes hM.ne_zero).mp hp
  exact (mem_primes hY.ne_zero).mpr ⟨hi,hm,hd.trans h⟩

theorem squarefree_block {Y : K[X]} (hY : Y.Monic) (h : Squarefree Y) :
    block (primes Y) = Y := by
  have hn := (squarefree_iff_nodup_normalizedFactors hY.ne_zero).mp h
  rw [block,Finset.prod_eq_multiset_prod, primes,Multiset.toFinset_val,hn.dedup]
  simpa using factor_identity hY

theorem B_eq {Y : K[X]} (hY : Y.Monic) (j : ℕ) :
    B Y j = ∑ S ∈ (primes Y).powerset with weight S = j, (-1:ℤ)^S.card := by
  symm
  unfold B
  refine Finset.sum_bij_ne_zero (fun S _ _ => block S) ?_ ?_ ?_ ?_
  · intro S hs _
    obtain ⟨hs,hw⟩ := Finset.mem_filter.mp hs
    obtain ⟨hm,hd,_,he,_⟩ := block_props hY (Finset.mem_powerset.mp hs)
    exact Finset.mem_filter.mpr ⟨(mem_divisors hY).mpr ⟨hm,hd⟩, he.trans hw⟩
  · intro S hs _ T ht _ he
    have hn (U : Finset K[X]) (hu : U ∈ (primes Y).powerset.filter (fun S => weight S = j)) :=
      (block_props hY (Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1)).2.2.1
    exact Finset.val_inj.mp ((hn S hs).symm.trans
      ((congrArg normalizedFactors he).trans (hn T ht)))
  · intro M h hx
    obtain ⟨h,hd⟩ := Finset.mem_filter.mp h
    obtain ⟨hm,hdv⟩ := (mem_divisors hY).mp h
    have hsq : Squarefree M := by_contra fun hh => hx (mobius_of_not_squarefree hh)
    have hb := squarefree_block hm hsq
    have hs := primes_subset hY hm hdv
    have hw := (block_props hY hs).2.2.2.1
    rw [hb,hd] at hw
    exact ⟨primes M,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hw.symm⟩,
      pow_ne_zero _ (by decide),hb⟩
  · intro S h _
    exact (block_props hY (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1)).2.2.2.2.symm

end CP20.Divisor
