import CP20.Divisors

/-!
# Opening the von Mangoldt weight, equation (8)

Use inclusion–exclusion directly in the finite divisor lattice instead
of differentiating a generating function. Repeated roots are allowed.
-/
noncomputable section
open scoped Classical
open Polynomial UniqueFactorizationMonoid
namespace CP20.Divisor
variable {K ι : Type} [Field K]

/-- A monic polynomial has exactly one distinct prime divisor precisely
when it is a positive power of a monic prime. -/
theorem singleton_primes_iff {Y P : K[X]} (hY : Y.Monic) :
    primes Y = {P} ↔ Irreducible P ∧ P.Monic ∧ ∃ n : ℕ, n ≠ 0 ∧ Y = P^n := by
  constructor
  · intro h
    have hp := (mem_primes hY.ne_zero).mp (h.symm ▸ Finset.mem_singleton_self P)
    have hm : normalizedFactors Y =
        Multiset.replicate (normalizedFactors Y).card P := by
      rw [Multiset.eq_replicate_card]
      intro a ha
      have : a ∈ primes Y := Multiset.mem_toFinset.mpr ha
      rwa [h,Finset.mem_singleton] at this
    refine ⟨hp.1,hp.2.1,_,((Multiset.toFinset_eq_singleton_iff _ _).mp h).1,?_⟩
    exact (factor_identity hY).symm.trans
      ((congrArg Multiset.prod hm).trans (Multiset.prod_replicate _ _))
  · rintro ⟨hi,hm,n,hn,rfl⟩
    ext Q
    rw [mem_primes hY.ne_zero,Finset.mem_singleton]
    constructor
    · rintro ⟨hQ,mQ,h⟩
      exact eq_of_monic_of_associated mQ hm
        ((hQ.dvd_irreducible_iff_associated hi).mp (hQ.prime.dvd_of_dvd_pow h))
    · rintro rfl
      exact ⟨hi,hm,dvd_pow_self _ hn⟩

def mangoldt (Y : K[X]) : ℕ :=
  if (primes Y).card = 1 then weight (primes Y) else 0

theorem mangoldt_power {P : K[X]} (hP : P.Monic) (hp : Irreducible P) {n : ℕ} (hn : n ≠ 0) :
    mangoldt (P^n) = P.natDegree := by
  have h := (singleton_primes_iff (hP.pow n)).mpr ⟨hp,hP,n,hn,rfl⟩
  simp [mangoldt,h,weight]

theorem mangoldt_other {Y : K[X]} (hY : Y.Monic)
    (h : ¬∃ (P : K[X]) (n : ℕ), Irreducible P ∧ P.Monic ∧ n ≠ 0 ∧ Y = P^n) :
    mangoldt Y = 0 := by
  refine ite_eq_right fun he => ?_
  obtain ⟨P,hP⟩ := Finset.card_eq_one.mp he
  obtain ⟨hi,hm,n,hn,he⟩ := (singleton_primes_iff hY).mp hP
  exact h ⟨P,n,hi,hm,hn,he⟩

theorem primes_nonempty {Y : K[X]} (hY : Y.Monic) (hn : 0 < Y.natDegree) :
    (primes Y).Nonempty := by
  obtain ⟨P,hP⟩ := exists_mem_normalizedFactors hY.ne_zero
    (fun hu => hn.ne' (natDegree_eq_zero_of_isUnit hu))
  exact ⟨P,Multiset.mem_toFinset.mpr hP⟩

theorem B_weighted {Y : K[X]} (hY : Y.Monic) (f : ℕ → ℚ) :
    ∑ j ∈ Finset.range (Y.natDegree+1), (B Y j:ℚ) * f j =
      ∑ S ∈ (primes Y).powerset, (-1:ℚ)^S.card * f (weight S) := by
  have hr : ∀ S ∈ (primes Y).powerset, weight S ∈ Finset.range (Y.natDegree+1) := by
    intro S hs
    obtain ⟨_,hd,_,he,_⟩ := block_props hY (Finset.mem_powerset.mp hs)
    rw [Finset.mem_range, ← he]
    exact Nat.lt_succ_of_le (natDegree_le_of_dvd hd hY.ne_zero)
  rw [← Finset.sum_fiberwise_of_maps_to hr]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [B_eq hY,Int.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hs => ?_
  rw [(Finset.mem_filter.mp hs).2]
  simp

theorem paired_cancel (P : K[X]) (T : Finset K[X]) (hp : P ∉ T) (N : ℕ) :
    ∑ S ∈ (insert P T).powerset, (-1:ℚ)^S.card * (1 - weight S / (N:ℚ)) =
      (P.natDegree : ℚ) / N * ∑ S ∈ T.powerset, (-1:ℚ)^S.card := by
  rw [Finset.sum_powerset_insert hp, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hs => ?_
  have hP : P ∉ S := fun h => hp (Finset.mem_powerset.mp hs h)
  rw [Finset.card_insert_of_notMem hP,weight,weight,Finset.sum_insert hP,Nat.cast_add,pow_succ]
  ring

theorem opening {Y : K[X]} (hY : Y.Monic) (hn : 0 < Y.natDegree) :
    (mangoldt Y : ℚ) / Y.natDegree =
      ∑ j ∈ Finset.range (Y.natDegree+1), (B Y j:ℚ) * (1 - j/(Y.natDegree:ℚ)) := by
  rw [B_weighted hY (fun j => 1-j/(Y.natDegree:ℚ)),mangoldt]
  obtain ⟨P,hP⟩ := primes_nonempty hY hn
  let T := (primes Y).erase P
  have hp : P ∉ T := Finset.notMem_erase _ _
  have he : primes Y = insert P T := (Finset.insert_erase hP).symm
  rw [he, paired_cancel P T hp, Finset.card_insert_of_notMem hp]
  have hsign := Finset.prod_one_add (f := fun _ : K[X] => (-1:ℚ)) T
  simp only [Finset.prod_const] at hsign
  rw [← hsign]
  by_cases h : T = ∅
  · simp [h,weight]
  · have h0 : T.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h)
    simp [h0,zero_pow h0]

variable [Fintype ι]
def profiles (Y : ι → K[X]) : Finset (ι → ℕ) :=
  Fintype.piFinset (fun i => Finset.range ((Y i).natDegree+1))

def profileB (Y : ι → K[X]) (j : ι → ℕ) : ℤ := ∏ i, B (Y i) (j i)

/-- The tuple identity in §3, for every finite family of monics of
positive degree, including nonsquarefree specializations. -/
theorem tuple_opening (Y : ι → K[X]) (hY : ∀ i, (Y i).Monic)
    (hn : ∀ i, 0 < (Y i).natDegree) :
    (∏ i, (mangoldt (Y i):ℚ)/(Y i).natDegree) =
      ∑ j ∈ profiles Y, (profileB Y j:ℚ) * ∏ i, (1-j i/((Y i).natDegree:ℚ)) := by
  simp_rw [fun i => opening (hY i) (hn i)]
  rw [Finset.prod_univ_sum,profiles]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.prod_mul_distrib,profileB,Int.cast_prod]

end CP20.Divisor
