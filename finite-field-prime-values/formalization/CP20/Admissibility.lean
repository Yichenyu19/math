import CP20.ResidueMap

/-!
# Admissible progressions under arbitrary modulus refinement (§1)

A polynomial Q in the outer variable, with coefficient ring K[X], may
be the product of any finite tuple. The old modulus S and added factor T
may overlap or have repeated primes. Only the distinct new irreducibles
impose additional local conditions.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Classes
open Divisor
variable {K : Type} [Field K]

def fresh (S T : K[X]) : K[X] :=
  block ((primes T).filter fun P => ¬ P ∣ S)

theorem fresh_props (S : K[X]) {T : K[X]} (ht : T.Monic) :
    (fresh S T).Monic ∧ fresh S T ∣ T ∧ IsCoprime S (fresh S T) := by
  obtain ⟨hm,hd,_⟩ := block_props ht
    (Finset.filter_subset (fun P => ¬ P ∣ S) (primes T))
  refine ⟨hm,hd,IsCoprime.prod_right ?_⟩
  intro P hp
  obtain ⟨h,hn⟩ := Finset.mem_filter.mp hp
  exact (((mem_primes ht.ne_zero).mp h).1.coprime_iff_not_dvd.mpr hn).symm

theorem fresh_iff {S T Y : K[X]} (ht : T.Monic) (ha : IsCoprime S Y) :
    IsCoprime (S*T) Y ↔ IsCoprime (fresh S T) Y := by
  obtain ⟨_,hd,_⟩ := fresh_props S ht
  refine ⟨fun h => (IsCoprime.mul_left_iff.mp h).2.of_isCoprime_of_dvd_left hd,
    fun h => ha.mul_left (isCoprime_of_irreducible_dvd (fun k => ht.ne_zero k.1) ?_)⟩
  intro P hp hd
  apply hp.coprime_iff_not_dvd.mp
  by_cases hs : P ∣ S
  · exact ha.of_isCoprime_of_dvd_left hs
  · have hi : Irreducible (normalize P) := (normalize_associated _).irreducible_iff.mpr hp
    have hm : normalize P ∈ (primes T).filter (fun P => ¬ P ∣ S) := by
      refine Finset.mem_filter.mpr ⟨(mem_primes ht.ne_zero).mpr
        ⟨hi,monic_normalize hp.ne_zero,?_⟩,?_⟩
      · simpa using hd
      · simpa using hs
    have hh : normalize P ∣ fresh S T := Finset.dvd_prod_of_mem id hm
    exact h.of_isCoprime_of_dvd_left (by simpa using hh)

theorem eval_coprime_iff (Q : K[X][X]) {S Y Z : K[X]} (h : S ∣ Y-Z) :
    IsCoprime S (Q.eval Y) ↔ IsCoprime S (Q.eval Z) := by
  have hh := h.trans (sub_dvd_eval_sub Y Z Q)
  exact ⟨coprime_congr (by simpa using dvd_neg.mpr hh),coprime_congr hh⟩

variable [Fintype K]

def allowed (Q : K[X][X]) (M : K[X]) : Finset K[X] :=
  (short K M.natDegree).filter fun Z => IsCoprime M (Q.eval Z)

def inputs (Q : K[X][X]) (F S T : K[X]) (D : ℕ) : Finset K[X] :=
  (progression F S D).filter fun Y => IsCoprime (S*T) (Q.eval Y)

theorem inputs_card {Q : K[X][X]} {F S T : K[X]} {D : ℕ}
    (hs : S.Monic) (ht : T.Monic) (ha : IsCoprime S (Q.eval F)) (hd : T.natDegree ≤ D) :
    (inputs Q F S T D).card =
      (allowed Q (fresh S T)).card * Fintype.card K ^ (D-(fresh S T).natDegree) := by
  let M := fresh S T
  let π := fun Y => Y %ₘ M
  obtain ⟨hm,hmt,hc⟩ := fresh_props S ht
  have hw : M.natDegree ≤ D := (natDegree_le_of_dvd hmt ht.ne_zero).trans hd
  have he (Y : K[X]) (hy : Y ∈ progression F S D) :
      IsCoprime (S*T) (Q.eval Y) ↔ IsCoprime M (Q.eval (π Y)) := by
    have hh := (eval_coprime_iff Q ((mem_class_iff hs.ne_zero).mp hy).1).mpr ha
    exact (fresh_iff ht hh).trans (eval_coprime_iff Q (dvd_modByMonic_sub Y M)).symm
  have hf : ∀ Y ∈ inputs Q F S T D, π Y ∈ allowed Q M := by
    intro Y hy
    obtain ⟨hy,h⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨short_mod hm Y,(he Y hy).mp h⟩
  rw [Finset.card_eq_sum_card_fiberwise (s:=inputs Q F S T D) (t:=allowed Q M)
    (f:=π) (fun _ hy => hf _ hy)]
  have hcount : ∀ Z ∈ allowed Q M,
      ((inputs Q F S T D).filter fun Y => π Y = Z).card = Fintype.card K ^ (D-M.natDegree) := by
    intro Z hz
    obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
    have hiff (Y : K[X]) : π Y = Z ↔ M ∣ Y-Z := by
      rw [← mod_iff hm,short_mod_eq hm hz]
    have hset : ((inputs Q F S T D).filter fun Y => π Y = Z) =
        (progression F S D).filter (fun Y => M ∣ Y-Z) := by
      ext Y
      rw [inputs,Finset.mem_filter,Finset.mem_filter,Finset.mem_filter]
      refine ⟨fun h => ⟨h.1.1,(hiff Y).mp h.2⟩,fun h => ?_⟩
      have hk := (hiff Y).mpr h.2
      exact ⟨⟨h.1,(he Y h.1).mpr (by rwa [hk])⟩,hk⟩
    rw [hset]
    exact residue_card hs hm hc hw id (fun _ _ => Iff.rfl) Z
  rw [Finset.sum_congr rfl hcount,Finset.sum_const,smul_eq_mul]

end CP20.Classes
