import CP20.Admissibility

/-!
# Finite local densities (§1)

The residue field at P is AdjoinRoot P. In particular nu counts
distinct roots of the reduction, not their multiplicities. No
irreducibility, separability or squarefree condition on Q is required:
primitivity suffices.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Classes
variable {K ι : Type} [Field K]

theorem reduction_nonzero {Q : K[X][X]} (hq : Q.IsPrimitive)
    {P : K[X]} (hp : Irreducible P) : Q.map (AdjoinRoot.mk P) ≠ 0 := by
  intro he
  refine hp.not_isUnit (hq P ((C_dvd_iff_dvd_coeff P Q).mpr ?_))
  intro i
  rw [← AdjoinRoot.mk_eq_zero,← coeff_map,he,coeff_zero]

theorem product_primitive {Q : ι → K[X][X]} (hq : ∀ i, (Q i).IsPrimitive)
    (A : Finset ι) : (∏ i ∈ A, Q i).IsPrimitive :=
  Finset.prod_induction Q IsPrimitive (fun _ _ h k => h.mul k)
    isPrimitive_one (fun i _ => hq i)

variable [Fintype K]

def bad (Q : K[X][X]) (P : K[X]) := (short K P.natDegree).filter (fun Y => P ∣ Q.eval Y)

def nu (Q : K[X][X]) (P : K[X]) : ℕ := (bad Q P).card

theorem nu_eq_roots {Q : K[X][X]} (hq : Q.IsPrimitive) {P : K[X]} (hm : P.Monic)
    [Fact (Irreducible P)] :
    nu Q P = (Q.map (AdjoinRoot.mk P)).roots.toFinset.card := by
  have hp : Irreducible P := Fact.out
  have hh (Y : K[X]) : AdjoinRoot.mk P Y ∈ (Q.map (AdjoinRoot.mk P)).roots.toFinset ↔
      P ∣ Q.eval Y := by
    rw [Multiset.mem_toFinset,mem_roots (reduction_nonzero hq hp),IsRoot,
      eval_map_apply,AdjoinRoot.mk_eq_zero]
  refine Finset.card_bij (s:=bad Q P) (fun Y _ => AdjoinRoot.mk P Y) ?_ ?_ ?_
  · exact fun _ hy => (hh _).mpr (Finset.mem_filter.mp hy).2
  · intro Y hy Z hz he
    have h := (mod_iff hm).mpr (AdjoinRoot.mk_eq_mk.mp he)
    rwa [short_mod_eq hm (Finset.mem_filter.mp hy).1,
      short_mod_eq hm (Finset.mem_filter.mp hz).1] at h
  · intro z hz
    obtain ⟨Y,rfl⟩ := AdjoinRoot.mk_surjective z
    have he : AdjoinRoot.mk P (Y %ₘ P) = AdjoinRoot.mk P Y :=
      AdjoinRoot.mk_eq_mk.mpr (dvd_modByMonic_sub _ _)
    exact ⟨_,Finset.mem_filter.mpr ⟨short_mod hm Y,(hh _).mp (by rwa [he])⟩,he⟩

theorem nu_bound {Q : K[X][X]} (hq : Q.IsPrimitive) {P : K[X]} (hm : P.Monic)
    (hp : Irreducible P) : nu Q P ≤ Q.natDegree := by
  let : Fact (Irreducible P) := ⟨hp⟩
  rw [nu_eq_roots hq hm]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

theorem allowed_add_nu (Q : K[X][X]) {P : K[X]} (hp : Irreducible P) :
    (allowed Q P).card + nu Q P = Fintype.card K ^ P.natDegree := by
  rw [allowed,nu,bad,← card_short]
  simp_rw [hp.coprime_iff_not_dvd]
  rw [add_comm]
  exact Finset.card_filter_add_card_filter_not _

theorem local_positive {Q : K[X][X]} (hq : Q.IsPrimitive) (hs : Q.natDegree < Fintype.card K)
    {P : K[X]} (hm : P.Monic) (hp : Irreducible P) : 0 < (allowed Q P).card := by
  have he := allowed_add_nu Q hp
  have hl := ((nu_bound hq hm hp).trans_lt hs).trans_le
    (Nat.le_self_pow hp.natDegree_pos.ne' (Fintype.card K))
  omega

theorem tuple_local {Q : ι → K[X][X]} (hq : ∀ i, (Q i).IsPrimitive)
    {A : Finset ι} (hs : (∑ i ∈ A, (Q i).natDegree) < Fintype.card K)
    {P : K[X]} (hm : P.Monic) (hp : Irreducible P) :
    nu (∏ i ∈ A, Q i) P ≤ (∑ i ∈ A, (Q i).natDegree) ∧
      0 < (allowed (∏ i ∈ A, Q i) P).card :=
  ⟨(nu_bound (product_primitive hq A) hm hp).trans (natDegree_prod_le A Q),
   local_positive (product_primitive hq A) ((natDegree_prod_le A Q).trans_lt hs) hm hp⟩

end CP20.Classes
