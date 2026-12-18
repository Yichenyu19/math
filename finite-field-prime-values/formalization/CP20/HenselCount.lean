import CP20.LargeRepeated
import CP20.ProfileSieve

/-!
# Unique lifting from the distinct primes dividing M

One slope calculation simultaneously handles every prime power in
M. Two inputs agreeing modulo the radical and solving Q=0 modulo M²
agree modulo M², provided the first input is nonsingular there.
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Separation
open Classes Divisor
variable {K : Type} [Field K] {Q : K[X][X]} {M S F Y Z : K[X]} {D : ℕ}

theorem coprime_at_primes (hm : M ≠ 0) {A : K[X]}
    (h : ∀ P ∈ primes M, IsCoprime P A) : IsCoprime M A := by
  refine isCoprime_of_irreducible_dvd (fun e => hm e.1) ?_
  intro P hp hd hh
  have he := normalize_associated P
  have hi := he.symm.irreducible hp
  have hs : normalize P ∈ primes M := (mem_primes hm).mpr
    ⟨hi,monic_normalize hp.ne_zero,he.dvd.trans hd⟩
  exact hi.coprime_iff_not_dvd.mp (h _ hs) (he.dvd.trans hh)

theorem lift_unique (hm : M ≠ 0) (hy : M^2 ∣ Q.eval Y) (hz : M^2 ∣ Q.eval Z)
    (hc : IsCoprime M ((derivative Q).eval Y))
    (h : ∀ P ∈ primes M, P ∣ Z-Y) : M^2 ∣ Z-Y := by
  have ha : IsCoprime M (slope Q Y Z) := by
    refine coprime_at_primes hm ?_
    intro P hp
    have hd := ((mem_primes hm).mp hp).2.2
    refine coprime_congr ?_ (hc.of_isCoprime_of_dvd_left hd)
    rw [← slope_self]
    exact (h P hp).trans (sub_dvd_eval_sub Z Y (Q /ₘ (X - C Y)))
  exact ha.pow_left.dvd_of_dvd_mul_left (by rw [slope_mul]; exact dvd_sub hz hy)

variable [Fintype K]

theorem local_choices (hq : Q.IsPrimitive) (hm : M.Monic) :
    Fintype.card ((P : ↥(primes M)) → ↥(bad Q P.val)) ≤ (Q.natDegree+1)^M.natDegree := by
  have hf : (primes M).card ≤ M.natDegree :=
    (Multiset.toFinset_card_le _).trans (factors_card_le hm)
  rw [Fintype.card_pi]
  calc
    _ ≤ ∏ _ : ↥(primes M), (Q.natDegree+1) := by
      refine Finset.prod_le_prod fun P _ => ?_
      obtain ⟨hi,hp,_⟩ := (mem_primes hm.ne_zero).mp P.property
      rw [Fintype.card_coe]
      exact (nu_bound hq hp hi).trans (Nat.le_succ _)
    _ ≤ _ := by
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_coe]
      exact Nat.pow_le_pow_right (by omega) hf

theorem small_fixed (hq : Q.IsPrimitive) (hs : S.Monic) (hm : M.Monic)
    (hc : IsCoprime S M) (hd : 2*M.natDegree ≤ D) (T : Finset K[X])
    (ht : ∀ Y ∈ T, Y ∈ progression F S D)
    (hy : ∀ Y ∈ T, M^2 ∣ Q.eval Y)
    (ha : ∀ Y ∈ T, IsCoprime M ((derivative Q).eval Y)) :
    T.card ≤ (Q.natDegree+1)^M.natDegree * Fintype.card K ^ (D-2*M.natDegree) := by
  let B := (P : ↥(primes M)) → ↥(bad Q P.val)
  have local_mem (a : ↥T) (P : ↥(primes M)) : a.val %ₘ P.val ∈ bad Q P.val := by
    obtain ⟨_,hp,hp'⟩ := (mem_primes hm.ne_zero).mp P.property
    refine Finset.mem_filter.mpr ⟨short_mod hp _,?_⟩
    apply (dvd_iff_dvd_of_dvd_sub ((dvd_modByMonic_sub a.val P.val).trans
      (sub_dvd_eval_sub _ _ Q))).mpr
    exact hp'.trans ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans (hy a a.property))
  let f : ↥T → B := fun a P => ⟨_,local_mem a P⟩
  have hb : (Finset.univ : Finset B).card ≤ (Q.natDegree+1)^M.natDegree := by
    rw [Finset.card_univ];exact local_choices hq hm
  refine le_trans ?_ (Nat.mul_le_mul_right _ hb)
  rw [← Fintype.card_coe,← Finset.card_univ]
  refine finite_slicing _ _ f (fun _ _ => Finset.mem_univ _) ?_
  intro b _
  let U := Finset.univ.filter (fun a => f a = b)
  rcases U.eq_empty_or_nonempty with hu|⟨a,hu⟩
  · change U.card ≤ _
    rw [hu,Finset.card_empty]
    exact Nat.zero_le _
  have hd' : (M^2).natDegree ≤ D := by rwa [natDegree_pow]
  have hh := residue_card (F:=F) hs (hm.pow 2) hc.pow_right hd' id (fun _ _ => Iff.rfl) a.val
  rw [natDegree_pow] at hh
  rw [← hh]
  refine Finset.card_le_card_of_injOn Subtype.val ?_ (Function.Injective.injOn Subtype.val_injective)
  intro c hc'
  refine Finset.mem_filter.mpr ⟨ht c c.property,lift_unique hm.ne_zero (hy a a.property)
    (hy c c.property) (ha a a.property) ?_⟩
  intro P hp
  have e := (Finset.mem_filter.mp hc').2.trans (Finset.mem_filter.mp hu).2.symm
  exact (mod_iff ((mem_primes hm.ne_zero).mp hp).2.1).mp
    (congrArg Subtype.val (congrFun e ⟨P,hp⟩))

end CP20.Separation
