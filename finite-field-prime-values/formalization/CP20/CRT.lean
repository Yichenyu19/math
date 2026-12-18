import CP20.LocalCounts

/-!
# Exact CRT counts, including a non-squarefree or overlapping refinement
-/
noncomputable section
open scoped Classical
open Polynomial
namespace CP20.Classes
open Divisor
variable {K : Type} [Field K] [Fintype K]

theorem crt_count (Q : K[X][X]) {M N : K[X]} (hm : M.Monic)
    (hn : N.Monic) (hc : IsCoprime M N) :
    (allowed Q (M*N)).card = (allowed Q M).card * (allowed Q N).card := by
  let A := short K (M*N).natDegree
  let f : ↥A → ↥(short K M.natDegree) × ↥(short K N.natDegree) :=
    fun y => (⟨y.val %ₘ M,short_mod hm _⟩,⟨y.val %ₘ N,short_mod hn _⟩)
  have hi {Y Z : K[X]} (hy : Y ∈ A) (hz : Z ∈ A)
      (h1 : Y %ₘ M = Z %ₘ M) (h2 : Y %ₘ N = Z %ₘ N) : Y = Z := by
    have h := (mod_iff (hm.mul hn)).mpr (hc.mul_dvd ((mod_iff hm).mp h1) ((mod_iff hn).mp h2))
    rwa [short_mod_eq (hm.mul hn) hy,short_mod_eq (hm.mul hn) hz] at h
  have hb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun y z he => Subtype.ext (hi y.property z.property
      (congrArg (fun v => v.1.val) he) (congrArg (fun v => v.2.val) he)),?_⟩
    simp only [A,Fintype.card_coe,Fintype.card_prod,card_short,hm.natDegree_mul hn,pow_add]
  have ht (Y : K[X]) :
      IsCoprime (M*N) (Q.eval Y) ↔ IsCoprime M (Q.eval (Y %ₘ M)) ∧
        IsCoprime N (Q.eval (Y %ₘ N)) := by
    rw [IsCoprime.mul_left_iff,eval_coprime_iff Q (dvd_modByMonic_sub Y M),
      eval_coprime_iff Q (dvd_modByMonic_sub Y N)]
  rw [← Finset.card_product]
  refine Finset.card_bij (fun Y _ => (Y %ₘ M,Y %ₘ N)) ?_ ?_ ?_
  · intro Y hy
    obtain ⟨h1,h2⟩ := (ht _).mp (Finset.mem_filter.mp hy).2
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨short_mod hm _,h1⟩,
      Finset.mem_filter.mpr ⟨short_mod hn _,h2⟩⟩
  · intro Y hy Z hz he
    exact hi (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hz).1
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  · rintro ⟨U,V⟩ h
    obtain ⟨hu,hv⟩ := Finset.mem_product.mp h
    obtain ⟨hU,hU'⟩ := Finset.mem_filter.mp hu
    obtain ⟨hV,hV'⟩ := Finset.mem_filter.mp hv
    obtain ⟨y,he⟩ := hb.2 (⟨U,hU⟩,⟨V,hV⟩)
    have h1 : y.val %ₘ M = U := congrArg (fun v => v.1.val) he
    have h2 : y.val %ₘ N = V := congrArg (fun v => v.2.val) he
    refine ⟨_,Finset.mem_filter.mpr ⟨y.property,(ht _).mpr ?_⟩,Prod.ext h1 h2⟩
    rw [h1,h2];exact ⟨hU',hV'⟩

theorem allowed_block (Q : K[X][X]) {A : Finset K[X]}
    (ha : ∀ P ∈ A, Irreducible P ∧ P.Monic) :
    (allowed Q (block A)).card = ∏ P ∈ A, (Fintype.card K ^ P.natDegree - nu Q P) := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [block,Finset.prod_empty,allowed,isCoprime_one_left,Finset.filter_true,
      card_short,natDegree_one,pow_zero]
  | @insert P A hP ih =>
    have hh := ha P (Finset.mem_insert_self _ _)
    have hb : ∀ R ∈ A, Irreducible R ∧ R.Monic := fun R h => ha _ (Finset.mem_insert_of_mem h)
    have hc : IsCoprime P (block A) := by
      refine IsCoprime.prod_right fun R hR => hh.1.coprime_iff_not_dvd.mpr fun hd => ?_
      have he := eq_of_monic_of_associated hh.2 (hb R hR).2
        (hh.1.associated_of_dvd (hb R hR).1 hd)
      exact hP (he.symm ▸ hR)
    have hm : (block A).Monic := monic_prod_of_monic _ _ fun R h => (hb R h).2
    have hn := allowed_add_nu Q hh.1
    rw [show block (insert P A) = P*block A from Finset.prod_insert hP,
      crt_count Q hh.2 hm hc,ih hb,Finset.prod_insert hP,
      show (allowed Q P).card = Fintype.card K ^ P.natDegree - nu Q P by omega]

def localProduct (Q : K[X][X]) (S T : K[X]) : ℕ :=
  ∏ P ∈ primes T with ¬ P ∣ S, (Fintype.card K ^ P.natDegree - nu Q P)

theorem fresh_count (Q : K[X][X]) (S : K[X]) {T : K[X]} (ht : T.Monic) :
    (allowed Q (fresh S T)).card = localProduct Q S T := by
  refine allowed_block Q fun P hp => ?_
  obtain ⟨hi,hm,_⟩ := (mem_primes ht.ne_zero).mp (Finset.mem_filter.mp hp).1
  exact ⟨hi,hm⟩

theorem localProduct_pos {Q : K[X][X]} (hq : Q.IsPrimitive) (hs : Q.natDegree < Fintype.card K)
    (S : K[X]) {T : K[X]} (ht : T.Monic) : 0 < localProduct Q S T := by
  refine Finset.prod_pos fun P hp => ?_
  obtain ⟨hi,hm,_⟩ := (mem_primes ht.ne_zero).mp (Finset.mem_filter.mp hp).1
  exact Nat.sub_pos_of_lt (((nu_bound hq hm hi).trans_lt hs).trans_le
    (Nat.le_self_pow hi.natDegree_pos.ne' (Fintype.card K)))

end CP20.Classes
