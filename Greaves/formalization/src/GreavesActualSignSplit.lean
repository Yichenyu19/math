import GreavesStrictSplitTightness
import GreavesRealMobius

open Set Finset Real
open scoped BigOperators Nat.Prime

namespace GreavesMertens

noncomputable def packetSize {P : Type*} (x : P → ℝ) (T : Finset P) := ∑ p ∈ T, x p

noncomputable def packetCorrection {P : Type*} [DecidableEq P]
    (c : Finset P → ℝ) (q : P) (T : Finset P) :=
  coefficientKernel c T - coefficientKernel c (insert q T)

theorem coefficientKernel_mobius {P : Type*} [DecidableEq P] (c : Finset P → ℝ) (A : Finset P) :
    GreavesRealTail.subPacketCoeff (coefficientKernel c) A = c A := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    let m := GreavesRealTail.subPacketCoeff (coefficientKernel c)
    have hA : A ∈ A.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
    have hm := GreavesRealTail.sum_coeff_mobius (coefficientKernel c) A
    change (∑ B ∈ A.powerset, m B) = (∑ B ∈ A.powerset, c B) at hm
    rw [← Finset.sum_erase_add _ _ hA,← Finset.sum_erase_add _ _ hA] at hm
    have hEq : (∑ B ∈ A.powerset.erase A, m B) = ∑ B ∈ A.powerset.erase A, c B := by
      apply Finset.sum_congr rfl
      intro B hB
      obtain ⟨hne,hsub⟩ := Finset.mem_erase.mp hB
      exact ih B (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hsub,hne⟩)
    rw [hEq] at hm
    exact add_left_cancel hm

theorem correction_mobius {P : Type*} [DecidableEq P]
    (c : Finset P → ℝ) (q : P) (A : Finset P) (hq : q ∉ A) :
    GreavesRealTail.subPacketCoeff (packetCorrection c q) A = -c (insert q A) := by
  rw [← coefficientKernel_mobius (fun T => -c (insert q T)) A]
  unfold GreavesRealTail.subPacketCoeff
  apply Finset.sum_congr rfl
  intro T hT
  congr 1
  have hqT : q ∉ T := fun h => hq (Finset.mem_powerset.mp hT h)
  unfold packetCorrection coefficientKernel
  rw [Finset.sum_powerset_insert hqT,Finset.sum_neg_distrib]
  simp only [sub_add_cancel_left]

theorem first_difference_ignores_set {P : Type*} [DecidableEq P]
    (x : P → ℝ) (c : Finset P → ℝ) (q : P) (S T : Finset P)
    (hq : q ∉ S ∪ T) (hx : ∀ p ∈ insert q (S ∪ T), 0 ≤ x p)
    (hT : ∀ p ∈ T, 1-x q < x p)
    (hlevel : ∀ A ⊆ insert q (S ∪ T), 1 < packetSize x A → c A = 0) :
    packetCorrection c q (S ∪ T) = packetCorrection c q S := by
  have hqS : q ∉ S := fun h => hq (Finset.mem_union_left _ h)
  unfold packetCorrection coefficientKernel
  rw [Finset.sum_powerset_insert hq,Finset.sum_powerset_insert hqS]
  simp only [sub_add_cancel_left]
  congr 1
  symm
  apply Finset.sum_subset (Finset.powerset_mono.mpr Finset.subset_union_left)
  intro A hA hAS
  have hsub := Finset.mem_powerset.mp hA
  obtain ⟨p,hpA,hpS⟩ := Finset.not_subset.mp (fun hs => hAS (Finset.mem_powerset.mpr hs))
  have hpT := (Finset.mem_union.mp (hsub hpA)).resolve_left hpS
  have hpq : p ≠ q := fun h => hq (h ▸ hsub hpA)
  have hpair : ({p,q}:Finset P) ⊆ insert q A := by
    simp [Finset.insert_subset_iff,hpA,Finset.mem_insert]
  have hfull : insert q A ⊆ insert q (S ∪ T) := Finset.insert_subset_insert _ hsub
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hpair (f:=x)
    (fun z hz _ => hx _ (hfull hz))
  rw [Finset.sum_pair hpq] at hs
  apply hlevel _ hfull
  unfold packetSize
  linarith only [hs,hT p hpT]

/-- Derive exact affine splitting in large atoms from vanishing
Möbius coefficients of real level at most one. -/
theorem coefficient_kernel_large_split {P : Type*} [DecidableEq P]
    (x : P → ℝ) (c : Finset P → ℝ) (S L : Finset P)
    (hd : Disjoint S L)
    (hx : ∀ p ∈ S ∪ L, 0 ≤ x p)
    (hL : ∀ q ∈ L, 1/2 < x q)
    (hlevel : ∀ A ⊆ S ∪ L, 1 < packetSize x A → c A = 0)
    (Q : Finset P) (hQ : Q ⊆ L) :
    coefficientKernel c (S ∪ Q) = coefficientKernel c S-∑ q ∈ Q, packetCorrection c q S := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert q R hqR ih =>
    have hqL := hQ (Finset.mem_insert_self _ _)
    have hRL : R ⊆ L := (Finset.subset_insert _ _).trans hQ
    have hqS : q ∉ S := fun h => Finset.disjoint_left.mp hd h hqL
    have hq : q ∉ S ∪ R := fun h => (Finset.mem_union.mp h).elim hqS hqR
    have hsub : insert q (S ∪ R) ⊆ S ∪ L := Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_right _ hqL,Finset.union_subset_union Finset.Subset.rfl hRL⟩
    have he := first_difference_ignores_set x c q S R hq (fun p hp => hx p (hsub hp))
      (fun p hp => by linarith only [hL q hqL,hL p (hRL hp)])
      (fun A hA => hlevel A (hA.trans hsub))
    rw [show S ∪ insert q R = insert q (S ∪ R) by ext p; simp,Finset.sum_insert hqR]
    change coefficientKernel c (S ∪ R)-coefficientKernel c (insert q (S ∪ R)) =
      packetCorrection c q S at he
    linarith only [he,ih hRL]

theorem packetSize_union_of_disjoint {P : Type*} [DecidableEq P] (x : P → ℝ)
    {S T : Finset P} (hd : Disjoint S T) :
    packetSize x (S ∪ T) = packetSize x S+packetSize x T :=
  Finset.sum_union hd

theorem packetSize_le_card_mul {P : Type*} (x : P → ℝ) (S : Finset P) {a : ℝ}
    (h : ∀ p ∈ S, x p ≤ a) : packetSize x S ≤ (S.card : ℝ)*a := by
  unfold packetSize
  simpa only [Finset.sum_const,nsmul_eq_mul] using (Finset.sum_le_sum h)

theorem card_sub_packetSize_eq {P : Type*} (x : P → ℝ) (S : Finset P) :
    (S.card:ℝ)-packetSize x S = ∑ p ∈ S, (1-x p) := by
  simp [packetSize,Finset.sum_sub_distrib]

/-- Sign of a kernel when adding four medium large atoms and one
arbitrary large atom to any small packet below half the size cap. -/
theorem split_sign_four {P : Type*} [DecidableEq P]
    (x : P → ℝ) (c : Finset P → ℝ) (S L J : Finset P) {B δ : ℝ}
    (hd : Disjoint S L) (hJ : J ⊆ L) (hB : 12 ≤ B) (hδ : δ < 1/4)
    (hS : ∀ p ∈ S, 0 ≤ x p ∧ x p ≤ 1/2)
    (hL : ∀ q ∈ L, 1/2 < x q ∧ x q ≤ 1)
    (hmid : ∀ q ∈ J, 7/20 ≤ 1-x q)
    (hsize : packetSize x S ≤ B/2)
    (hlevel : ∀ A ⊆ S ∪ L, 1 < packetSize x A → c A = 0)
    (hsign : ∀ A ⊆ S ∪ L, packetSize x A < B → 1+δ < (A.card:ℝ)-packetSize x A →
      coefficientKernel c A ≤ 0) :
    ∀ q ∈ L, ∀ K ⊆ J, q ∉ K → K.card = 4 →
      coefficientKernel c S ≤ packetCorrection c q S+∑ p ∈ K, packetCorrection c p S := by
  intro q hq K hK hqK hcard
  let Q := insert q K
  have hQL : Q ⊆ L := Finset.insert_subset_iff.mpr ⟨hq,hK.trans hJ⟩
  have hSQ : Disjoint S Q := hd.mono_right hQL
  have hx : ∀ p ∈ S ∪ L, 0 ≤ x p := fun p hp =>
    (Finset.mem_union.mp hp).elim (fun hp => (hS p hp).1) (fun hp => by linarith [(hL p hp).1])
  have hQcard : Q.card = 5 := by rw [show Q = insert q K from rfl,Finset.card_insert_of_notMem hqK,hcard]
  have hsQ : packetSize x Q ≤ 5 := by
    have h := packetSize_le_card_mul x Q (a:=1) (fun p hp => (hL p (hQL hp)).2)
    simpa only [hQcard,Nat.cast_ofNat,mul_one] using h
  have hlQ : (7/5:ℝ) ≤ (Q.card:ℝ)-packetSize x Q := by
    rw [card_sub_packetSize_eq,show Q = insert q K from rfl,Finset.sum_insert hqK]
    have hsum : (7/5:ℝ) ≤ ∑ p ∈ K, (1-x p) := by
      have hh := Finset.sum_le_sum (s:=K) (fun q hq => hmid q (hK hq))
      norm_num [nsmul_eq_mul,hcard] at hh
      simpa [Finset.sum_sub_distrib,hcard] using hh
    linarith only [hsum,(hL q hq).2]
  have hlS : 0 ≤ (S.card:ℝ)-packetSize x S := by
    rw [card_sub_packetSize_eq]
    exact Finset.sum_nonneg fun p hp => by linarith only [(hS p hp).2]
  have hsign' := hsign (S ∪ Q) (Finset.union_subset_union Finset.Subset.rfl hQL)
  rw [packetSize_union_of_disjoint x hSQ,Finset.card_union_of_disjoint hSQ,Nat.cast_add] at hsign'
  have hw := hsign' (by linarith only [hsQ,hsize,hB]) (by linarith only [hlQ,hlS,hδ])
  rw [coefficient_kernel_large_split x c S L hd hx (fun q hq => (hL q hq).1) hlevel Q hQL,
    show Q = insert q K from rfl,Finset.sum_insert hqK] at hw
  linarith only [hw]

/-- Adding m large atoms with β>2/m meets the allowed deficit as
long as m≤B/4; size and cardinality are actual packet sums. -/
theorem split_sign_many {P : Type*} [DecidableEq P]
    (x : P → ℝ) (c : Finset P → ℝ) (S L Z : Finset P) (m : ℕ) {B δ : ℝ}
    (hd : Disjoint S L) (hB : 0 < B) (hδ : δ ≤ 1) (hm : 0 < m) (hmB : (m:ℝ) ≤ B/4)
    (hS : ∀ p ∈ S, 0 ≤ x p ∧ x p ≤ 1/2)
    (hL : ∀ q ∈ L, 1/2 < x q ∧ x q ≤ 1)
    (hbig : ∀ q ∈ L \ Z, 2/(m:ℝ) < 1-x q)
    (hsize : packetSize x S ≤ B/2)
    (hlevel : ∀ A ⊆ S ∪ L, 1 < packetSize x A → c A = 0)
    (hsign : ∀ A ⊆ S ∪ L, packetSize x A < B → 1+δ < (A.card:ℝ)-packetSize x A →
      coefficientKernel c A ≤ 0) :
    ∀ Q ⊆ L \ Z, Q.card = m → coefficientKernel c S ≤ ∑ p ∈ Q, packetCorrection c p S := by
  intro Q hQ hcard
  have hQL := hQ.trans Finset.sdiff_subset
  have hSQ : Disjoint S Q := hd.mono_right hQL
  have hx : ∀ p ∈ S ∪ L, 0 ≤ x p := fun p hp =>
    (Finset.mem_union.mp hp).elim (fun hp => (hS p hp).1) (fun hp => by linarith [(hL p hp).1])
  have hm₀ : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hsQ : packetSize x Q ≤ B/4 := by
    have h := packetSize_le_card_mul x Q (a:=1) (fun p hp => (hL p (hQL hp)).2)
    rw [hcard,mul_one] at h
    exact h.trans hmB
  have hlQ : 2 < (Q.card:ℝ)-packetSize x Q := by
    rw [card_sub_packetSize_eq]
    have hne : Q.Nonempty := Finset.card_pos.mp (hcard ▸ hm)
    have h := Finset.sum_lt_sum_of_nonempty hne (fun p hp => hbig p (hQ hp))
    have he : (∑ _p ∈ Q, 2/(m:ℝ)) = 2 := by
      simp only [Finset.sum_const,nsmul_eq_mul,hcard]
      field_simp [hm₀.ne']
    rwa [he] at h
  have hlS : 0 ≤ (S.card:ℝ)-packetSize x S := by
    rw [card_sub_packetSize_eq]
    exact Finset.sum_nonneg fun p hp => by linarith only [(hS p hp).2]
  have hsign' := hsign (S ∪ Q) (Finset.union_subset_union Finset.Subset.rfl hQL)
  rw [packetSize_union_of_disjoint x hSQ,Finset.card_union_of_disjoint hSQ,Nat.cast_add] at hsign'
  have hw := hsign' (by linarith only [hsQ,hsize,hB]) (by linarith only [hlQ,hlS,hδ])
  rw [coefficient_kernel_large_split x c S L hd hx (fun q hq => (hL q hq).1) hlevel Q hQL] at hw
  linarith only [hw]

#print axioms coefficientKernel_mobius
#print axioms correction_mobius
#print axioms first_difference_ignores_set
#print axioms coefficient_kernel_large_split
#print axioms split_sign_four
#print axioms split_sign_many

end GreavesMertens
