import GreavesMultiPositive

/-! Integrate the finite sign estimates over the small packet measure,
with explicitly separated absolute tail budgets. -/

open Set Finset Real
open scoped BigOperators Nat.Prime

namespace GreavesMertens

noncomputable def packetNorm {P : Type*} (S : Finset P) (w : P → ℝ) (F : Finset P → ℝ) :=
  ∑ T ∈ S.powerset, packetWeight w T * |F T|

noncomputable def correctionNorm {P : Type*} [DecidableEq P]
    (S L : Finset P) (w θ : P → ℝ) (c : Finset P → ℝ) :=
  ∑ q ∈ L, θ q * packetNorm S w (packetCorrection c q)

noncomputable def negativeCorrectionMass {P : Type*} [DecidableEq P]
    (S L : Finset P) (w θ : P → ℝ) (c : Finset P → ℝ) :=
  ∑ q ∈ L, θ q * ∑ T ∈ S.powerset, packetWeight w T * negPart (packetCorrection c q T)

noncomputable def positiveMultipacketMass {P : Type*}
    (S : Finset P) (w : P → ℝ) (c : Finset P → ℝ) :=
  ∑ T ∈ S.powerset.filter (fun T => 2 ≤ T.card), packetWeight w T * posPart (coefficientKernel c T)

noncomputable def absolutePacketTail {P : Type*}
    (S : Finset P) (x w : P → ℝ) (F : Finset P → ℝ) (B : ℝ) :=
  ∑ T ∈ S.powerset.filter (fun T => B < packetSize x T), packetWeight w T*|F T|

noncomputable def absoluteCorrectionTail {P : Type*} [DecidableEq P]
    (S L : Finset P) (x w θ : P → ℝ) (c : Finset P → ℝ) (B : ℝ) :=
  ∑ q ∈ L, θ q * absolutePacketTail S x w (packetCorrection c q) B

private theorem negPart_le_abs (x : ℝ) : negPart x ≤ |x| :=
  max_le (neg_le_abs _) (abs_nonneg _)

private theorem posPart_le_abs (x : ℝ) : posPart x ≤ |x| :=
  max_le (le_abs_self _) (abs_nonneg _)

theorem negative_correction_integrated_bound (x w θ : ℕ → ℝ) (c : Finset ℕ → ℝ)
    (S L J Z : Finset ℕ) {a e H z B δ : ℝ} (m : ℕ)
    (ha : 0 < a) (he : 0 ≤ e) (hea : e ≤ a/16) (hH : 0 ≤ H) (hz : 0 ≤ z)
    (hB : 12 ≤ B) (hδ : δ < 1/4) (hm : 0 < m) (hmB : (m:ℝ) ≤ B/4)
    (hd : Disjoint S L) (hJ : J ⊆ L) (hZ : Z ⊆ L)
    (hS : ∀ p ∈ S, 0 ≤ x p ∧ x p ≤ 1/2 ∧ 0 ≤ w p)
    (hL : ∀ q ∈ L, 1/2 < x q ∧ x q ≤ 1 ∧ 0 ≤ θ q ∧ θ q ≤ e)
    (hmid : ∀ q ∈ J, 7/20 ≤ 1-x q)
    (hbig : ∀ q ∈ L \ Z, 2/(m:ℝ) < 1-x q)
    (hJmass : a ≤ ∑ q ∈ J, θ q) (hLmass : (∑ q ∈ L, θ q) ≤ H)
    (hZmass : (∑ q ∈ Z, θ q) ≤ z)
    (hlevel : ∀ A ⊆ S ∪ L, 1 < packetSize x A → c A = 0)
    (hsign : ∀ A ⊆ S ∪ L, packetSize x A < B → 1+δ < (A.card:ℝ)-packetSize x A →
      coefficientKernel c A ≤ 0)
    (hU : packetNorm S w (coefficientKernel c) ≤ 1)
    (hC : correctionNorm S L w θ c ≤ 1) :
    negativeCorrectionMass S L w θ c ≤
      H/(m:ℝ)+(z+(m:ℝ)*e)*(1+8/a)+absoluteCorrectionTail S L x w θ c (B/2) := by
  classical
  let Q := S.powerset.filter (fun T => packetSize x T ≤ B/2)
  let R := S.powerset.filter (fun T => B/2 < packetSize x T)
  let W := coefficientKernel c
  let C := packetCorrection c
  let s := z+(m:ℝ)*e
  have hs : 0 ≤ s := add_nonneg hz (mul_nonneg (Nat.cast_nonneg _) he)
  have hw (T : Finset ℕ) (hT : T ∈ S.powerset) : 0 ≤ packetWeight w T :=
    Finset.prod_nonneg fun p hp => (hS p ((Finset.mem_powerset.mp hT) hp)).2.2
  have ht (q : ℕ) (hq : q ∈ L) : 0 ≤ θ q := (hL q hq).2.2.1
  have hJpos : (∑ q ∈ J, θ q*∑ T ∈ Q, packetWeight w T*posPart (C q T)) ≤ 1 := by
    refine le_trans ?_ hC
    unfold correctionNorm
    apply le_trans (b:=∑ q ∈ J, θ q * packetNorm S w (C q))
    · apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (ht q (hJ hq))
      unfold packetNorm
      refine (Finset.sum_le_sum (fun T hT => mul_le_mul_of_nonneg_left (posPart_le_abs _)
        (hw T (Finset.mem_filter.mp hT).1))).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun T hT _ => mul_nonneg (hw T hT) (abs_nonneg _))
    · exact Finset.sum_le_sum_of_subset_of_nonneg hJ (fun q hq _ => mul_nonneg (ht q hq)
        (Finset.sum_nonneg (fun T hT => mul_nonneg (hw T hT) (abs_nonneg _))))
  have hUneg : (∑ T ∈ Q, packetWeight w T * negPart (W T)) ≤ 1 := by
    refine le_trans ?_ hU
    unfold packetNorm
    refine (Finset.sum_le_sum (fun T hT => mul_le_mul_of_nonneg_left (negPart_le_abs _)
      (hw T (Finset.mem_filter.mp hT).1))).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun T hT _ => mul_nonneg (hw T hT) (abs_nonneg _))
  have hsplit (q : ℕ) :
      (∑ T ∈ S.powerset, packetWeight w T*negPart (C q T)) =
      (∑ T ∈ Q, packetWeight w T*negPart (C q T))+
      (∑ T ∈ R, packetWeight w T*negPart (C q T)) := by
    symm
    simpa only [Q,R,not_le] using Finset.sum_filter_add_sum_filter_not S.powerset
      (fun T => packetSize x T ≤ B/2) (fun T => packetWeight w T*negPart (C q T))
  have htR : (∑ q ∈ L, θ q*(∑ T ∈ R, packetWeight w T*negPart (C q T))) ≤
      absoluteCorrectionTail S L x w θ c (B/2) := by
    unfold absoluteCorrectionTail absolutePacketTail
    exact Finset.sum_le_sum fun q hq =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T hT =>
        mul_le_mul_of_nonneg_left (negPart_le_abs _) (hw T (Finset.mem_filter.mp hT).1)) (ht q hq)
  have hcQ : (∑ q ∈ L, θ q*∑ T ∈ Q, packetWeight w T*negPart (C q T)) ≤ H/(m:ℝ)+s*(1+8/a) := by
    have heswap : (∑ q ∈ L, θ q*∑ T ∈ Q, packetWeight w T*negPart (C q T)) =
        ∑ T ∈ Q, packetWeight w T * ∑ q ∈ L, θ q*negPart (C q T) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro T _
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [heswap]
    calc
      _ ≤ ∑ T ∈ Q, packetWeight w T*((H/(m:ℝ))*negPart (W T)+
            s*(negPart (W T)+(8/a)*∑ p ∈ J, θ p*posPart (C p T))) := by
        apply Finset.sum_le_sum
        intro T hT
        obtain ⟨hTS,hsize⟩ := Finset.mem_filter.mp hT
        have hsub := Finset.mem_powerset.mp hTS
        have hdis : Disjoint T L := hd.mono_left hsub
        have hlev (A : Finset ℕ) (hA : A ⊆ T ∪ L) := hlevel A (hA.trans (Finset.union_subset_union hsub Finset.Subset.rfl))
        have hsi (A : Finset ℕ) (hA : A ⊆ T ∪ L) := hsign A (hA.trans (Finset.union_subset_union hsub Finset.Subset.rfl))
        have hFour := split_sign_four x c T L J hdis hJ hB hδ
          (fun p hp => ⟨(hS p (hsub hp)).1,(hS p (hsub hp)).2.1⟩)
          (fun q hq => ⟨(hL q hq).1,(hL q hq).2.1⟩) hmid hsize hlev hsi
        have hMany := split_sign_many x c T L Z m hdis (by linarith) (by linarith) hm hmB
          (fun p hp => ⟨(hS p (hsub hp)).1,(hS p (hsub hp)).2.1⟩)
          (fun q hq => ⟨(hL q hq).1,(hL q hq).2.1⟩) hbig hsize hlev hsi
        exact mul_le_mul_of_nonneg_left (negative_correction_mass_bound L J Z θ
          (fun q => C q T) (W T) m hJ hZ ha he hea hm (fun q hq => (hL q hq).2.2)
          hJmass hLmass hZmass hFour hMany) (hw T hTS)
      _ = (H/(m:ℝ))*(∑ T ∈ Q, packetWeight w T*negPart (W T))+
          s*((∑ T ∈ Q, packetWeight w T*negPart (W T))+
            (8/a)*(∑ q ∈ J, θ q*∑ T ∈ Q, packetWeight w T*posPart (C q T))) := by
        have hcomm : (∑ T ∈ Q, packetWeight w T * ∑ q ∈ J, θ q*posPart (C q T)) =
            ∑ q ∈ J, θ q*∑ T ∈ Q, packetWeight w T*posPart (C q T) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q _
          apply Finset.sum_congr rfl
          intro T _
          ring
        rw [← hcomm]
        simp only [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
        apply congrArg₂ (·+·)
        · apply Finset.sum_congr rfl
          intro T _
          ring
        · apply congrArg₂ (·+·)
          · apply Finset.sum_congr rfl
            intro T _
            ring
          · apply Finset.sum_congr rfl
            intro T _
            apply Finset.sum_congr rfl
            intro q _
            ring
      _ ≤ _ := by
        have h₁ := mul_le_mul_of_nonneg_left hUneg (show 0 ≤ H/(m:ℝ) by positivity)
        have h₂ := mul_le_mul_of_nonneg_left hJpos (show 0 ≤ 8/a by positivity)
        have h₃ := mul_le_mul_of_nonneg_left (add_le_add hUneg h₂) hs
        linarith only [h₁,h₃]
  unfold negativeCorrectionMass
  change (∑ q ∈ L, θ q*∑ T ∈ S.powerset, packetWeight w T*negPart (C q T)) ≤ _
  conv_lhs => simp only [hsplit,mul_add,Finset.sum_add_distrib]
  exact add_le_add hcQ htR

theorem positive_multipacket_integrated_bound (x w θ : ℕ → ℝ) (c : Finset ℕ → ℝ)
    (S L J : Finset ℕ) {a B δ : ℝ} (ha : 0 < a) (hB : 12 ≤ B) (hδ₀ : 0 < δ) (hδ : δ ≤ 1/20)
    (hd : Disjoint S L) (hJ : J ⊆ L)
    (hS : ∀ p ∈ S, 0 ≤ x p ∧ x p ≤ 1/2 ∧ 0 ≤ w p)
    (hL : ∀ q ∈ L, 1/2 < x q ∧ x q ≤ 1 ∧ 0 ≤ θ q)
    (hmid : ∀ q ∈ J, 7/20 ≤ 1-x q ∧ 1-x q ≤ 2/5)
    (hmass : a ≤ ∑ q ∈ J, θ q)
    (hlevel : ∀ A ⊆ S ∪ L, 1 < packetSize x A → c A = 0)
    (hsign : ∀ A ⊆ S ∪ L, packetSize x A < B → 1+δ < (A.card:ℝ)-packetSize x A →
      coefficientKernel c A ≤ 0)
    (hC : correctionNorm S L w θ c ≤ 1) :
    positiveMultipacketMass S w c ≤
      (1/a)*(∑ p ∈ S.filter (fun p => 1/2-2*δ < x p), w p)^2+
      absolutePacketTail S x w (coefficientKernel c) (B/2) := by
  classical
  let F := S.powerset.filter (fun T => 2 ≤ T.card)
  let Q := S.powerset.filter (fun T => 2 ≤ T.card ∧ packetSize x T ≤ B/2)
  let R := S.powerset.filter (fun T => B/2 < packetSize x T)
  have hw (T : Finset ℕ) (hT : T ∈ S.powerset) : 0 ≤ packetWeight w T :=
    Finset.prod_nonneg fun p hp => (hS p ((Finset.mem_powerset.mp hT) hp)).2.2
  have hC₀ : ∑ q ∈ J, θ q*posPart (packetCorrection c q ∅) ≤ 1 := by
    refine le_trans ?_ hC
    unfold correctionNorm
    apply le_trans (b:=∑ q ∈ J, θ q*packetNorm S w (packetCorrection c q))
    · apply Finset.sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (hL q (hJ hq)).2.2
      unfold packetNorm
      refine (posPart_le_abs _).trans ?_
      have h := Finset.single_le_sum (f:=fun T => packetWeight w T*|packetCorrection c q T|)
        (fun T hT => mul_nonneg (hw T hT) (abs_nonneg _)) (Finset.empty_mem_powerset S)
      simpa only [packetWeight,Finset.prod_empty,one_mul] using h
    · exact Finset.sum_le_sum_of_subset_of_nonneg hJ (fun q hq _ => mul_nonneg (hL q hq).2.2
        (Finset.sum_nonneg (fun T hT => mul_nonneg (hw T hT) (abs_nonneg _))))
  have hQ := small_multi_positive_bound x w θ c S L J ha hB hδ₀ hδ hd hJ hS hL hmid hmass hlevel hsign
  have hh : (1/a)*(∑ q ∈ J, θ q*posPart (packetCorrection c q ∅)) ≤ 1/a := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hC₀ (show 0 ≤ 1/a by positivity)
  have hQ' := hQ.trans (mul_le_mul_of_nonneg_right hh (sq_nonneg _))
  have heq : F.filter (fun T => packetSize x T ≤ B/2) = Q := by
    ext T; simp only [F,Q,Finset.mem_filter]; tauto
  have hs3 : F.filter (fun T => ¬packetSize x T ≤ B/2) ⊆ R := by
    intro T hT
    simp only [F,R,Finset.mem_filter,not_le] at hT ⊢
    tauto
  change (∑ T ∈ F, packetWeight w T*posPart (coefficientKernel c T)) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not F (fun T => packetSize x T ≤ B/2),heq]
  apply add_le_add hQ'
  calc
    _ ≤ ∑ T ∈ F.filter (fun T => ¬packetSize x T ≤ B/2), packetWeight w T*|coefficientKernel c T| :=
      Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_left (posPart_le_abs _)
        (hw T (Finset.mem_filter.mp (hs3 hT)).1)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs3
      (fun T hT _ => mul_nonneg (hw T (Finset.mem_filter.mp hT).1) (abs_nonneg _))

#print axioms negative_correction_integrated_bound
#print axioms positive_multipacket_integrated_bound
end GreavesMertens

#print axioms GreavesMertens.negPart_le_abs

#print axioms GreavesMertens.posPart_le_abs
