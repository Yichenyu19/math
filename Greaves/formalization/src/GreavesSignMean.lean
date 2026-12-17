import GreavesNontrivialSign

open Finset Real
open scoped BigOperators Nat.Prime

namespace GreavesMertens

private theorem packet_union_sum {P : Type*} [DecidableEq P] (S L : Finset P)
    (hd : Disjoint S L) (f : Finset P → ℝ) :
    (∑ T ∈ (S ∪ L).powerset, f T) =
      ∑ A ∈ S.powerset, ∑ Q ∈ L.powerset, f (A ∪ Q) := by
  classical
  have hprod : (∑ v ∈ S.powerset ×ˢ L.powerset, f (v.1 ∪ v.2)) =
      ∑ A ∈ S.powerset, ∑ Q ∈ L.powerset, f (A ∪ Q) := Finset.sum_product ..
  rw [← hprod]
  let pre (T : Finset P) := (T ∩ S,T ∩ L)
  let post (v : Finset P × Finset P) := v.1 ∪ v.2
  have hpre T (hT : T ∈ (S ∪ L).powerset) : post (pre T) = T := by
    have hsub := Finset.mem_powerset.mp hT
    ext p
    simp only [post,pre,Finset.mem_union,Finset.mem_inter]
    constructor
    · tauto
    · intro hp
      have hh := Finset.mem_union.mp (hsub hp)
      tauto
  have hpost v (hv : v ∈ S.powerset ×ˢ L.powerset) : pre (post v) = v := by
    obtain ⟨hS,hL⟩ := Finset.mem_product.mp hv
    have hS' := Finset.mem_powerset.mp hS
    have hL' := Finset.mem_powerset.mp hL
    apply Prod.ext
    · ext p
      simp only [pre,post,Finset.mem_inter,Finset.mem_union]
      constructor
      · rintro ⟨h|h,hp⟩
        · exact h
        · exact False.elim (Finset.disjoint_left.mp hd hp (hL' h))
      · intro h
        exact ⟨Or.inl h,hS' h⟩
    · ext p
      simp only [pre,post,Finset.mem_inter,Finset.mem_union]
      constructor
      · rintro ⟨h|h,hp⟩
        · exact False.elim (Finset.disjoint_left.mp hd (hS' h) hp)
        · exact h
      · intro h
        exact ⟨Or.inr h,hL' h⟩
  refine Finset.sum_nbij' pre post ?_ ?_ hpre hpost ?_
  · intro T hT
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,Finset.mem_powerset.mpr Finset.inter_subset_right⟩
  · intro v hv
    obtain ⟨hS,hL⟩ := Finset.mem_product.mp hv
    exact Finset.mem_powerset.mpr
      (Finset.union_subset_union (Finset.mem_powerset.mp hS) (Finset.mem_powerset.mp hL))
  · intro T hT
    change f T = f (post (pre T))
    rw [hpre T hT]

private theorem mass_powerset {P : Type*} [DecidableEq P] (L : Finset P) (w : P → ℝ) :
    (∑ Q ∈ L.powerset, packetWeight w Q) = ∏ q ∈ L, (1+w q) := by
  have h := Finset.prod_add w (fun _ => (1:ℝ)) (s:=L)
  simp only [Finset.prod_const_one,mul_one] at h
  simpa only [packetWeight,add_comm] using h.symm

private theorem mass_powerset_inclusion {P : Type*} [DecidableEq P]
    (L : Finset P) (θ : P → ℝ) (q : P) (hq : q ∈ L) (hθ : θ q < 1) :
    (∑ Q ∈ L.powerset.filter (fun Q => q ∈ Q), packetWeight (fun p => θ p/(1-θ p)) Q) =
      θ q*(∏ p ∈ L, (1+θ p/(1-θ p))) := by
  classical
  let w p := θ p/(1-θ p)
  let R := L.erase q
  have hqR : q ∉ R := Finset.notMem_erase _ _
  have hL : insert q R = L := Finset.insert_erase hq
  change (∑ Q ∈ L.powerset.filter (fun Q => q ∈ Q), packetWeight w Q) =
    θ q * ∏ p ∈ L, (1+w p)
  rw [Finset.sum_filter,← hL,Finset.sum_powerset_insert hqR]
  have hn : (∑ T ∈ R.powerset, if q ∈ T then packetWeight w T else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro T hT
    exact ite_eq_right (fun hp => hqR (Finset.mem_powerset.mp hT hp))
  have hq' : ∀ T ∈ R.powerset, packetWeight w (insert q T) = w q*packetWeight w T := by
    intro T hT
    exact Finset.prod_insert (fun hp => hqR (Finset.mem_powerset.mp hT hp))
  simp only [Finset.mem_insert_self,ite_true,hn,zero_add,Finset.prod_insert hqR]
  have he : w q = θ q*(1+w q) := by
    dsimp [w]
    field_simp [show 1-θ q ≠ 0 by linarith]
    ring
  calc
    _ = w q*∑ T ∈ R.powerset, packetWeight w T := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      exact hq' T hT
    _ = _ := by
      rw [mass_powerset]
      calc
        _ = (θ q*(1+w q))*(∏ p ∈ R, (1+w p)) := congrArg (·*(∏ p ∈ R, (1+w p))) he
        _ = _ := by ring

private theorem weighted_affine_large_expectation {P : Type*} [DecidableEq P]
    (L : Finset P) (θ g : P → ℝ) (u : ℝ) (hθ : ∀ q ∈ L, θ q < 1) :
    (∑ Q ∈ L.powerset, packetWeight (fun p => θ p/(1-θ p)) Q*(u-∑ q ∈ Q, g q)) =
      (∏ p ∈ L, (1+θ p/(1-θ p)))*(u-∑ q ∈ L, θ q*g q) := by
  classical
  let w p := θ p/(1-θ p)
  let Z := ∏ p ∈ L, (1+w p)
  change (∑ Q ∈ L.powerset, packetWeight w Q*(u-∑ q ∈ Q, g q)) = Z*(u-∑ q ∈ L, θ q*g q)
  simp_rw [mul_sub,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,mass_powerset]
  have hweighted : (∑ Q ∈ L.powerset, packetWeight w Q*∑ q ∈ Q, g q) =
      Z * ∑ q ∈ L, θ q*g q := by
    calc
      _ = ∑ Q ∈ L.powerset, ∑ q ∈ L, if q ∈ Q then packetWeight w Q*g q else 0 := by
        apply Finset.sum_congr rfl
        intro Q hQ
        rw [← Finset.sum_filter,Finset.mul_sum]
        congr 1
        ext p
        simp only [Finset.mem_filter]
        exact ⟨fun hp => ⟨Finset.mem_powerset.mp hQ hp,hp⟩,And.right⟩
      _ = ∑ q ∈ L, ∑ Q ∈ L.powerset, if q ∈ Q then packetWeight w Q*g q else 0 := Finset.sum_comm
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro q hq
        rw [← Finset.sum_filter,← Finset.sum_mul,mass_powerset_inclusion L θ q hq (hθ q hq)]
        unfold Z w
        ring
  rw [hweighted]

/-- This is the unnormalized independent Bernoulli expectation on
the actual set of all small and large labels. Its positive scalar
factor cancels in the violating mean inequality. -/
theorem independent_sign_mean (x θ : ℕ → ℝ) (c : Finset ℕ → ℝ) (S L : Finset ℕ) {α : ℝ}
    (hα : 0 ≤ α) (hd : Disjoint S L) (hx : ∀ p ∈ S ∪ L, 0 ≤ x p)
    (hL : ∀ q ∈ L, 1/2 < x q)
    (hθ : ∀ q ∈ S ∪ L, 0 ≤ θ q ∧ θ q < 1)
    (hlevel : ∀ A ⊆ S ∪ L, 1 < packetSize x A → c A = 0)
    (hnorm : packetNorm S (odds θ) (coefficientKernel c)+correctionNorm S L (odds θ) θ c = 1)
    (hviolate : -α*packetNorm (S ∪ L) (odds θ) (coefficientKernel c) ≤
      smallKernelMean (S ∪ L) (odds θ) c) :
    -α ≤ smallKernelMean S (odds θ) c-correctionMean S L (odds θ) θ c := by
  classical
  let w := odds θ
  let Z := ∏ p ∈ L, (1+w p)
  let W := coefficientKernel c
  let C := packetCorrection c
  have hw (p : ℕ) (hp : p ∈ S ∪ L) : 0 ≤ w p :=
    div_nonneg (hθ p hp).1 (sub_nonneg.mpr (hθ p hp).2.le)
  have hZ : 0 < Z := Finset.prod_pos fun p hp => by linarith [hw p (Finset.mem_union_right _ hp)]
  have hsplit (T Q : Finset ℕ) (hT : T ∈ S.powerset) (hQ : Q ∈ L.powerset) :
      W (T ∪ Q) = W T-∑ q ∈ Q, C q T :=
    coefficient_kernel_large_split x c T L (hd.mono_left (Finset.mem_powerset.mp hT))
      (fun p hp => hx p (Finset.union_subset_union (Finset.mem_powerset.mp hT) Finset.Subset.rfl hp))
      hL (fun A hA => hlevel A (hA.trans
        (Finset.union_subset_union (Finset.mem_powerset.mp hT) Finset.Subset.rfl))) Q (Finset.mem_powerset.mp hQ)
  have hwt (T Q : Finset ℕ) (hT : T ∈ S.powerset) (hQ : Q ∈ L.powerset) :
      packetWeight w (T ∪ Q) = packetWeight w T*packetWeight w Q :=
    Finset.prod_union (hd.mono (Finset.mem_powerset.mp hT) (Finset.mem_powerset.mp hQ))
  have hZmean : smallKernelMean (S ∪ L) w c =
      Z*(smallKernelMean S w c-correctionMean S L w θ c) := by
    unfold smallKernelMean
    rw [packet_union_sum S L hd]
    calc
      _ = ∑ T ∈ S.powerset, packetWeight w T*
          (Z*(W T-∑ q ∈ L, θ q*C q T)) := by
        apply Finset.sum_congr rfl
        intro T hT
        have hh : (∑ Q ∈ L.powerset, packetWeight w Q*(W T-∑ q ∈ Q, C q T)) =
            Z*(W T-∑ q ∈ L, θ q*C q T) :=
          weighted_affine_large_expectation L θ (fun q => C q T) (W T)
            (fun q hq => (hθ q (Finset.mem_union_right _ hq)).2)
        rw [← hh,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro Q hQ
        rw [hwt T Q hT hQ,show coefficientKernel c (T ∪ Q) = W (T ∪ Q) from rfl,hsplit T Q hT hQ]
        ring
      _ = _ := by
        unfold correctionMean
        simp_rw [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro T _
          ring
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q _
          apply Finset.sum_congr rfl
          intro T _
          ring
  have habs : packetNorm (S ∪ L) w W ≤ Z*(packetNorm S w W+correctionNorm S L w θ c) := by
    unfold packetNorm
    rw [packet_union_sum S L hd]
    calc
      _ ≤ ∑ T ∈ S.powerset, ∑ Q ∈ L.powerset, (packetWeight w T*packetWeight w Q)*
          (|W T|+∑ q ∈ Q, |C q T|) := by
        apply Finset.sum_le_sum
        intro T hT
        apply Finset.sum_le_sum
        intro Q hQ
        rw [hwt T Q hT hQ,hsplit T Q hT hQ]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Finset.prod_nonneg (fun p hp =>
          hw p (Finset.mem_union_left _ (Finset.mem_powerset.mp hT hp))))
          (Finset.prod_nonneg (fun p hp => hw p (Finset.mem_union_right _ (Finset.mem_powerset.mp hQ hp)))))
        exact (abs_sub _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ = ∑ T ∈ S.powerset,
          packetWeight w T*(Z*(|W T|+∑ q ∈ L, θ q*|C q T|)) := by
        apply Finset.sum_congr rfl
        intro T hT
        have hh : (∑ Q ∈ L.powerset, packetWeight w Q*(|W T|+∑ q ∈ Q, |C q T|)) =
            Z*(|W T|+∑ q ∈ L, θ q*|C q T|) := by
          rw [show Z = ∏ p ∈ L, (1+θ p/(1-θ p)) from rfl,
            show w = (fun p => θ p/(1-θ p)) from rfl]
          simpa only [mul_neg,Finset.sum_neg_distrib,sub_neg_eq_add] using
            weighted_affine_large_expectation L θ (fun q => -|C q T|) |W T|
              (fun q hq => (hθ q (Finset.mem_union_right _ hq)).2)
        rw [← hh,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro Q _
        ring
      _ = _ := by
        unfold correctionNorm packetNorm
        simp_rw [mul_add,Finset.sum_add_distrib,Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro T _
          ring
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro q _
          apply Finset.sum_congr rfl
          intro T _
          ring
  rw [hnorm,mul_one] at habs
  have hh := (mul_le_mul_of_nonpos_left habs (show -α ≤ 0 by linarith only [hα])).trans hviolate
  rw [hZmean] at hh
  exact (le_of_mul_le_mul_left (by simpa only [mul_comm Z (-α)] using hh) hZ)

#print axioms independent_sign_mean
end GreavesMertens

#print axioms GreavesMertens.packet_union_sum

#print axioms GreavesMertens.mass_powerset

#print axioms GreavesMertens.mass_powerset_inclusion

#print axioms GreavesMertens.weighted_affine_large_expectation
