import GreavesDiscreteSignCore
import GreavesActualSignSplit

open Set Finset Real
open scoped BigOperators Nat.Prime

namespace GreavesMertens

noncomputable def packetWeight {P : Type*} (w : P → ℝ) (A : Finset P) := ∏ p ∈ A, w p

/-- An unordered pair carries at most the ordered-pair mass. -/
theorem pair_packet_weight_le_square (S : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p) :
    (∑ T ∈ S.powersetCard 2, packetWeight w T) ≤ (∑ p ∈ S, w p)^2 := by
  classical
  let rep (T : Finset ℕ) : ℕ × ℕ := if h : T.card = 2 then
    let hc := (Finset.card_eq_two.mp h)
    ⟨hc.choose,hc.choose_spec.choose⟩ else ⟨0,0⟩
  have hrep (T : Finset ℕ) (hT : T ∈ S.powersetCard 2) :
      T = {(rep T).1,(rep T).2} ∧ (rep T).1 ≠ (rep T).2 := by
    have hc := (Finset.mem_powersetCard.mp hT).2
    unfold rep
    rw [dite_eq_left hc]
    exact ⟨(Finset.card_eq_two.mp hc).choose_spec.choose_spec.2,
      (Finset.card_eq_two.mp hc).choose_spec.choose_spec.1⟩
  have hinj : Set.InjOn rep (S.powersetCard 2) := by
    intro T hT V hV h
    exact ((hrep T hT).1.trans (congrArg (fun q : ℕ × ℕ => ({q.1,q.2}:Finset ℕ)) h)).trans (hrep V hV).1.symm
  have hsub : (S.powersetCard 2).image rep ⊆ S ×ˢ S := by
    intro p hp
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hp
    have hTS := (Finset.mem_powersetCard.mp hT).1
    have hre := (hrep T hT).1
    have h₁ := (congrArg (fun A : Finset ℕ => (rep T).1 ∈ A) hre).mpr
      (Finset.mem_insert_self _ _)
    have h₂ := (congrArg (fun A : Finset ℕ => (rep T).2 ∈ A) hre).mpr
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact Finset.mem_product.mpr ⟨hTS h₁,hTS h₂⟩
  calc
    _ = ∑ T ∈ S.powersetCard 2, w (rep T).1*w (rep T).2 := by
      apply Finset.sum_congr rfl
      intro T hT
      unfold packetWeight
      conv_lhs => rw [(hrep T hT).1,Finset.prod_pair (hrep T hT).2]
    _ = ∑ p ∈ (S.powersetCard 2).image rep, w p.1*w p.2 :=
      (Finset.sum_image (f:=fun p : ℕ × ℕ => w p.1*w p.2) hinj).symm
    _ ≤ ∑ p ∈ S ×ˢ S, w p.1*w p.2 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp _ => mul_nonneg (hw _ (Finset.mem_product.mp hp).1) (hw _ (Finset.mem_product.mp hp).2))
    _ = _ := by rw [Finset.sum_product,pow_two]; simp_rw [← Finset.mul_sum,← Finset.sum_mul]

/-- For normalized short packets, only endpoint pairs can contribute
to the positive mass beyond singletons. The upper bound is quadratic
in the endpoint atom mass; the raw correction budget multiplies it. -/
theorem small_multi_positive_bound (x w θ : ℕ → ℝ) (c : Finset ℕ → ℝ)
    (S L J : Finset ℕ) {a B δ : ℝ} (ha : 0 < a) (hB : 12 ≤ B) (hδ₀ : 0 < δ) (hδ : δ ≤ 1/20)
    (hd : Disjoint S L) (hJ : J ⊆ L)
    (hS : ∀ p ∈ S, 0 ≤ x p ∧ x p ≤ 1/2 ∧ 0 ≤ w p)
    (hL : ∀ q ∈ L, 1/2 < x q ∧ x q ≤ 1 ∧ 0 ≤ θ q)
    (hmid : ∀ q ∈ J, 7/20 ≤ 1-x q ∧ 1-x q ≤ 2/5)
    (hmass : a ≤ ∑ q ∈ J, θ q)
    (hlevel : ∀ A ⊆ S ∪ L, 1 < packetSize x A → c A = 0)
    (hsign : ∀ A ⊆ S ∪ L, packetSize x A < B → 1+δ < (A.card:ℝ)-packetSize x A →
      coefficientKernel c A ≤ 0) :
    (∑ T ∈ S.powerset.filter (fun T => 2 ≤ T.card ∧ packetSize x T ≤ B/2),
       packetWeight w T*posPart (coefficientKernel c T)) ≤
      (1/a*(∑ q ∈ J, θ q*posPart (packetCorrection c q ∅))) *
        (∑ p ∈ S.filter (fun p => 1/2-2*δ < x p), w p)^2 := by
  classical
  let F := S.powerset.filter (fun T => 2 ≤ T.card ∧ packetSize x T ≤ B/2)
  let H := S.filter (fun p => 1/2-2*δ < x p)
  let K := 1/a*(∑ q ∈ J, θ q*posPart (packetCorrection c q ∅))
  have hK : 0 ≤ K := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun q hq => mul_nonneg (hL q (hJ hq)).2.2 (le_max_right _ _))
  have hzero (T : Finset ℕ) (hT : T ∈ F) (hcard : 3 ≤ T.card) :
      posPart (coefficientKernel c T) = 0 := by
    obtain ⟨hTS,_,hs⟩ := Finset.mem_filter.mp hT
    have hTS' := Finset.mem_powerset.mp hTS
    have hs₀ := packetSize_le_card_mul x T (a:=1/2) (fun p hp => (hS p (hTS' hp)).2.1)
    have hc : (3:ℝ) ≤ T.card := by exact_mod_cast hcard
    have hsign' := hsign T (hTS'.trans Finset.subset_union_left)
      (by linarith only [hs,hB]) (by linarith only [hδ,hs₀,hc])
    exact max_eq_right hsign'
  have hends (T : Finset ℕ) (hT : T ∈ F) (hcard : T.card = 2)
      (hpos : 0 < posPart (coefficientKernel c T)) : ∀ p ∈ T, 1/2-δ ≤ x p := by
    intro p hp
    obtain ⟨hTS,_,hs⟩ := Finset.mem_filter.mp hT
    have hTS' := Finset.mem_powerset.mp hTS
    by_contra hn
    have hpt := lt_of_not_ge hn
    have hc : (T.erase p).card = 1 := by
      rw [Finset.card_erase_of_mem hp,hcard]
    have hs₀ := packetSize_le_card_mul x (T.erase p) (a:=1/2)
      (fun p hp => (hS p (hTS' ((Finset.erase_subset _ _) hp))).2.1)
    rw [hc,Nat.cast_one,one_mul] at hs₀
    have hs₁ : packetSize x (T.erase p)+x p = packetSize x T := Finset.sum_erase_add T x hp
    have hsign' := hsign T (hTS'.trans Finset.subset_union_left) (by linarith only [hs,hB])
      (by rw [hcard]; push_cast; linarith only [hs₀,hs₁,hpt])
    unfold posPart at hpos
    linarith only [(lt_max_iff.mp hpos).resolve_right (by norm_num),hsign']
  have hlocal (T : Finset ℕ) (hT : T ∈ F) (hcard : T.card = 2)
      (hpos : 0 < posPart (coefficientKernel c T)) :
      posPart (coefficientKernel c T) ≤ K := by
    obtain ⟨hTS,_,hs⟩ := Finset.mem_filter.mp hT
    have hTS' := Finset.mem_powerset.mp hTS
    have hbound (q : ℕ) (hq : q ∈ J) :
        posPart (coefficientKernel c T) ≤ posPart (packetCorrection c q ∅) := by
      have hqL := hJ hq
      have hqT : q ∉ T := fun hqT => Finset.disjoint_left.mp hd (hTS' hqT) hqL
      have hfull : insert q T ⊆ S ∪ L := Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_right _ hqL,hTS'.trans Finset.subset_union_left⟩
      have hsU : packetSize x T ≤ 1 := by
        have hh := packetSize_le_card_mul x T (a:=1/2) (fun p hp => (hS p (hTS' hp)).2.1)
        rw [hcard] at hh
        norm_num at hh ⊢
        exact hh
      have hsi : packetSize x (insert q T) = x q+packetSize x T := Finset.sum_insert hqT
      have hc : (insert q T).card = 3 := by rw [Finset.card_insert_of_notMem hqT,hcard]
      have hsign' := hsign (insert q T) hfull (by rw [hsi]; linarith only [hsU,(hL q hqL).2.1,hB])
        (by rw [hsi,hc]; push_cast; linarith only [hsU,(hmid q hq).1,hδ])
      have hqhigh : ∀ p ∈ T, 1-x q < x p := fun p hp =>
        by linarith only [hends T hT hcard hpos p hp,(hmid q hq).2,hδ]
      have he := first_difference_ignores_set x c q ∅ T (by simpa using hqT)
        (fun p hp => by
          rw [Finset.empty_union] at hp
          rcases Finset.mem_insert.mp hp with heq|hp
          · rw [heq]
            linarith only [(hL q hqL).1]
          · exact (hS p (hTS' hp)).1)
        hqhigh (fun A hA => hlevel A (hA.trans (by simpa using hfull)))
      rw [Finset.empty_union] at he
      have hRaw : coefficientKernel c T ≤ packetCorrection c q T := by unfold packetCorrection; linarith only [hsign']
      exact max_le_max (he ▸ hRaw) le_rfl
    have hmul : posPart (coefficientKernel c T)*(∑ q ∈ J, θ q) ≤
          ∑ q ∈ J, θ q*posPart (packetCorrection c q ∅) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun q hq =>
        (mul_comm _ (θ q)).le.trans (mul_le_mul_of_nonneg_left (hbound q hq) (hL q (hJ hq)).2.2)
    have h := (mul_le_mul_of_nonneg_left hmass (show 0 ≤ posPart (coefficientKernel c T)
      from le_max_right _ _)).trans hmul
    change _ ≤ K
    unfold K
    rw [one_div,mul_comm a⁻¹,← div_eq_mul_inv]
    exact (le_div_iff₀ ha).mpr h
  let G := H.powersetCard 2
  have hsupport (T : Finset ℕ) (hT : T ∈ F) (hpos : 0 < posPart (coefficientKernel c T)) : T ∈ G := by
    obtain ⟨hTS,hc,hs⟩ := Finset.mem_filter.mp hT
    have hcard : T.card = 2 := by
      by_contra h
      have hthree : 3 ≤ T.card := by omega
      have h₀ := hzero T hT hthree
      rw [h₀] at hpos
      exact (lt_irrefl _ hpos).elim
    apply Finset.mem_powersetCard.mpr
    refine ⟨fun p hp => Finset.mem_filter.mpr ⟨(Finset.mem_powerset.mp hTS) hp,?_⟩,hcard⟩
    linarith only [hends T hT hcard hpos p hp,hδ₀]
  have hn (T : Finset ℕ) (hT : T ⊆ S) : 0 ≤ packetWeight w T :=
    Finset.prod_nonneg fun p hp => (hS p (hT hp)).2.2
  change (∑ T ∈ F, packetWeight w T*posPart (coefficientKernel c T)) ≤ K*(∑ p ∈ H,w p)^2
  calc
    _ ≤ ∑ T ∈ F, if T ∈ G then packetWeight w T*K else 0 := by
      apply Finset.sum_le_sum
      intro T hT
      by_cases hh : 0 < posPart (coefficientKernel c T)
      · rw [ite_eq_left (hsupport T hT hh)]
        exact mul_le_mul_of_nonneg_left (hlocal T hT ((Finset.mem_powersetCard.mp (hsupport T hT hh)).2) hh)
          (hn T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1))
      · have hh' : posPart (coefficientKernel c T) = 0 := le_antisymm (le_of_not_gt hh) (le_max_right _ _)
        rw [hh',mul_zero]
        split_ifs with ht
        · exact mul_nonneg (hn T (Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1)) hK
        · rfl
    _ ≤ ∑ T ∈ G, packetWeight w T*K := by
      rw [← Finset.sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => (Finset.mem_filter.mp hT).2)
      intro T hT _
      exact mul_nonneg (hn T ((Finset.mem_powersetCard.mp hT).1.trans (Finset.filter_subset _ _))) hK
    _ ≤ _ := by
      rw [← Finset.sum_mul,mul_comm K]
      exact mul_le_mul_of_nonneg_right (pair_packet_weight_le_square H w
        (fun p hp => (hS p (Finset.mem_filter.mp hp).1).2.2)) hK

#print axioms pair_packet_weight_le_square
#print axioms small_multi_positive_bound
end GreavesMertens
