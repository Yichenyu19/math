import GreavesMarginTransport

/-! A genuinely violating Bernoulli kernel has a strictly positive
split norm. Rescaling it yields the actual normalized prelimit data. -/
noncomputable section
namespace GreavesMertens
open Finset Filter GreavesPacketLaw GreavesReserves
open scoped BigOperators Topology
set_option maxHeartbeats 2200000

def reciprocalNat (p : ℕ) : ℝ := 1/(p : ℝ)

theorem reciprocalNat_pos {p : ℕ} (hp : p.Prime) : 0 < reciprocalNat p :=
  one_div_pos.mpr (Nat.cast_pos.mpr hp.pos)

theorem reciprocalNat_lt_one {p : ℕ} (hp : p.Prime) : reciprocalNat p < 1 := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact (div_lt_one (by linarith : (0:ℝ) < p)).mpr (by linarith)

theorem odds_reciprocalNat_pos {p : ℕ} (hp : p.Prime) : 0 < odds reciprocalNat p :=
  div_pos (reciprocalNat_pos hp) (sub_pos.mpr (reciprocalNat_lt_one hp))

theorem packetWeight_pos_of {Q : Finset ℕ} {T : Finset ℕ} (hQ : ∀ q ∈ Q,q.Prime)
    (hT : T ⊆ Q) : 0 < packetWeight (odds reciprocalNat) T :=
  prod_pos fun q hq => odds_reciprocalNat_pos (hQ q (hT hq))

theorem positive_split_norm_of_violation
    (X Y : Finset ℕ) (x : ℕ → ℝ) (c : Finset ℕ → ℝ) (α : ℝ)
    (hD : Disjoint X Y) (hQ : ∀ p ∈ X ∪ Y,p.Prime)
    (hx : ∀ p ∈ X ∪ Y, 0 ≤ x p) (hy : ∀ p ∈ Y, 1/2 < x p)
    (hLevel : ∀ A ⊆ X ∪ Y, 1 < packetSize x A → c A = 0)
    (hBad : -α*packetNorm (X ∪ Y) (odds reciprocalNat) (coefficientKernel c) <
      smallKernelMean (X ∪ Y) (odds reciprocalNat) c) :
    0 < packetNorm X (odds reciprocalNat) (coefficientKernel c) +
      correctionNorm X Y (odds reciprocalNat) reciprocalNat c := by
  let w := odds reciprocalNat
  have hX : X ⊆ X ∪ Y := subset_union_left
  have hY : Y ⊆ X ∪ Y := subset_union_right
  have hN (F : Finset ℕ → ℝ) : 0 ≤ packetNorm X w F :=
    sum_nonneg fun T hT => mul_nonneg
      (packetWeight_pos_of hQ ((mem_powerset.mp hT).trans hX)).le (abs_nonneg _)
  have hC : 0 ≤ correctionNorm X Y w reciprocalNat c :=
    sum_nonneg fun q hq => mul_nonneg (reciprocalNat_pos (hQ q (hY hq))).le (hN _)
  by_contra! hz
  have hU0 : packetNorm X w (coefficientKernel c) = 0 := by linarith only [hz,hC,hN (coefficientKernel c)]
  have hC0 : correctionNorm X Y w reciprocalNat c = 0 := by
    linarith only [hz,hC,hN (coefficientKernel c)]
  have hN0 (F : Finset ℕ → ℝ) (hF : packetNorm X w F = 0) (T : Finset ℕ) (hT : T ⊆ X) :
      F T = 0 := by
    have hh : packetWeight w T * |F T| ≤ packetNorm X w F :=
      single_le_sum (fun A hA => mul_nonneg
        (packetWeight_pos_of hQ ((mem_powerset.mp hA).trans hX)).le (abs_nonneg _)) (mem_powerset.mpr hT)
    have hP := packetWeight_pos_of hQ (hT.trans hX)
    rw [hF] at hh
    by_contra hne
    exact not_lt_of_ge hh (mul_pos hP (abs_pos.mpr hne))
  have hCzero (q : ℕ) (hq : q ∈ Y) : packetNorm X w (packetCorrection c q) = 0 := by
    have hh : reciprocalNat q * packetNorm X w (packetCorrection c q) ≤ correctionNorm X Y w reciprocalNat c :=
      single_le_sum (fun p hp => mul_nonneg (reciprocalNat_pos (hQ p (hY hp))).le (hN _)) hq
    rw [hC0] at hh
    exact le_antisymm (nonpos_of_mul_nonpos_right hh (reciprocalNat_pos (hQ q (hY hq)))) (hN _)
  have hW (T : Finset ℕ) (hT : T ⊆ X ∪ Y) : coefficientKernel c T = 0 := by
    let S := T ∩ X
    let L := T ∩ Y
    have hs : S ⊆ X := inter_subset_right
    have hl : L ⊆ Y := inter_subset_right
    have he : S ∪ L = T := by rw [← inter_union_distrib_left,inter_eq_left.mpr hT]
    have h := coefficient_kernel_large_split x c S Y (hD.mono_left hs)
      (fun p hp => hx p (union_subset_union hs Subset.rfl hp)) hy
      (fun A hA => hLevel A (hA.trans (union_subset_union hs Subset.rfl))) L hl
    rw [he,hN0 _ hU0 S hs] at h
    rw [h,sum_eq_zero (fun q hq => hN0 _ (hCzero q (hl hq)) S hs),sub_zero]
  have hNorm0 : packetNorm (X ∪ Y) w (coefficientKernel c) = 0 :=
    sum_eq_zero fun T hT => by rw [hW T (mem_powerset.mp hT),abs_zero,mul_zero]
  have hMean0 : smallKernelMean (X ∪ Y) w c = 0 :=
    sum_eq_zero fun T hT => by rw [hW T (mem_powerset.mp hT),mul_zero]
  change -α*packetNorm (X ∪ Y) w (coefficientKernel c) < smallKernelMean (X ∪ Y) w c at hBad
  norm_num [hNorm0,hMean0] at hBad

theorem coefficientKernel_div (c : Finset ℕ → ℝ) (N : ℝ) (T : Finset ℕ) :
    coefficientKernel (fun A => c A/N) T = coefficientKernel c T/N := by
  unfold coefficientKernel
  rw [sum_div]

theorem correctionNorm_div (X Y : Finset ℕ) (w θ : ℕ → ℝ) (c : Finset ℕ → ℝ) {N : ℝ}
    (hN : 0 ≤ N) :
    correctionNorm X Y w θ (fun A => c A/N) = correctionNorm X Y w θ c/N := by
  unfold correctionNorm packetNorm packetCorrection
  simp only [coefficientKernel_div,← sub_div,abs_div,abs_of_nonneg hN,← mul_div_assoc,← sum_div]

theorem packetNorm_kernel_div (Q : Finset ℕ) (w : ℕ → ℝ) (c : Finset ℕ → ℝ) {N : ℝ}
    (hN : 0 ≤ N) :
    packetNorm Q w (coefficientKernel (fun A => c A/N)) =
      packetNorm Q w (coefficientKernel c)/N := by
  unfold packetNorm
  simp only [coefficientKernel_div,abs_div,abs_of_nonneg hN,← mul_div_assoc,← sum_div]

theorem smallKernelMean_div (Q : Finset ℕ) (w : ℕ → ℝ) (c : Finset ℕ → ℝ) (N : ℝ) :
    smallKernelMean Q w (fun A => c A/N) = smallKernelMean Q w c/N := by
  unfold smallKernelMean
  simp only [coefficientKernel_div,← mul_div_assoc,← sum_div]

def NormalizedReciprocalDefect (D h B δ α : ℝ) (S : Finset ℕ) (c : Finset ℕ → ℝ) : Prop :=
  let X := smallPrimes D S ∅
  let Y := largePrimes D S ∅
  let w := odds reciprocalNat
  PrimeSignData D h B δ S ∅ reciprocalNat c ∧
  packetNorm X w (coefficientKernel c)+correctionNorm X Y w reciprocalNat c = 1 ∧
  -α ≤ smallKernelMean X w c-correctionMean X Y w reciprocalNat c

theorem normalize_failed_reciprocal_margin {D : ℕ} (hD : 1 < D)
    (h B δ α : ℝ) (hα : 0 ≤ α)
    (S : Finset ℕ) (hS : S ⊆ Nat.primesLE ⌊(D : ℝ)^h⌋₊)
    (hfail : ¬ SignedPacketMargin (logSize (D : ℝ) : ↥(Nat.primesLE D \ S) → ℝ) recipAtom B δ α) :
    ∃ c, NormalizedReciprocalDefect D h B δ α S c := by
  classical
  let Q := Nat.primesLE D \ S
  let X := smallPrimes (D : ℝ) S ∅
  let Y := largePrimes (D : ℝ) S ∅
  let w := odds reciprocalNat
  have hR : retainedPrimes (D : ℝ) S ∅ = Q := by simp [retainedPrimes,Q]
  have hU : X ∪ Y = Q := (split_primes_union _ _ _).trans hR
  have hdis : Disjoint X Y := split_primes_disjoint _ _ _
  have hP (p : ℕ) (hp : p ∈ Q) : p.Prime := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hD' : (1 : ℝ) < D := by exact_mod_cast hD
  have hX (p : ℕ) (hp : p ∈ X ∪ Y) : 0 ≤ primePosition (D : ℝ) p :=
    (position_retained_bounds hD' S ∅ (by simpa only [← split_primes_union] using hp)).1
  have hY (p : ℕ) (hp : p ∈ Y) : 1/2 < primePosition (D : ℝ) p := (mem_filter.mp hp).2
  have hθ (p : ℕ) (hp : p ∈ X ∪ Y) : 0 ≤ reciprocalNat p ∧ reciprocalNat p < 1 :=
    ⟨(reciprocalNat_pos (hP p (hU ▸ hp))).le,reciprocalNat_lt_one (hP p (hU ▸ hp))⟩
  unfold SignedPacketMargin at hfail
  push Not at hfail
  obtain ⟨a,hSign,hBad⟩ := hfail
  let c := nativeMarginCoefficient a
  obtain ⟨hL,hSg,hBd⟩ := native_signed_margin_counterexample hP a hSign hBad
  change -α*packetNorm Q w (coefficientKernel c) < smallKernelMean Q w c at hBd
  let N := packetNorm X w (coefficientKernel c)+correctionNorm X Y w reciprocalNat c
  have hN : 0 < N := positive_split_norm_of_violation X Y (primePosition (D : ℝ)) c α hdis
    (fun p hp => hP p (hU ▸ hp)) hX hY (by simpa only [hU] using hL) (by simpa only [hU] using hBd)
  let c' := fun A => c A/N
  have hnorm : packetNorm X w (coefficientKernel c')+correctionNorm X Y w reciprocalNat c' = 1 := by
    unfold c'
    rw [packetNorm_kernel_div _ _ _ hN.le,correctionNorm_div _ _ _ _ _ hN.le,← add_div]
    exact div_self hN.ne'
  have hNorm (F : Finset ℕ → ℝ) : 0 ≤ packetNorm X w F :=
    sum_nonneg fun T hT => mul_nonneg
      (packetWeight_pos_of hP (fun p hp => hU ▸ mem_union_left Y (mem_powerset.mp hT hp))).le
      (abs_nonneg _)
  have hCorr : 0 ≤ correctionNorm X Y w reciprocalNat c' :=
    sum_nonneg fun q hq => mul_nonneg (hθ q (mem_union_right X hq)).1 (hNorm _)
  have hLevel' (A : Finset ℕ) (hA : A ⊆ Q) (hAbove : 1 < packetSize (primePosition (D : ℝ)) A) :
      c' A = 0 := by unfold c' c; rw [hL A hA hAbove,zero_div]
  have hSign' (A : Finset ℕ) (hA : A ⊆ Q) (hSize : packetSize (primePosition (D : ℝ)) A < B)
      (hGt : 1+δ < (A.card:ℝ)-packetSize (primePosition (D : ℝ)) A) : coefficientKernel c' A ≤ 0 := by
    unfold c'
    rw [coefficientKernel_div]
    exact div_nonpos_of_nonpos_of_nonneg (hSg A hA hSize hGt) hN.le
  have hBad' : -α*packetNorm Q w (coefficientKernel c') < smallKernelMean Q w c' := by
    unfold c'
    rw [packetNorm_kernel_div _ _ _ hN.le,smallKernelMean_div,← mul_div_assoc]
    exact div_lt_div_of_pos_right hBd hN
  refine ⟨c',⟨hS,by simp,by simpa only [prod_empty] using Real.one_le_rpow hD'.le (by norm_num : (0:ℝ) ≤ 4),?_,?_,?_,?_,?_⟩,hnorm,?_⟩
  · intro p hp
    have hp' := hP p (hR ▸ hp)
    exact ⟨one_div_le_one_div_of_le (Nat.cast_pos.mpr hp'.pos) (by linarith),le_rfl⟩
  · simpa only [hR] using hLevel'
  · simpa only [hR] using hSign'
  · linarith only [hCorr,hnorm]
  · linarith only [hNorm (coefficientKernel c'),hnorm]
  · apply independent_sign_mean (primePosition (D : ℝ)) reciprocalNat c' X Y hα hdis hX hY hθ
      (by simpa only [hU] using hLevel') hnorm
    simpa only [hU] using hBad'.le

theorem positive_general_split_norm_of_violation
    (X Y : Finset ℕ) (x : ℕ → ℝ) (c : Finset ℕ → ℝ) (α : ℝ)
    (hD : Disjoint X Y) (θ : ℕ → ℝ) (hProb : ∀ p ∈ X ∪ Y, 0 < θ p ∧ θ p < 1)
    (hx : ∀ p ∈ X ∪ Y, 0 ≤ x p) (hy : ∀ p ∈ Y, 1/2 < x p)
    (hLevel : ∀ A ⊆ X ∪ Y, 1 < packetSize x A → c A = 0)
    (hBad : -α*packetNorm (X ∪ Y) (odds θ) (coefficientKernel c) <
      smallKernelMean (X ∪ Y) (odds θ) c) :
    0 < packetNorm X (odds θ) (coefficientKernel c) +
      correctionNorm X Y (odds θ) θ c := by
  let w := odds θ
  have hwt {T : Finset ℕ} (hT : T ⊆ X ∪ Y) : 0 < packetWeight w T :=
    prod_pos fun p hp => div_pos (hProb p (hT hp)).1 (sub_pos.mpr (hProb p (hT hp)).2)
  have hX : X ⊆ X ∪ Y := subset_union_left
  have hY : Y ⊆ X ∪ Y := subset_union_right
  have hN (F : Finset ℕ → ℝ) : 0 ≤ packetNorm X w F :=
    sum_nonneg fun T hT => mul_nonneg
      (hwt ((mem_powerset.mp hT).trans hX)).le (abs_nonneg _)
  have hC : 0 ≤ correctionNorm X Y w θ c :=
    sum_nonneg fun q hq => mul_nonneg ((hProb q (hY hq)).1).le (hN _)
  by_contra! hz
  have hU0 : packetNorm X w (coefficientKernel c) = 0 := by linarith only [hz,hC,hN (coefficientKernel c)]
  have hC0 : correctionNorm X Y w θ c = 0 := by
    linarith only [hz,hC,hN (coefficientKernel c)]
  have hN0 (F : Finset ℕ → ℝ) (hF : packetNorm X w F = 0) (T : Finset ℕ) (hT : T ⊆ X) :
      F T = 0 := by
    have hh : packetWeight w T * |F T| ≤ packetNorm X w F :=
      single_le_sum (fun A hA => mul_nonneg
        (hwt ((mem_powerset.mp hA).trans hX)).le (abs_nonneg _)) (mem_powerset.mpr hT)
    have hP := hwt (hT.trans hX)
    rw [hF] at hh
    by_contra hne
    exact not_lt_of_ge hh (mul_pos hP (abs_pos.mpr hne))
  have hCzero (q : ℕ) (hq : q ∈ Y) : packetNorm X w (packetCorrection c q) = 0 := by
    have hh : θ q * packetNorm X w (packetCorrection c q) ≤ correctionNorm X Y w θ c :=
      single_le_sum (fun p hp => mul_nonneg ((hProb p (hY hp)).1).le (hN _)) hq
    rw [hC0] at hh
    exact le_antisymm (nonpos_of_mul_nonpos_right hh ((hProb q (hY hq)).1)) (hN _)
  have hW (T : Finset ℕ) (hT : T ⊆ X ∪ Y) : coefficientKernel c T = 0 := by
    let S := T ∩ X
    let L := T ∩ Y
    have hs : S ⊆ X := inter_subset_right
    have hl : L ⊆ Y := inter_subset_right
    have he : S ∪ L = T := by rw [← inter_union_distrib_left,inter_eq_left.mpr hT]
    have h := coefficient_kernel_large_split x c S Y (hD.mono_left hs)
      (fun p hp => hx p (union_subset_union hs Subset.rfl hp)) hy
      (fun A hA => hLevel A (hA.trans (union_subset_union hs Subset.rfl))) L hl
    rw [he,hN0 _ hU0 S hs] at h
    rw [h,sum_eq_zero (fun q hq => hN0 _ (hCzero q (hl hq)) S hs),sub_zero]
  have hNorm0 : packetNorm (X ∪ Y) w (coefficientKernel c) = 0 :=
    sum_eq_zero fun T hT => by rw [hW T (mem_powerset.mp hT),abs_zero,mul_zero]
  have hMean0 : smallKernelMean (X ∪ Y) w c = 0 :=
    sum_eq_zero fun T hT => by rw [hW T (mem_powerset.mp hT),mul_zero]
  change -α*packetNorm (X ∪ Y) w (coefficientKernel c) < smallKernelMean (X ∪ Y) w c at hBad
  norm_num [hNorm0,hMean0] at hBad


def NormalizedGeneralDefect (D h B δ α : ℝ) (S E : Finset ℕ) (θ : ℕ → ℝ) (c : Finset ℕ → ℝ) : Prop :=
  let X := smallPrimes D S E
  let Y := largePrimes D S E
  let w := odds θ
  PrimeSignData D h B δ S E θ c ∧
  packetNorm X w (coefficientKernel c)+correctionNorm X Y w θ c = 1 ∧
  -α ≤ smallKernelMean X w c-correctionMean X Y w θ c

theorem normalize_failed_general_margin {D : ℕ} (hD : 1 < D)
    (h B δ α : ℝ) (hα : 0 ≤ α)
    (S E : Finset ℕ) (hS : S ⊆ Nat.primesLE ⌊(D : ℝ)^h⌋₊)
    (hE : E ⊆ Nat.primesLE D) (hProd : (∏ p ∈ E,(p:ℝ)) ≤ (D : ℝ)^(4:ℝ))
    (θ : ℕ → ℝ) (hProb : ∀ p ∈ Nat.primesLE D \ (S ∪ E),
      1/((p : ℝ)+1) ≤ θ p ∧ θ p ≤ 1/(p : ℝ))
    (hfail : ¬ SignedPacketMargin (logSize (D : ℝ) : ↥(Nat.primesLE D \ (S ∪ E)) → ℝ)
      (fun p : ↥(Nat.primesLE D \ (S ∪ E)) => θ p.val) B δ α) :
    ∃ c, NormalizedGeneralDefect D h B δ α S E θ c := by
  classical
  let Q := Nat.primesLE D \ (S ∪ E)
  let X := smallPrimes (D : ℝ) S E
  let Y := largePrimes (D : ℝ) S E
  let w := odds θ
  have hR : retainedPrimes (D : ℝ) S E = Q := by simp [retainedPrimes,Q]
  have hU : X ∪ Y = Q := (split_primes_union _ _ _).trans hR
  have hdis : Disjoint X Y := split_primes_disjoint _ _ _
  have hP (p : ℕ) (hp : p ∈ Q) : p.Prime := Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hD' : (1 : ℝ) < D := by exact_mod_cast hD
  have hX (p : ℕ) (hp : p ∈ X ∪ Y) : 0 ≤ primePosition (D : ℝ) p :=
    (position_retained_bounds hD' S E (by simpa only [← split_primes_union] using hp)).1
  have hY (p : ℕ) (hp : p ∈ Y) : 1/2 < primePosition (D : ℝ) p := (mem_filter.mp hp).2
  have θBounds (p : ℕ) (hp : p ∈ Q) : 0 < θ p ∧ θ p < 1 := by
    have hpP := hP p hp
    exact ⟨(show 0 < 1/((p : ℝ)+1) by positivity).trans_le (hProb p hp).1,
      (hProb p hp).2.trans_lt (reciprocalNat_lt_one hpP)⟩
  have hθ (p : ℕ) (hp : p ∈ X ∪ Y) : 0 ≤ θ p ∧ θ p < 1 :=
    ⟨(θBounds p (hU ▸ hp)).1.le,(θBounds p (hU ▸ hp)).2⟩
  unfold SignedPacketMargin at hfail
  push Not at hfail
  obtain ⟨a,hSign,hBad⟩ := hfail
  let c := nativeMarginCoefficient a
  obtain ⟨hL,hSg,hBd⟩ := native_signed_general_counterexample θ (fun p hp => (θBounds p hp).2) a hSign hBad
  change -α*packetNorm Q w (coefficientKernel c) < smallKernelMean Q w c at hBd
  let N := packetNorm X w (coefficientKernel c)+correctionNorm X Y w θ c
  have hN : 0 < N := positive_general_split_norm_of_violation X Y (primePosition (D : ℝ)) c α hdis
    θ (fun p hp => θBounds p (hU ▸ hp)) hX hY (by simpa only [hU] using hL) (by simpa only [hU] using hBd)
  let c' := fun A => c A/N
  have hnorm : packetNorm X w (coefficientKernel c')+correctionNorm X Y w θ c' = 1 := by
    unfold c'
    rw [packetNorm_kernel_div _ _ _ hN.le,correctionNorm_div _ _ _ _ _ hN.le,← add_div]
    exact div_self hN.ne'
  have hNorm (F : Finset ℕ → ℝ) : 0 ≤ packetNorm X w F :=
    sum_nonneg fun T hT => mul_nonneg
      (prod_nonneg fun p hp => (show 0 < odds θ p from div_pos
        (θBounds p (hU ▸ mem_union_left Y (mem_powerset.mp hT hp))).1
        (sub_pos.mpr (θBounds p (hU ▸ mem_union_left Y (mem_powerset.mp hT hp))).2)).le)
      (abs_nonneg _)
  have hCorr : 0 ≤ correctionNorm X Y w θ c' :=
    sum_nonneg fun q hq => mul_nonneg (hθ q (mem_union_right X hq)).1 (hNorm _)
  have hLevel' (A : Finset ℕ) (hA : A ⊆ Q) (hAbove : 1 < packetSize (primePosition (D : ℝ)) A) :
      c' A = 0 := by unfold c' c; rw [hL A hA hAbove,zero_div]
  have hSign' (A : Finset ℕ) (hA : A ⊆ Q) (hSize : packetSize (primePosition (D : ℝ)) A < B)
      (hGt : 1+δ < (A.card:ℝ)-packetSize (primePosition (D : ℝ)) A) : coefficientKernel c' A ≤ 0 := by
    unfold c'
    rw [coefficientKernel_div]
    exact div_nonpos_of_nonpos_of_nonneg (hSg A hA hSize hGt) hN.le
  have hBad' : -α*packetNorm Q w (coefficientKernel c') < smallKernelMean Q w c' := by
    unfold c'
    rw [packetNorm_kernel_div _ _ _ hN.le,smallKernelMean_div,← mul_div_assoc]
    exact div_lt_div_of_pos_right hBd hN
  refine ⟨c',⟨hS,fun p hp => Nat.prime_of_mem_primesLE (hE hp),hProd,?_,?_,?_,?_,?_⟩,hnorm,?_⟩
  · intro p hp
    apply hProb p
    change p ∈ Q
    exact hR ▸ hp
  · simpa only [hR] using hLevel'
  · simpa only [hR] using hSign'
  · linarith only [hCorr,hnorm]
  · linarith only [hNorm (coefficientKernel c'),hnorm]
  · apply independent_sign_mean (primePosition (D : ℝ)) θ c' X Y hα hdis hX hY hθ
      (by simpa only [hU] using hLevel') hnorm
    simpa only [hU] using hBad'.le


end GreavesMertens
#print axioms GreavesMertens.positive_split_norm_of_violation
#print axioms GreavesMertens.normalize_failed_reciprocal_margin
#print axioms GreavesMertens.normalize_failed_general_margin
