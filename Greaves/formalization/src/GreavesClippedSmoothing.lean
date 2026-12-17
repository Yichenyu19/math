import GreavesActualSmoothingBins
import GreavesPacketNumerals
import GreavesR37ClippedLaw

/-! The actual logarithmic redraw of the clipped R36 law. All approximate
short and unconditional upper bounds are consequences of the same redraw. -/
noncomputable section
namespace GreavesResampling
open Finset Filter GreavesPacketLaw GreavesFinite GreavesMertens GreavesReserves GreavesBulk
open scoped BigOperators
set_option maxHeartbeats 2400000

theorem merge_profile_subset {I P : Type*} [Fintype I] [DecidableEq I] [DecidableEq P]
    (bins : I → Finset P) {k : I → ℕ} {C : I → Finset P}
    (hC : C ∈ profileChoices bins k) : merge C ⊆ merge bins := by
  intro p hp
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
  exact mem_biUnion.mpr ⟨i,hi,(mem_powersetCard.mp (Fintype.mem_piFinset.mp hC i)).1 hp⟩

theorem markedWeight_components {I P : Type*} [Fintype I] [Fintype P] [DecidableEq I] [DecidableEq P]
    (bins : I → Finset P) (w : P → ℝ) (A : Finset P) (hAs : A ⊆ merge bins)
    (hdis : Pairwise (fun i j => Disjoint (bins i) (bins j))) :
    markedWeight (components bins A) w = ∏ p ∈ A,w p := by
  calc
    _ = ∏ p ∈ merge (components bins A),w p := by
      unfold markedWeight merge
      rw [prod_biUnion]
      intro i hi j hj hij
      exact Disjoint.mono inter_subset_right inter_subset_right (hdis hij)
    _ = _ := by rw [components_merge bins A hAs]

theorem actualPacketSize_eq {X : ℕ} {t D : ℝ} (hD : 0 ≤ D)
    (A : Finset (initialRoughAlphabet X t D)) :
    packetSize (logSize (X : ℝ)) A =
      Real.log (packetNumeral A : ℝ) / Real.log (X : ℝ) := by
  unfold logSize
  simpa only [packetNumeral,Nat.cast_prod] using
    (prime_packet_size _ (fun p hp => initialRoughAlphabet_prime X t D hD ⟨p,hp⟩) (X : ℝ) A)

theorem actualPacketSize_ge_card {X : ℕ} {t D : ℝ} (hX : 1 < X) (hD : 0 ≤ D)
    (A : Finset (initialRoughAlphabet X t D)) :
    (A.card : ℝ)*t ≤ packetSize (logSize (X : ℝ)) A := by
  calc
    _ = ∑ _ ∈ A,t := by simp
    _ ≤ _ := sum_le_sum fun p _ => (packet_exponents_from_actual_cut hX hD p).1

theorem actualAtoms_product_recip {X : ℕ} {t D : ℝ}
    (A : Finset (initialRoughAlphabet X t D)) :
    (∏ p ∈ A,recipAtom p) = 1/(packetNumeral A : ℝ) := by
  simp [recipAtom,packetNumeral,Nat.cast_prod,div_eq_mul_inv,Finset.prod_inv_distrib]

theorem resampled_nonneg_of (X : ℕ) (t D : ℝ) (N : ℕ)
    (ν : Finset (initialRoughAlphabet X t D) → ℝ) (hν : ∀ U, 0 ≤ ν U)
    (U : Finset (initialRoughAlphabet X t D)) :
    0 ≤ resampledLaw (actualBin X t D N) ν recipAtom U := by
  apply sum_nonneg
  intro T hT
  apply mul_nonneg (hν T)
  apply sum_nonneg
  intro C hC
  split_ifs
  · apply prod_nonneg
    intro i hi
    apply div_nonneg
    · exact prod_nonneg fun p _ => by unfold recipAtom; positivity
    · exact sum_nonneg fun G hG => prod_nonneg fun p _ => by unfold recipAtom; positivity
  · simp

theorem actual_resampling_from_clipped
    (X : ℕ) (hX : 1 < X) (t D Λ B δ ρ : ℝ) (ht : 0 < t) (ht1 : t < 1)
    (hD : D = (X : ℝ)^Λ) (hΛ : 1 ≤ Λ) (hρ : 0 ≤ ρ)
    (N M : ℕ) (hN : 0 < N) (hM : ⌈(Λ*B)/t⌉₊ ≤ M)
    (hMlow : 1/t ≤ (M : ℝ))
    (ε b e : ℝ) (hε : 0 < ε) (hb : 0 < b) (hb1 : b ≤ 1) (he : 0 ≤ e)
    (hAtom : (1 : ℝ)/(X : ℝ)^t ≤ e)
    (hMass' : ∀ i : Fin N, b ≤ ∑ p ∈ actualBin X t D N i,primeAtom p)
    (hSmall : 2*(M : ℝ)*e < b)
    (hGamma : 1-min (1/2:ℝ) (ε/4) ≤ 1-((M*N : ℕ) : ℝ)*(2*(M : ℝ)*e/b))
    (hWidth : ((1-t)/(N : ℝ))*(M : ℝ) ≤ Λ-1)
    (ν : Finset (initialRoughAlphabet X t D) → ℝ) (hν : ClippedRoughLaw X t D Λ B δ ρ ν) :
    let Q := initialRoughAlphabet X t D
    let S := keptRoughAlphabet X t D
    let ξ := (1-t)/(N : ℝ)
    let v := resampledLaw (actualBin X t D N) ν recipAtom
    let W := 2*(((M : ℝ)+1)^M/b^M)^N
    (∀ U : Finset Q, 0 ≤ v U) ∧
    (∀ U : Finset Q, v U ≠ 0 → U ⊆ S ∧ U.card ≤ M ∧
      packetSize (logSize (X : ℝ)) U ≤ Λ*B+ξ*M ∧
      1+δ-(Λ-1)*B-ξ*M ≤ (U.card : ℝ)-packetSize (logSize (X : ℝ)) U) ∧
    (∀ A : Finset Q, A ⊆ S →
      (∑ U, v U*incidence A U) ≤ W/(packetNumeral A : ℝ)) ∧
    (∀ A : Finset Q, A ⊆ S → packetSize (logSize (X : ℝ)) A ≤ 1 →
      |(∑ U, v U*incidence A U)-1/(packetNumeral A : ℝ)| ≤ ε/(packetNumeral A : ℝ)) ∧
    (∀ A : Finset Q, A ⊆ S → A.card ≤ M → packetSize (logSize (X : ℝ)) A + ξ*M < B →
      1+δ+ξ*M < (A.card : ℝ)-packetSize (logSize (X : ℝ)) A →
      ρ/(packetNumeral A : ℝ) ≤ v A) := by
  let Q := initialRoughAlphabet X t D
  let S := keptRoughAlphabet X t D
  let ξ := (1-t)/(N : ℝ)
  let bins : Fin N → Finset ↥Q := actualBin X t D N
  let x : ↥Q → ℝ := logSize (X : ℝ)
  let v := resampledLaw bins ν recipAtom
  let γ := gamma bins recipAtom M (fun _ => e)
  have hx : (1 : ℝ) < X := by exact_mod_cast hX
  have hdX : (X : ℝ) ≤ D := by
    rw [hD]
    simpa using Real.rpow_le_rpow_of_exponent_le hx.le hΛ
  have hd : 0 ≤ D := (by positivity : (0:ℝ) ≤ X).trans hdX
  have Hdis := actualBin_disjoint (D := D) hx.le ht1.le N
  have Hmerge : merge bins = S := actualBins_union hx.le ht1.le hd hN
  have hξ : 0 ≤ ξ := by dsimp [ξ]; positivity
  have Hw (p : ↥Q) : 0 < recipAtom p :=
    div_pos one_pos (Nat.cast_pos.mpr (initialRoughAlphabet_prime X t D hd p).pos)
  have Hwidth (i : Fin N) (p : ↥Q) (hp : p ∈ bins i) :
      binEdge t N i.val ≤ x p ∧ x p ≤ binEdge t N i.val+ξ :=
    actualBin_x_width hx hd hp
  have Hmass (i : Fin N) : b ≤ ∑ p ∈ bins i,recipAtom p := hMass' i
  have H : GoodResampling bins ν recipAtom M (fun _ => e) := by
    constructor
    · exact hν.1
    · exact fun p => (Hw p).le
    · exact fun _ => he
    · intro i p _
      exact (one_div_le_one_div_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans hx) _) <|
        (sourceAlphabet_posprime (zero_lt_one.trans hx) hd p).1.le).trans hAtom
    · intro i
      have h := Hmass i
      push_cast
      linarith
    · intro T hT i
      exact (card_le_card (show T ∩ bins i ⊆ T from inter_subset_left)).trans
        ((hν.2.2.1 T hT).2.1.trans hM)
  have hγlb : 1-min (1/2:ℝ) (ε/4) ≤ γ := by
    apply hGamma.trans
    simpa only [Fintype.card_fin] using (gamma_numerical_lower bins recipAtom M b e hb he Hmass hSmall).2.2
  have hγ12 : 1/2 ≤ γ := by have := min_le_left (1/2:ℝ) (ε/4); linarith
  have hγpos : 0 < γ := by linarith
  dsimp only
  refine ⟨resampled_nonneg_of X t D N ν hν.1,?_,?_,?_,?_⟩
  · intro U hU
    have h := resampled_support_margin bins ν recipAtom x (fun i => binEdge t N i.val)
      ξ (Λ*B) (1+δ-(Λ-1)*B) M hξ Hwidth Hdis (fun T hT => ?_) U hU
    · simpa only [Hmerge] using h
    · obtain ⟨hS,hc,hs,hh⟩ := hν.2.2.1 T hT
      exact ⟨Hmerge ▸ hS,hc.trans hM,hs,hh.le⟩
  · intro A hA
    have hA' : A ⊆ merge bins := Hmerge ▸ hA
    have h := resampled_any_moment_upper bins (components bins A) ν recipAtom M
      (fun _ => e) H hν.2.1 Hdis (fun i => inter_subset_right) b hb hb1 Hmass hγ12
    rw [components_merge bins A hA',markedWeight_components bins recipAtom A hA' Hdis,
      actualAtoms_product_recip,Fintype.card_fin] at h
    simpa only [bins,div_eq_mul_inv,one_mul] using h
  · intro A hAs hA
    have hAs' : A ⊆ merge bins := Hmerge ▸ hAs
    have hcard : A.card ≤ M := by
      apply (Nat.cast_le (α := ℝ)).mp
      have h := (actualPacketSize_ge_card hX hd A).trans hA
      exact ((le_div_iff₀ ht).mpr (by simpa [mul_comm] using h)).trans hMlow
    have hShort (C : Fin N → Finset ↥Q) (hC : C ∈ profileChoices bins (fun i => (components bins A i).card)) :
        (∑ U, ν U * incidence (merge C) U) = ∏ p ∈ merge C,recipAtom p := by
      have hSub := merge_profile_subset bins hC
      apply hν.moment_of_X_size hX hD (show merge C ⊆ S by simpa only [Hmerge] using hSub)
      have he := occupancy_merge_of_profile bins C (occupancy bins A) Hdis hC
      obtain ⟨_,hdiff⟩ := profile_drift bins x (fun i => binEdge t N i.val) ξ Hwidth Hdis
        A (merge C) hAs' hSub he.symm
      have hb := mul_le_mul_of_nonneg_left (show (A.card : ℝ) ≤ M by exact_mod_cast hcard) hξ
      linarith only [(abs_le.mp hdiff).2,hA,hb,hWidth]
    have h := resampled_short_moment H Hdis (A := components bins A) (fun _ => inter_subset_right)
      (fun i => (card_le_card inter_subset_left).trans hcard) hShort
    rw [components_merge bins A hAs',markedWeight_components bins recipAtom A hAs' Hdis,
      actualAtoms_product_recip] at h
    have hDiv : 0 ≤ (1 : ℝ)/(packetNumeral A : ℝ) := by positivity
    have hγsq : 1-ε ≤ γ^2 := by
      have hh := min_le_right (1/2:ℝ) (ε/4)
      nlinarith only [hγlb,hh,sq_nonneg (γ-1),hε]
    have hγinv : (1:ℝ)/γ ≤ 1+ε := by
      apply (div_le_iff₀ hγpos).mpr
      have hh := min_le_right (1/2:ℝ) (ε/4)
      nlinarith only [hγlb,hh,hγ12,mul_nonneg hε.le (sub_nonneg.mpr hγ12)]
    have hDn := h.1.trans' (mul_le_mul_of_nonneg_left hγsq hDiv)
    have hUp := h.2.trans (show (1/(packetNumeral A : ℝ))/γ ≤ (1/(packetNumeral A : ℝ))*(1+ε) by
      simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hγinv hDiv)
    change |(∑ U, resampledLaw bins ν recipAtom U*incidence A U)-1/(packetNumeral A : ℝ)| ≤ ε/(packetNumeral A : ℝ)
    apply abs_le.mpr
    constructor <;> linarith only [hDn,hUp,show ε/(packetNumeral A : ℝ) = (1/(packetNumeral A : ℝ))*ε by ring]
  · intro A hAs hcard hsz hHt
    have hAs' : A ⊆ merge bins := Hmerge ▸ hAs
    have h := resampled_profile_reserve bins ν recipAtom Hdis hν.1 Hw A hAs' ρ hρ (fun T hTs hOcc => ?_)
    · rwa [actualAtoms_product_recip, mul_one_div] at h
    · obtain ⟨hC,hD⟩ := profile_drift bins x (fun i => binEdge t N i.val) ξ Hwidth Hdis A T hAs' hTs hOcc.symm
      have hB := mul_le_mul_of_nonneg_left (show (A.card : ℝ) ≤ M by exact_mod_cast hcard) hξ
      apply hν.2.2.2.2.2 T (show T ⊆ S by simpa only [Hmerge] using hTs)
      · linarith only [(abs_le.mp hD).2,hB,hsz]
      · rw [← hC]
        linarith only [(abs_le.mp hD).2,hB,hHt]

end GreavesResampling
#print axioms GreavesResampling.actual_resampling_from_clipped
