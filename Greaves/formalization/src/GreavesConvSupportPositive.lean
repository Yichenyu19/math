import GreavesRadialConv

open MeasureTheory Set Filter GreavesSecondOrder
open scoped BigOperators ENNReal
namespace GreavesMarkedBudget
noncomputable section
set_option maxHeartbeats 900000

def convSignedDegree (left : Bool) (n k : ℕ) := if left then k else n-k

lemma neg_one_pow_mod_two (k : ℕ) :
    (-1:ℝ)^k = if k%2=0 then 1 else -1 := by
  by_cases hk : k % 2 = 0
  · have he : Even k := Nat.even_iff.mpr hk
    obtain ⟨j,rfl⟩ := he
    rw [ite_eq_left hk,pow_add]
    rw [← mul_pow]
    norm_num
  · have ho : Odd k := Nat.odd_iff.mpr (by omega)
    obtain ⟨j,rfl⟩ := ho
    rw [ite_eq_right hk]
    simp [pow_add, pow_mul]

lemma signed_eq_paritySum {n : ℕ} (left : Bool) (F : Finset (Fin n) → ℝ)
    (hMob : packetMobius F Finset.univ = 0) (hN : ∀ S, 0 ≤ F S) :
    (∑ S : Finset (Fin n), if convSignedDegree left n S.card % 2 = 0 then ENNReal.ofReal (F S) else 0) =
      ∑ S : Finset (Fin n), if convSignedDegree left n S.card % 2 = 1 then ENNReal.ofReal (F S) else 0 := by
  classical
  have hMob' : (∑ S : Finset (Fin n), (-1:ℝ)^(n-S.card)*F S) = 0 := by
    simpa [packetMobius] using hMob
  have hs : (∑ S : Finset (Fin n), (-1:ℝ)^(convSignedDegree left n S.card)*F S) = 0 := by
    cases left
    · exact hMob'
    · have he (k : ℕ) (hk : k ≤ n) : (-1:ℝ)^k = (-1:ℝ)^n * (-1:ℝ)^(n-k) := by
        have h2 : (-1:ℝ)^(n-k)*(-1:ℝ)^(n-k) = 1 := by rw [← mul_pow]; norm_num
        calc
          _ = (-1:ℝ)^k * ((-1)^(n-k)*(-1)^(n-k)) := by rw [h2,mul_one]
          _ = ((-1:ℝ)^k * (-1)^(n-k)) * (-1)^(n-k) := by ring
          _ = _ := by rw [← pow_add,Nat.add_sub_of_le hk]
      simp only [convSignedDegree, ite_true]
      calc
        _ = (-1:ℝ)^n * (∑ S : Finset (Fin n), (-1:ℝ)^(n-S.card)*F S) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro S _
          rw [he _ (by simpa using Finset.card_le_univ S),mul_assoc]
        _ = 0 := by rw [hMob',mul_zero]
  let L (S : Finset (Fin n)) := if convSignedDegree left n S.card % 2 = 0 then F S else 0
  let R (S : Finset (Fin n)) := if convSignedDegree left n S.card % 2 = 1 then F S else 0
  have hLR (S : Finset (Fin n)) : (-1:ℝ)^(convSignedDegree left n S.card)*F S = L S-R S := by
    rw [neg_one_pow_mod_two]
    have he : convSignedDegree left n S.card % 2 = 0 ∨ convSignedDegree left n S.card % 2 = 1 := by omega
    rcases he with h|h <;> simp [L,R,h]
  simp_rw [hLR,Finset.sum_sub_distrib] at hs
  have heq := sub_eq_zero.mp hs
  have hL : (∑ S : Finset (Fin n), ENNReal.ofReal (L S)) =
      ENNReal.ofReal (∑ S : Finset (Fin n), L S) :=
    (ENNReal.ofReal_sum_of_nonneg (fun S _ => by unfold L; split_ifs <;> simp [hN])).symm
  have hR : (∑ S : Finset (Fin n), ENNReal.ofReal (R S)) =
      ENNReal.ofReal (∑ S : Finset (Fin n), R S) :=
    (ENNReal.ofReal_sum_of_nonneg (fun S _ => by unfold R; split_ifs <;> simp [hN])).symm
  have h := hL.trans ((congrArg ENNReal.ofReal heq).trans hR.symm)
  simpa only [L,R,apply_ite,ENNReal.ofReal_zero] using h

def labelConvParity (ν : Measure ℝ) (K : GreavesQuadratic.Kernel) (I : Set ℝ)
    (left : Bool) (r n : ℕ) :=
  (n.factorial : ℝ≥0∞)⁻¹ *
    ∑ S : Finset (Fin n), if convSignedDegree left n S.card % 2 = r then convPiece ν K I S else 0

theorem labelConvParity_eq {ν : Measure ℝ} [SigmaFinite ν]
    {K : GreavesQuadratic.Kernel} (hM : ∀ n, Measurable (K n))
    (hN : ∀ n, ∀ᵐ z ∂GreavesSupport.tupleMeasure ν n, 0 ≤ K n z)
    {b : ℝ} (hLevel : ∀ n, ∀ᵐ z ∂GreavesSupport.tupleMeasure ν n,
      b < total z → packetMobius (kernelOnPacket K z) Finset.univ = 0)
    {I : Set ℝ} (hI : MeasurableSet I) (hSub : I ⊆ Ioi b) (left : Bool) (n : ℕ) :
    labelConvParity ν K I left 0 n = labelConvParity ν K I left 1 n := by
  unfold labelConvParity
  apply congrArg (fun x : ℝ≥0∞ => (n.factorial : ℝ≥0∞)⁻¹ * x)
  let G (r : ℕ) (S : Finset (Fin n)) (z : Fin n → ℝ) : ℝ≥0∞ :=
    (if convSignedDegree left n S.card % 2 = r then ENNReal.ofReal (kernelOnPacket K z S) else 0) *
      I.indicator (fun _ => (1:ℝ≥0∞)) (total z)
  have hg (r : ℕ) (S : Finset (Fin n)) : Measurable (G r S) := by
    unfold G
    split_ifs
    · exact measurable_convPiece K S hM hI
    · simp only [zero_mul]; exact measurable_const
  have hEq r (S : Finset (Fin n)) : (if convSignedDegree left n S.card % 2 = r then
      convPiece ν K I S else 0) = ∫⁻ z, G r S z ∂GreavesSupport.tupleMeasure ν n := by
    unfold G convPiece
    split_ifs <;> simp
  simp_rw [hEq,← lintegral_finsetSum Finset.univ (fun S _ => hg _ S)]
  have hAll : ∀ᵐ z ∂GreavesSupport.tupleMeasure ν n, ∀ S : Finset (Fin n), 0 ≤ kernelOnPacket K z S := by
    rw [ae_all_iff]
    intro S
    exact (sortedPacket_quasiMeasurePreserving_measure ν S).ae (hN S.card)
  apply lintegral_congr_ae
  filter_upwards [hAll,hLevel n] with z hz hl
  have hEq' (r : ℕ) :
      (∑ S : Finset (Fin n), G r S z) =
      (∑ S : Finset (Fin n), if convSignedDegree left n S.card % 2 = r then
        ENNReal.ofReal (kernelOnPacket K z S) else 0) *
        I.indicator (fun _ => (1:ℝ≥0∞)) (total z) := by
    simp only [G,Finset.sum_mul]
  rw [hEq',hEq']
  by_cases hZ : total z ∈ I
  · rw [Set.indicator_of_mem hZ,signed_eq_paritySum left _ (hl (hSub hZ)) hz]
  · simp [Set.indicator_of_notMem hZ]

lemma convPiece_eq_factorials {ν : Measure ℝ} [SigmaFinite ν]
    {K : GreavesQuadratic.Kernel} (hK : ∀ n, Measurable (K n))
    {n : ℕ} (S : Finset (Fin n)) {I : Set ℝ} (hI : MeasurableSet I) :
    convPiece ν K I S = (↑(S.card.factorial) : ℝ≥0∞) * (↑(Sᶜ.card.factorial) : ℝ≥0∞) *
      ((radialOrder ν K S.card).conv (GreavesSupport.seedDegree ν Sᶜ.card)) I := by
  rw [radialOrder_conv_seedDegree_of_labels ν hK S hI]
  have h₁ : (↑(S.card.factorial) : ℝ≥0∞) * (↑(S.card.factorial) : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp [Nat.factorial_ne_zero]) (by simp)
  have h₂ : (↑(Sᶜ.card.factorial) : ℝ≥0∞) * (↑(Sᶜ.card.factorial) : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by simp [Nat.factorial_ne_zero]) (by simp)
  calc
    _ = ((↑(S.card.factorial) : ℝ≥0∞) * (↑(S.card.factorial) : ℝ≥0∞)⁻¹) *
          ((↑(Sᶜ.card.factorial) : ℝ≥0∞) * (↑(Sᶜ.card.factorial) : ℝ≥0∞)⁻¹) *
            convPiece ν K I S := by rw [h₁,h₂,one_mul,one_mul]
    _ = _ := by ac_rfl

lemma labelConvParity_eq_degree {ν : Measure ℝ} [SigmaFinite ν]
    {K : GreavesQuadratic.Kernel} (hK : ∀ n, Measurable (K n))
    {I : Set ℝ} (hI : MeasurableSet I) (left : Bool) (n r : ℕ) :
    labelConvParity ν K I left r n = ∑ k ∈ Finset.range (n+1),
      if convSignedDegree left n k % 2 = r then
        ((radialOrder ν K k).conv (GreavesSupport.seedDegree ν (n-k))) I else 0 := by
  unfold labelConvParity
  simp_rw [convPiece_eq_factorials hK _ hI]
  let f (k : ℕ) := if convSignedDegree left n k % 2 = r then
    (↑(k.factorial) : ℝ≥0∞) * (↑((n-k).factorial) : ℝ≥0∞) *
      ((radialOrder ν K k).conv (GreavesSupport.seedDegree ν (n-k))) I else 0
  have hEq (S : Finset (Fin n)) :
      (if convSignedDegree left n S.card % 2 = r then
        (↑(S.card.factorial) : ℝ≥0∞) * (↑(Sᶜ.card.factorial) : ℝ≥0∞) *
          ((radialOrder ν K S.card).conv (GreavesSupport.seedDegree ν Sᶜ.card)) I else 0) = f S.card := by
    unfold f
    simp [Finset.card_compl]
  simp_rw [hEq]
  rw [sum_powerset_group_card_enn n f,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  unfold f
  have hle : k ≤ n := by have := Finset.mem_range.mp hk; omega
  split_ifs
  · rw [← mul_assoc, factorial_choose_normalization_enn hle]
    have h₁ : (↑(k.factorial) : ℝ≥0∞) * (↑(k.factorial) : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by simp [Nat.factorial_ne_zero]) (by simp)
    have h₂ : (↑((n-k).factorial) : ℝ≥0∞) * (↑((n-k).factorial) : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by simp [Nat.factorial_ne_zero]) (by simp)
    rw [show (↑(k.factorial) : ℝ≥0∞)⁻¹ * (↑((n-k).factorial) : ℝ≥0∞)⁻¹ *
        ((↑(k.factorial) : ℝ≥0∞) * ↑((n-k).factorial) *
          (((radialOrder ν K k).conv (GreavesSupport.seedDegree ν (n-k))) I)) =
      ((↑(k.factorial) : ℝ≥0∞) * (↑(k.factorial) : ℝ≥0∞)⁻¹) *
        ((↑((n-k).factorial) : ℝ≥0∞) * (↑((n-k).factorial) : ℝ≥0∞)⁻¹) *
          (((radialOrder ν K k).conv (GreavesSupport.seedDegree ν (n-k))) I) by ac_rfl,
      h₁,h₂,one_mul,one_mul]
  · simp

lemma tsum_ennreal_pair_eq_diagonal (f : ℕ → ℕ → ℝ≥0∞) :
    (∑' p : ℕ × ℕ, f p.1 p.2) =
      ∑' n : ℕ, ∑ k ∈ Finset.range (n+1), f k (n-k) := by
  let E := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  calc
    _ = ∑' p : Σ n : ℕ, Finset.antidiagonal n, f p.2.val.1 p.2.val.2 :=
      (E.tsum_eq (fun p => f p.1 p.2)).symm
    _ = ∑' n, ∑' p : Finset.antidiagonal n, f p.val.1 p.val.2 :=
      ENNReal.tsum_sigma (fun (n : ℕ) (p : ↥(Finset.antidiagonal n)) => f p.val.1 p.val.2)
    _ = _ := by
      apply tsum_congr
      intro n
      rw [tsum_fintype (L := .unconditional _)]
      calc
        _ = ∑ p ∈ Finset.antidiagonal n, f p.1 p.2 :=
          Finset.sum_finset_coe _ _
        _ = _ := Finset.Nat.sum_antidiagonal_eq_sum_range_succ f n

def parityConv (ν : Measure ℝ) (K : GreavesQuadratic.Kernel) (left : Bool) (r : ℕ) : Measure ℝ :=
  if left then (radialParity ν K r).conv (GreavesSupport.seedFull ν)
  else (radialKernel ν K).conv (GreavesSupport.seedParity ν r)

lemma conv_sum_apply {μ ν : ℕ → Measure ℝ} [∀ n, SFinite (ν n)]
    {I : Set ℝ} (hI : MeasurableSet I) :
    ((Measure.sum μ).conv (Measure.sum ν)) I =
      ∑' p : ℕ × ℕ, ((μ p.1).conv (ν p.2)) I := by
  unfold Measure.conv
  rw [Measure.prod_sum,Measure.map_sum measurable_add.aemeasurable,Measure.sum_apply _ hI]

lemma parityConv_apply {ν : Measure ℝ} [SigmaFinite ν]
    {K : GreavesQuadratic.Kernel} (hK : ∀ n, Measurable (K n))
    {I : Set ℝ} (hI : MeasurableSet I) (left : Bool) (r : ℕ) :
    parityConv ν K left r I = ∑' n : ℕ, labelConvParity ν K I left r n := by
  have sfinite_seed (j : ℕ) : SFinite (GreavesSupport.seedDegree ν j) := by
    unfold GreavesSupport.seedDegree; infer_instance
  have sfinite_paritySeed (j : ℕ) :
      SFinite (if j%2 = r then GreavesSupport.seedDegree ν j else (0:Measure ℝ)) := by
    split_ifs <;> infer_instance
  have hP : parityConv ν K left r I = ∑' p : ℕ × ℕ,
      if convSignedDegree left (p.1+p.2) p.1 % 2 = r then
        ((radialOrder ν K p.1).conv (GreavesSupport.seedDegree ν p.2)) I else 0 := by
    cases left
    · change ((Measure.sum (radialOrder ν K)).conv
        (Measure.sum (fun j : ℕ => if j%2 = r then GreavesSupport.seedDegree ν j else 0))) I = _
      rw [conv_sum_apply hI]
      apply tsum_congr
      intro p
      simp only [convSignedDegree,Bool.false_eq_true,ite_false,Nat.add_sub_cancel_left]
      split_ifs <;> first | rfl | simp
    · change ((Measure.sum (fun k : ℕ => if k%2 = r then radialOrder ν K k else 0)).conv
        (Measure.sum (GreavesSupport.seedDegree ν))) I = _
      rw [conv_sum_apply hI]
      apply tsum_congr
      intro p
      simp only [convSignedDegree,ite_true]
      split_ifs <;> first | rfl | simp
  rw [hP,tsum_ennreal_pair_eq_diagonal (fun k j => if convSignedDegree left (k+j) k % 2 = r then
    ((radialOrder ν K k).conv (GreavesSupport.seedDegree ν j)) I else 0)]
  apply tsum_congr
  intro n
  rw [labelConvParity_eq_degree hK hI]
  apply Finset.sum_congr rfl
  intro k hk
  have hE : k + (n-k) = n := by have := Finset.mem_range.mp hk; omega
  rw [hE]

theorem nonnegative_radial_reverse_convolution_support {ν : Measure ℝ} [SigmaFinite ν]
    {K : GreavesQuadratic.Kernel} (hM : ∀ n, Measurable (K n))
    (hN : ∀ n, ∀ᵐ z ∂GreavesSupport.tupleMeasure ν n, 0 ≤ K n z)
    {b : ℝ} (hLevel : ∀ n, ∀ᵐ z ∂GreavesSupport.tupleMeasure ν n,
      b < total z → packetMobius (kernelOnPacket K z) Finset.univ = 0)
    {I : Set ℝ} (hI : MeasurableSet I) (hSub : I ⊆ Ioi b) :
    ((radialKernel ν K).conv (GreavesSupport.seedParity ν 0)) I =
        ((radialKernel ν K).conv (GreavesSupport.seedParity ν 1)) I ∧
      ((radialParity ν K 0).conv (GreavesSupport.seedFull ν)) I =
        ((radialParity ν K 1).conv (GreavesSupport.seedFull ν)) I := by
  have h (left : Bool) : parityConv ν K left 0 I = parityConv ν K left 1 I := by
    rw [parityConv_apply hM hI, parityConv_apply hM hI]
    exact tsum_congr (labelConvParity_eq hM hN hLevel hI hSub left)
  exact ⟨h false,h true⟩

theorem actual_damped_radial_reverse_convolution_support (a : ℝ)
    {K : GreavesQuadratic.Kernel} (hM : ∀ n, Measurable (K n))
    (hN : GreavesQuadratic.positiveNonneg K)
    {b : ℝ} (hLevel : GreavesQuadratic.positiveLevel K b) :
    (((radialKernel (GreavesSupport.dampedAxis a) K).conv
          (GreavesSupport.seedParity (GreavesSupport.dampedAxis a) 0)).restrict (Ioi b) =
      ((radialKernel (GreavesSupport.dampedAxis a) K).conv
          (GreavesSupport.seedParity (GreavesSupport.dampedAxis a) 1)).restrict (Ioi b)) ∧
    (((radialParity (GreavesSupport.dampedAxis a) K 0).conv
          (GreavesSupport.seedFull (GreavesSupport.dampedAxis a))).restrict (Ioi b) =
      ((radialParity (GreavesSupport.dampedAxis a) K 1).conv
          (GreavesSupport.seedFull (GreavesSupport.dampedAxis a))).restrict (Ioi b)) := by
  have hc : ∀ n, GreavesSupport.tupleMeasure (GreavesSupport.dampedAxis a) n ≪ positiveBox n :=
    GreavesSupport.tupleMeasure_absolutelyContinuous _ _
      (withDensity_absolutelyContinuous _ _)
  have h (I : Set ℝ) (hI : MeasurableSet I) (hs : I ⊆ Ioi b) :=
    nonnegative_radial_reverse_convolution_support (ν := GreavesSupport.dampedAxis a) hM
      (fun n => (hN n).filter_mono (hc n).ae_le)
      (fun n => (hLevel n).filter_mono (hc n).ae_le) hI hs
  constructor <;> ext I hI <;> rw [Measure.restrict_apply hI,Measure.restrict_apply hI]
  · exact (h _ (hI.inter measurableSet_Ioi) inter_subset_right).1
  · exact (h _ (hI.inter measurableSet_Ioi) inter_subset_right).2

#print axioms actual_damped_radial_reverse_convolution_support
#print axioms convPiece_eq_factorials
#print axioms labelConvParity_eq_degree
#print axioms tsum_ennreal_pair_eq_diagonal
#print axioms parityConv_apply
#print axioms nonnegative_radial_reverse_convolution_support

#print axioms neg_one_pow_mod_two
#print axioms signed_eq_paritySum
#print axioms labelConvParity_eq

end
end GreavesMarkedBudget
