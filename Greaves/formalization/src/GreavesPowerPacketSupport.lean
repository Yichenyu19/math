import GreavesV2Law
import GreavesMixedSupport
import GreavesClassTests
import GreavesMixedConditionalPacket

/-! Actual support of the squarefull state plus its residual
squarefree packet: no loss in height beyond the true state cap. -/
noncomputable section
namespace GreavesV2
open Finset GreavesFinite GreavesPowerState
open scoped BigOperators
set_option maxHeartbeats 1900000

theorem distinctPrimeCount_eq_primeFactors_card_support {n : ℕ} (hn : 0 < n) :
    distinctPrimeCount n = n.primeFactors.card := by
  have he := distinctPrimeCount_eq_of_list hn (ps := n.primeFactors.toList)
    (Finset.nodup_toList _) (fun p => by
      rw [Finset.mem_toList,Nat.mem_primeFactors]
      exact ⟨fun h => ⟨(native_prime_iff p).mp h.1,h.2.1⟩,
        fun h => ⟨(native_prime_iff p).mpr h.1,h.2,hn.ne'⟩⟩)
  simpa only [Finset.length_toList] using he.symm

theorem primePacketHeight (D : ℕ) {T : Finset ℕ} (hT : ∀ p ∈ T,p.Prime) :
    baseHeight D (∏ p ∈ T,p) = ∑ p ∈ T,Real.log (p : ℝ)/Real.log (D : ℝ) := by
  unfold baseHeight
  rw [Nat.cast_prod,Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (hT p hp).ne_zero),sum_div]

theorem baseHeight_mul_of_pos (D : ℕ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    baseHeight D (n*m) = baseHeight D n+baseHeight D m := by
  unfold baseHeight
  rw [Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hn.ne') (Nat.cast_ne_zero.mpr hm.ne'),add_div]

theorem primePowerPacket_support {D t : ℕ} (hD : 2 ≤ D) (ht : t ∣ Q D) (hcap : h t ≤ D^8)
    {T : Finset ℕ} (hT : T ⊆ available D t) {B δ : ℝ}
    (hSize : (∑ p ∈ T,Real.log (p : ℝ)/Real.log (D : ℝ)) < B)
    (hGain : 1+δ < (T.card : ℝ) - ∑ p ∈ T,Real.log (p : ℝ)/Real.log (D : ℝ)) :
    let m := packetInteger t T
    0 < m ∧ (m : ℝ) ≤ (D : ℝ)^(B+8) ∧
      1+δ < (distinctPrimeCount m : ℝ)-baseHeight D m ∧
      ∀ p : ℕ, p.Prime → p ∣ m → p ≤ D := by
  have hD1 : 1 < D := by omega
  have hd1 : (1:ℝ) < D := by exact_mod_cast hD1
  have ht0 : t ≠ 0 := ne_zero_of_dvd_ne_zero (Q_ne_zero D) ht
  have hTpr (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primesLE (mem_sdiff.mp (hT hp)).1
  have hN : 0 < simpleProduct T := Nat.pos_of_ne_zero (simpleProduct_ne_zero hTpr)
  have hLogN : baseHeight D (simpleProduct T) = ∑ p ∈ T, Real.log (p : ℝ)/Real.log (D : ℝ) :=
    primePacketHeight D hTpr
  have hSize' : (simpleProduct T : ℝ) ≤ (D : ℝ)^B := by
    rw [← rpow_baseHeight hD1 hN]
    apply Real.rpow_le_rpow_of_exponent_le hd1.le
    exact hLogN.symm ▸ hSize.le
  obtain ⟨hP,hSizeM,hGainM⟩ := packetInteger_preserves_margin hD1 ht hT hcap hSize'
    (δ := δ) (by change 1+δ < (T.card : ℝ)-baseHeight D (simpleProduct T); rw [hLogN]; exact hGain)
  have hM : 0 < packetInteger t T := Nat.mul_pos (h_pos ht0) hN
  refine ⟨hM,hSizeM,?_,?_⟩
  · rw [distinctPrimeCount_eq_primeFactors_card_support hM]
    exact hGainM
  · intro p hp hpd
    exact (Nat.mem_primesLE.mp (hP (Nat.mem_primeFactors.mpr ⟨hp,hpd,hM.ne'⟩))).1

end GreavesV2
#print axioms GreavesV2.primePowerPacket_support
