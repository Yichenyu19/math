import GreavesClippedSmoothing
import GreavesReservePacketShape

/-! The smoothed integer packet law, with all three estimates and the
exact support generated from the actual clipped distribution. -/
noncomputable section
namespace GreavesResampling
open Filter Finset GreavesPacketLaw GreavesFinite GreavesMertens GreavesBulk GreavesReserves GreavesBridge
open scoped BigOperators
set_option maxHeartbeats 2600000

theorem certified_from_clipped_redraw
    (X : ℕ) (hX : 1 < X) (t D Λ B δ ρ : ℝ) (ht : 0 < t) (ht1 : t ≤ 2/3)
    (hD : D = (X : ℝ)^Λ) (hΛ : 1 ≤ Λ) (hρ : 0 ≤ ρ)
    (N M K A Cπ : ℕ) (hN : 0 < N) (hK : 10 ≤ (K : ℝ)*t)
    (hM : ⌈(Λ*B)/t⌉₊ ≤ M) (hMreserve : ((K : ℝ)+2)/t ≤ M)
    (ε b e δout : ℝ) (hε : 0 < ε) (hb : 0 < b) (hb1 : b ≤ 1) (he : 0 ≤ e)
    (hAtom : (1:ℝ)/(X : ℝ)^t ≤ e)
    (hMass' : ∀ i : Fin N, b ≤ ∑ p ∈ actualBin X t D N i,primeAtom p)
    (hSmall : 2*(M : ℝ)*e < b)
    (hGamma : 1-min (1/2:ℝ) (ε/4) ≤ 1-((M*N : ℕ) : ℝ)*(2*(M : ℝ)*e/b))
    (hWidth : ((1-t)/(N : ℝ))*(M : ℝ) ≤ Λ-1)
    (hHigh : 2*(((M : ℝ)+1)^M/b^M)^N ≤ Cπ)
    (hHeight : Λ*B+((1-t)/(N : ℝ))*(M : ℝ) ≤ A)
    (hMargin : (Λ-1)*B+((1-t)/(N : ℝ))*(M : ℝ)+2*δout ≤ δ)
    (hReserveSize : (K : ℝ)+2+((1-t)/(N : ℝ))*(M : ℝ) < B)
    (hReserveMargin : δ+((1-t)/(N : ℝ))*(M : ℝ) < 4/3)
    (ν : Finset (initialRoughAlphabet X t D) → ℝ) (hν : ClippedRoughLaw X t D Λ B δ ρ ν) :
    ∃ C π, CertifiedPacketInput X t ε ρ 1 δout Cπ (2^M) K A C π := by
  let Q := initialRoughAlphabet X t D
  let S := keptRoughAlphabet X t D
  let P := actualRoughPrimes X t
  let v := resampledLaw (actualBin X t D N) ν recipAtom
  let C := packetNumeralSupport v
  let π := packetWeightNumeral v
  let ξ := (1-t)/(N : ℝ)
  let W := 2*(((M : ℝ)+1)^M/b^M)^N
  have hx : (1:ℝ) < X := by exact_mod_cast hX
  have hdX : (X : ℝ) ≤ D := by
    rw [hD]
    simpa using Real.rpow_le_rpow_of_exponent_le hx.le hΛ
  have hd0 : 0 ≤ D := (Nat.cast_nonneg X).trans hdX
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime := initialRoughAlphabet_prime X t D hd0 ⟨p,hp⟩
  have hMap : S.map (primeAlphabet Q) = P := initialRoughAlphabet_keep_map hdX
  have hMlow : 1/t ≤ (M : ℝ) := (div_le_div_of_nonneg_right (show (1 : ℝ) ≤ (K : ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) K]) ht.le).trans hMreserve
  obtain ⟨hNonneg,hSupp,hAll,hShort,hRes⟩ := actual_resampling_from_clipped X hX t D Λ B δ ρ ht
    (by linarith) hD hΛ hρ N M hN hM hMlow ε b e hε hb hb1 he hAtom hMass' hSmall hGamma hWidth ν hν
  have hcert (n : ℕ) (hn : n ∈ C) :
      0 < n ∧ Rough P n ∧ n.divisors.card ≤ 2^M ∧ 0 ≤ π n ∧
      n ≤ X^A ∧ rowHeight X n+1+2*δout ≤ (omega n : ℝ) := by
    obtain ⟨U,hu,rfl⟩ := packetNumeral_mem_support hn
    obtain ⟨hUS,hUM,hUH,hUG⟩ := hSupp U hu
    have hShape := packetNumeral_shape hQ U
    have hR : Rough P (packetNumeral U) := by
      refine ⟨hShape.2.1,?_⟩
      rw [hShape.2.2,← hMap]
      exact map_subset_map.mpr hUS
    have hHr : packetSize (logSize (X : ℝ)) U = rowHeight X (packetNumeral U) := actualPacketSize_eq hd0 U
    have hω := packet_omega_eq_card hQ U
    refine ⟨hShape.1,hR,?_,?_,?_,?_⟩
    · rw [packet_divisor_card hQ U]
      exact Nat.pow_le_pow_right (by decide) hUM
    · rw [show π (packetNumeral U) = v U from packetWeight_at_numeral hQ v U]
      exact hNonneg U
    · apply power_ge_of_rowHeight hX hShape.1
      exact hHr.symm ▸ hUH.trans hHeight
    · rw [hω,← hHr]
      linarith only [hUG,hMargin]
  have hAllN (d : ℕ) (hd : 0 < d) : moment C π d ≤ (Cπ : ℝ)/(d : ℝ) := by
    by_cases hR : Rough P d
    · obtain ⟨U,hUS,rfl⟩ := packet_for_rough_divisor S hMap hR
      rw [show moment C π (packetNumeral U) = _ from packetWeight_moment_of_packet hQ v U]
      exact (hAll U hUS).trans (div_le_div_of_nonneg_right hHigh (by positivity))
    · rw [show moment C π d = 0 from packetWeight_moment_off_rough_zero hQ v
          (fun U hU p hp => hMap ▸ (mem_map.mpr ⟨p,(hSupp U hU).1 hp,rfl⟩ : p.val ∈ S.map (primeAlphabet Q))) hR]
      positivity
  have hShortN (d : ℕ) (hd : d ∈ actualRoughShort X t ε) :
      |moment C π d - 1/(d : ℝ)| ≤ 1*ε/(d : ℝ) := by
    obtain ⟨hdpos,_,hdSq,hdP⟩ := mem_lowerRough.mp hd
    have hR : Rough P d := ⟨hdSq,hdP.trans sdiff_subset⟩
    have hLE := (actualRoughShort_props hd).2.2.trans (show (X : ℝ)^(1-ε) ≤ X from by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx.le (show 1-ε ≤ 1 by linarith))
    obtain ⟨U,hUS,rfl⟩ := packet_for_rough_divisor S hMap hR
    have hS : packetSize (logSize (X : ℝ)) U ≤ 1 := by
      rw [actualPacketSize_eq hd0]
      apply (div_le_iff₀ (Real.log_pos hx)).mpr
      simpa only [one_mul] using Real.log_le_log (Nat.cast_pos.mpr hdpos) hLE
    rw [show moment C π (packetNumeral U) = _ from packetWeight_moment_of_packet hQ v U,one_mul]
    exact hShort U hUS hS
  have hResN (l : ℕ)
      (hl : l ∈ lowerRough P (wideFreeBand X t) (actualDst X ε))
      (s : Finset ℕ) (hs : s ∈ (wideFreeBand X t).powersetCard K ∪ (wideFreeBand X t).powersetCard (K+1)) :
      ρ/(packetColumn l s : ℝ) ≤ π (packetColumn l s) := by
    obtain ⟨hn,hRn,hnSize,hnMargin⟩ := reserve_packetColumn_shape hX ht ht1 hε.le hK hl hs
    obtain ⟨U,hUS,heq⟩ := packet_for_rough_divisor S hMap hRn
    rw [← heq]
    change _ ≤ packetWeightNumeral v (packetNumeral U)
    rw [packetWeight_at_numeral hQ]
    have hH : packetSize (logSize (X : ℝ)) U = rowHeight X (packetColumn l s) :=
      (actualPacketSize_eq hd0 U).trans (congrArg (rowHeight X) heq)
    have hS := rowHeight_le_of_power hX hn hnSize
    push_cast at hS
    have hUc : (U.card : ℝ) ≤ M := by
      apply le_trans _ hMreserve
      apply (le_div_iff₀ ht).mpr
      exact (actualPacketSize_ge_card hX hd0 U).trans (hH.symm ▸ hS)
    apply hRes U hUS (Nat.cast_le.mp hUc)
    · linarith only [hS,hH,hReserveSize]
    · have hw := (packet_omega_eq_card hQ U)
      rw [heq] at hw
      rw [hw] at hnMargin
      linarith only [hnMargin,hH,hReserveMargin]
  refine ⟨C,π,⟨?_,?_⟩⟩
  · exact ⟨fun n hn => (hcert n hn).1,fun n hn => (hcert n hn).2.1,
      fun n hn => (hcert n hn).2.2.1,fun n hn => (hcert n hn).2.2.2.1,
      fun n hn => packetWeight_support_zero v hn,hAllN,hShortN,hResN⟩
  · exact fun n hn => (hcert n hn).2.2.2.2

end GreavesResampling
#print axioms GreavesResampling.certified_from_clipped_redraw
