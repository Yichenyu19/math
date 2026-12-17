import GreavesDampedMobiusSupport
import GreavesSortedPackets
import GreavesPacketMobius

open MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace GreavesSupport

theorem dividedKernel_eq_kernelOnPacket (K : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (n : ℕ) (S : Finset (Fin n)) (ω : Fin n → ℝ) :
    dividedKernel K n S ω = GreavesSecondOrder.kernelOnPacket K ω S := by
  unfold dividedKernel GreavesSecondOrder.kernelOnPacket GreavesSecondOrder.sortedPacket
  congr 1
  funext i
  exact packetPartition_first S ω i

theorem packetDifference_eq_packetMobius (K : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (n : ℕ) (ω : Fin n → ℝ) :
    packetDifference K n ω =
      GreavesSecondOrder.packetMobius (GreavesSecondOrder.kernelOnPacket K ω) univ := by
  simp only [packetDifference, GreavesSecondOrder.packetMobius,
    card_univ, Fintype.card_fin, dividedKernel_eq_kernelOnPacket]

def splitConvolution (ν : Measure ℝ) (K : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (φ : ℝ → ℝ) (k j : ℕ) : ℝ :=
  ∫ x : Fin k → ℝ, ∫ y : Fin j → ℝ,
    φ ((∑ i, x i) + (∑ i, y i)) * K k x
      ∂Measure.pi (fun _ => ν) ∂Measure.pi (fun _ => ν)

theorem splitTest_eq_convolution (ν : Measure ℝ) (K : (n : ℕ) → (Fin n → ℝ) → ℝ)
    (φ : ℝ → ℝ) {n : ℕ} (S : Finset (Fin n)) :
    (∫ x : Fin S.card → ℝ, ∫ y : Fin Sᶜ.card → ℝ, splitTest K φ S (x,y)
      ∂Measure.pi (fun _ => ν) ∂Measure.pi (fun _ => ν)) =
      splitConvolution ν K φ S.card (n-S.card) := by
  unfold splitTest
  change splitConvolution ν K φ S.card Sᶜ.card = _
  simp [Finset.card_compl]

theorem sum_powerset_group_card (n : ℕ) (f : ℕ → ℝ) :
    (∑ S ∈ (univ : Finset (Fin n)).powerset, f S.card) =
      ∑ k ∈ range (n+1), (n.choose k : ℝ) * f k := by
  let s : Finset (Fin n) := univ
  have hm : ∀ A ∈ s.powerset, A.card ∈ range (n+1) := by
    intro A _
    have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hm (fun A => f A.card)]
  apply sum_congr rfl
  intro k _
  simp only [← powersetCard_eq_filter]
  have hk (A : Finset (Fin n)) (hA : A ∈ s.powersetCard k) :
      f A.card = f k := by rw [(mem_powersetCard.mp hA).2]
  rw [sum_congr rfl hk]
  simp [s]

/-- Actual numerical normalization of the signed convolution coefficient,
after grouping the labeled Mobius sum by subset size. -/
theorem grouped_reverse_convolution_order_support
    (ν : Measure ℝ) [SigmaFinite ν]
    (K : (n : ℕ) → (Fin n → ℝ) → ℝ) (φ : ℝ → ℝ) (n : ℕ) (b : ℝ)
    (hInt : ∀ S : Finset (Fin n), Integrable (splitTest K φ S)
      ((Measure.pi (fun _ => ν)).prod (Measure.pi (fun _ => ν))))
    (hlevel : ∀ᵐ ω : Fin n → ℝ ∂Measure.pi (fun _ => ν),
      b < (∑ i, ω i) →
        GreavesSecondOrder.packetMobius (GreavesSecondOrder.kernelOnPacket K ω) univ = 0)
    (htest : ∀ t ≤ b, φ t = 0) :
    (∑ k ∈ range (n+1),
      ((-1 : ℝ) ^ (n-k) * splitConvolution ν K φ k (n-k)) /
        ((k.factorial : ℝ) * ((n-k).factorial : ℝ))) = 0 := by
  have hz := damped_reverse_convolution_order_support ν K φ n b hInt
    (by simpa only [packetDifference_eq_packetMobius] using hlevel) htest
  simp only [splitTest_eq_convolution] at hz
  rw [show
    (∑ S ∈ (univ : Finset (Fin n)).powerset,
      (-1 : ℝ) ^ (n-S.card) * splitConvolution ν K φ S.card (n-S.card)) =
    ∑ k ∈ range (n+1), (n.choose k : ℝ) *
      ((-1 : ℝ) ^ (n-k) * splitConvolution ν K φ k (n-k))
    from sum_powerset_group_card n
      (fun k => (-1 : ℝ) ^ (n-k) * splitConvolution ν K φ k (n-k))] at hz
  apply Eq.trans _ (show (∑ k ∈ range (n+1), (n.choose k : ℝ) *
    ((-1 : ℝ) ^ (n-k) * splitConvolution ν K φ k (n-k))) / (n.factorial : ℝ) = 0 by rw [hz, zero_div])
  rw [sum_div]
  apply sum_congr rfl
  intro k hk
  have hn : k+(n-k) = n := by have := mem_range.mp hk; omega
  have hnorm := card_split_normalization k (n-k)
  push_cast at hnorm
  rw [hn] at hnorm
  calc
    _ = (1 / ((k.factorial : ℝ) * ((n-k).factorial : ℝ))) *
      ((-1 : ℝ) ^ (n-k) * splitConvolution ν K φ k (n-k)) := by ring
    _ = _ := by rw [hnorm]; ring

#print axioms packetDifference_eq_packetMobius
#print axioms sum_powerset_group_card
#print axioms grouped_reverse_convolution_order_support

end GreavesSupport
