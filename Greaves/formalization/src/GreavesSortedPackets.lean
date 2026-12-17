import GreavesPacketMobius
import GreavesIIDSubsets
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases

namespace GreavesSecondOrder
open Finset MeasureTheory Set
open scoped BigOperators ENNReal

noncomputable def packetOrderEmb {ι : Type*} [LinearOrder ι] (S : Finset ι) :
    Fin S.card ↪o ι :=
  S.orderEmbOfFin rfl

noncomputable def sortedPacket {ι : Type*} [LinearOrder ι] (S : Finset ι) (ω : ι → ℝ) :
    Fin S.card → ℝ :=
  fun j => ω (packetOrderEmb S j)

noncomputable def kernelOnPacket {ι : Type*} [LinearOrder ι]
    (K : (n : Nat) → (Fin n → ℝ) → ℝ) (ω : ι → ℝ) (S : Finset ι) : ℝ :=
  K S.card (sortedPacket S ω)

def kernelSingleton (K : (n : Nat) → (Fin n → ℝ) → ℝ) (x : ℝ) : ℝ :=
  K 1 (fun _ => x)

def kernelPair (K : (n : Nat) → (Fin n → ℝ) → ℝ) (x y : ℝ) : ℝ :=
  K 2 (fun i => if i=0 then x else y)

private theorem kernelOnPacket_card {ι : Type*} [LinearOrder ι]
    (K : (n : Nat) → (Fin n → ℝ) → ℝ) (ω : ι → ℝ) (S : Finset ι)
    {k : Nat} (hk : S.card = k) :
    kernelOnPacket K ω S = K k (fun i => ω (S.orderEmbOfFin hk i)) := by
  subst k
  rfl

theorem kernelOnPacket_empty {ι : Type*} [LinearOrder ι]
    (K : (n : Nat) → (Fin n → ℝ) → ℝ) (ω : ι → ℝ) :
    kernelOnPacket K ω ∅ = K 0 Fin.elim0 := by
  rw [kernelOnPacket_card K ω ∅ Finset.card_empty]
  congr 1
  funext i
  exact Fin.elim0 i

theorem kernelOnPacket_univ (K : (n : Nat) → (Fin n → ℝ) → ℝ) {n : Nat}
    (ω : Fin n → ℝ) : kernelOnPacket K ω univ = K n ω := by
  have hk : (univ : Finset (Fin n)).card = n := by simp
  have h := Finset.orderEmbOfFin_unique (s := (univ : Finset (Fin n))) hk
    (f := id) (fun _ => Finset.mem_univ _) (fun _ _ h => h)
  rw [kernelOnPacket_card K ω _ hk]
  exact congrArg (K n) (by funext j; rw [← h]; rfl)

theorem kernelOnPacket_singleton {ι : Type*} [LinearOrder ι]
    (K : (n : Nat) → (Fin n → ℝ) → ℝ) (ω : ι → ℝ) (i : ι) :
    kernelOnPacket K ω {i} = kernelSingleton K (ω i) := by
  rw [kernelOnPacket_card K ω {i} (Finset.card_singleton i)]
  simp [kernelSingleton,Finset.orderEmbOfFin_singleton]

theorem kernelOnPacket_pair {ι : Type*} [LinearOrder ι]
    (K : (n : Nat) → (Fin n → ℝ) → ℝ) (ω : ι → ℝ) {i j : ι} (hij : i < j) :
    kernelOnPacket K ω {i,j} = kernelPair K (ω i) (ω j) := by
  let f : Fin 2 → ι := fun z => if z=0 then i else j
  have hf : StrictMono f := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hk : ({i,j} : Finset ι).card = 2 := Finset.card_pair_eq_two_iff.mpr hij.ne
  have h := Finset.orderEmbOfFin_unique (s := ({i,j} : Finset ι)) hk
    (f := f) (fun z => by fin_cases z <;> simp [f]) hf
  rw [kernelOnPacket_card K ω {i,j} hk]
  unfold kernelPair
  congr 1
  funext z
  rw [← h]
  by_cases hz : z = 0 <;> simp [f,hz]

/-- The increasing enumeration of a subpacket of a subpacket agrees
with the increasing enumeration of its image in the original labels. -/
theorem sortedPacket_ordered_image {ι : Type*} [LinearOrder ι] (S : Finset ι)
    (V : Finset (Fin S.card)) (ω : ι → ℝ) (K : (n : Nat) → (Fin n → ℝ) → ℝ) :
    kernelOnPacket K ω (V.image (packetOrderEmb S)) =
      kernelOnPacket K (sortedPacket S ω) V := by
  classical
  have hk : (V.image (packetOrderEmb S)).card = V.card :=
    Finset.card_image_of_injective V (packetOrderEmb S).injective
  let f : Fin V.card → ι := fun j => packetOrderEmb S (packetOrderEmb V j)
  have hStrict : StrictMono f := (packetOrderEmb S).strictMono.comp (packetOrderEmb V).strictMono
  have hMem : ∀ j, f j ∈ V.image (packetOrderEmb S) := fun j =>
    Finset.mem_image.mpr ⟨_, Finset.orderEmbOfFin_mem V rfl j, rfl⟩
  have hEq := Finset.orderEmbOfFin_unique hk hMem hStrict
  rw [kernelOnPacket_card K ω _ hk]
  exact congrArg (K V.card) (by funext j; rw [← hEq]; rfl)

/-- Reindex the entire alternating sum, not just its top packet. -/
theorem kernelMobius_sortedPacket {ι : Type*} [LinearOrder ι]
    (K : (n : Nat) → (Fin n → ℝ) → ℝ) (ω : ι → ℝ) (S : Finset ι) :
    packetMobius (kernelOnPacket K ω) S =
      packetMobius (kernelOnPacket K (sortedPacket S ω)) univ := by
  classical
  have hI : (univ : Finset (Fin S.card)).image (packetOrderEmb S) = S :=
    Finset.image_orderEmbOfFin_univ S rfl
  have hPow : S.powerset = (univ : Finset (Fin S.card)).powerset.image
      (fun V => V.image (packetOrderEmb S)) := by
    calc
      _ = ((univ : Finset (Fin S.card)).image (packetOrderEmb S)).powerset :=
        congrArg Finset.powerset hI.symm
      _ = _ := Finset.powerset_image
  unfold packetMobius
  rw [hPow, Finset.sum_image
    (Finset.image_injOn_powerset_of_injOn (packetOrderEmb S).injective.injOn)]
  apply Finset.sum_congr rfl
  intro V _
  rw [Finset.card_image_of_injective V (packetOrderEmb S).injective,
    Finset.card_univ, Fintype.card_fin, sortedPacket_ordered_image]

theorem sortedPacket_sum {ι : Type*} [LinearOrder ι] (S : Finset ι)
    (ω : ι → ℝ) : (∑ i, sortedPacket S ω i) = ∑ i ∈ S, ω i := by
  have he := Finset.map_orderEmbOfFin_univ S rfl
  calc
    _ = ∑ i ∈ (univ : Finset (Fin S.card)).map (packetOrderEmb S).toEmbedding, ω i := by
      rw [Finset.sum_map]
      rfl
    _ = _ := by
      change (∑ i ∈ Finset.map (S.orderEmbOfFin rfl).toEmbedding Finset.univ, ω i) = _
      rw [he]

/-- Even when the omitted coordinates have infinite total mass, the
projection takes null sets back to null sets. -/
theorem sortedPacket_quasiMeasurePreserving {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Finset ι) :
    Measure.QuasiMeasurePreserving (sortedPacket S)
      (Measure.pi (fun _ : ι => (volume : Measure ℝ)))
      (Measure.pi (fun _ : Fin S.card => (volume : Measure ℝ))) := by
  classical
  have hSplit := measurePreserving_piEquivPiSubtypeProd
    (α := fun _ : ι => ℝ) (fun _ => (volume : Measure ℝ)) (fun i => i ∈ S)
  have hft : Subtype.fintype (fun i : ι => i ∈ S) = Finset.Subtype.fintype S :=
    Subsingleton.elim _ _
  rw [hft] at hSplit
  have hProj := Measure.quasiMeasurePreserving_fst
    (μ := Measure.pi (fun _ : S => (volume : Measure ℝ)))
    (ν := Measure.pi (fun _ : {i // i ∉ S} => (volume : Measure ℝ)))
  have hReindex := measurePreserving_piCongrLeft
    (α := fun _ : Fin S.card => ℝ) (fun _ => (volume : Measure ℝ))
    (S.orderIsoOfFin rfl).symm.toEquiv
  convert (hReindex.quasiMeasurePreserving.comp (hProj.comp hSplit.quasiMeasurePreserving)) using 1
  funext ω j
  simp [sortedPacket, packetOrderEmb, Function.comp_def, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_eq_cast, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]


/-- Assemble the exact a.e. hypotheses that the quadratic proof needs
from one cardinality-indexed kernel and its actual alternating transform. -/
theorem cardinal_kernel_ae_packets
    (K : (n : Nat) → (Fin n → ℝ) → ℝ) (hEmpty : K 0 Fin.elim0 = 1)
    (hNonnegative : ∀ n, ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)), 0 ≤ K n ω)
    (hLevel : ∀ n, ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)),
      1 < ∑ i, ω i → packetMobius (kernelOnPacket K ω) univ = 0)
    (n : Nat) :
    ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)),
      kernelOnPacket K ω ∅ = 1 ∧ 0 ≤ kernelOnPacket K ω univ ∧
      (∀ S : Finset (Fin n), 1 < ∑ i ∈ S, ω i → packetMobius (kernelOnPacket K ω) S = 0) ∧
      (∀ i, kernelOnPacket K ω {i} = kernelSingleton K (ω i)) ∧
      (∀ i j, i < j → kernelOnPacket K ω {i,j} = kernelPair K (ω i) (ω j)) := by
  have hAll : ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)),
      ∀ S : Finset (Fin n), 1 < ∑ i ∈ S, ω i → packetMobius (kernelOnPacket K ω) S = 0 := by
    rw [ae_all_iff]
    intro S
    have h := (sortedPacket_quasiMeasurePreserving S).tendsto_ae.eventually (hLevel S.card)
    filter_upwards [h] with ω hω
    intro hSize
    rw [kernelMobius_sortedPacket]
    exact hω (by rwa [sortedPacket_sum])
  filter_upwards [hAll,hNonnegative n] with ω hw hp
  exact ⟨(kernelOnPacket_empty K ω).trans hEmpty,by rwa [kernelOnPacket_univ],hw,
    fun i => kernelOnPacket_singleton K ω i, fun _ _ hij => kernelOnPacket_pair K ω hij⟩

theorem halfShift_volume_preserving :
    MeasurePreserving (fun u : ℝ => 1/2-u) (volume : Measure ℝ) volume := by
  have hNeg : (volume : Measure ℝ).IsNegInvariant :=
    ⟨by simpa [Measure.neg_def] using Real.map_volume_mul_left (a := -1) (by norm_num)⟩
  exact (volume : Measure ℝ).measurePreserving_sub_left (1/2)

/-- Reflect every Lebesgue coordinate through y=1/2-u. -/
theorem cardinal_kernel_ae_half_shift
    (K : (n : Nat) → (Fin n → ℝ) → ℝ) (hEmpty : K 0 Fin.elim0 = 1)
    (hNonnegative : ∀ n, ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)), 0 ≤ K n ω)
    (hLevel : ∀ n, ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)),
      1 < ∑ i, ω i → packetMobius (kernelOnPacket K ω) univ = 0)
    (n : Nat) :
    let C : (Fin n → ℝ) → Finset (Fin n) → ℝ := fun ω => kernelOnPacket K (fun i => 1/2-ω i)
    ∀ᵐ ω ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ)),
      C ω ∅ = 1 ∧ 0 ≤ C ω univ ∧
      (∀ S : Finset (Fin n), 1 < ∑ i ∈ S, (1/2-ω i) → packetMobius (C ω) S = 0) ∧
      (∀ i, C ω {i} = kernelSingleton K (1/2-ω i)) ∧
      (∀ i j, i < j → C ω {i,j} = kernelPair K (1/2-ω i) (1/2-ω j)) := by
  dsimp
  have hmp := measurePreserving_pi
    (fun _ : Fin n => (volume : Measure ℝ)) (fun _ : Fin n => (volume : Measure ℝ))
    (fun _ : Fin n => halfShift_volume_preserving)
  exact hmp.quasiMeasurePreserving.tendsto_ae.eventually
    (cardinal_kernel_ae_packets K hEmpty hNonnegative hLevel n)

#print axioms kernelOnPacket_card
#print axioms kernelOnPacket_empty
#print axioms kernelOnPacket_univ
#print axioms kernelOnPacket_singleton
#print axioms kernelOnPacket_pair
#print axioms sortedPacket_ordered_image
#print axioms kernelMobius_sortedPacket
#print axioms sortedPacket_sum
#print axioms sortedPacket_quasiMeasurePreserving
#print axioms cardinal_kernel_ae_packets
#print axioms halfShift_volume_preserving
#print axioms cardinal_kernel_ae_half_shift
end GreavesSecondOrder

#print axioms GreavesSecondOrder.kernelOnPacket_card
