import GreavesCardinalMean
import Mathlib.Order.Fin.Tuple

open Filter MeasureTheory GreavesSecondOrder Finset
open scoped Topology
noncomputable section
namespace GreavesQuadratic

def withHead (K : Kernel) (x : ℝ) : Kernel :=
  fun n ω => K (n+1) (Fin.cons x ω)

def markedKernel (K : Kernel) (a b : ℝ) : Kernel :=
  fun n ω => ∫ x in Set.Ioo 0 b, W a x * withHead K x n ω

theorem packet_card_eq {n : ℕ} (K : Kernel) (ω : Fin n → ℝ) (S : Finset (Fin n))
    {k : ℕ} (h : S.card = k) :
    kernelOnPacket K ω S = K k (fun i => ω (S.orderEmbOfFin h i)) := by
  subst k
  rfl

theorem packet_succ {n : ℕ} (K : Kernel) (x : ℝ) (ω : Fin n → ℝ) (S : Finset (Fin n)) :
    kernelOnPacket K (Fin.cons x ω) (S.image Fin.succ) = kernelOnPacket K ω S := by
  let f := fun i => (packetOrderEmb S i).succ
  have hcard : (S.image Fin.succ).card = S.card := card_image_of_injective S (Fin.succ_injective n)
  have hf : StrictMono f := Fin.strictMono_succ.comp (packetOrderEmb S).strictMono
  have hm : ∀ i, f i ∈ S.image Fin.succ := fun i =>
    mem_image.mpr ⟨_,orderEmbOfFin_mem S rfl i,rfl⟩
  have h := orderEmbOfFin_unique hcard hm hf
  rw [packet_card_eq K _ _ hcard]
  apply congrArg (K S.card)
  funext i
  rw [← h]
  exact Fin.cons_succ _ _ _

theorem packet_head {n : ℕ} (K : Kernel) (x : ℝ) (ω : Fin n → ℝ) (S : Finset (Fin n)) :
    kernelOnPacket K (Fin.cons x ω) (insert 0 (S.image Fin.succ)) =
      kernelOnPacket (withHead K x) ω S := by
  let g := fun i => (packetOrderEmb S i).succ
  let f : Fin (S.card+1) → Fin (n+1) := Fin.cons 0 g
  have hcard : (insert 0 (S.image Fin.succ)).card = S.card+1 := by
    rw [card_insert_of_notMem (by simp),card_image_of_injective S (Fin.succ_injective n)]
  have hf : StrictMono f :=
    Fin.strictMono_cons.mpr ⟨fun _ => Fin.succ_pos _, Fin.strictMono_succ.comp (packetOrderEmb S).strictMono⟩
  have hm : ∀ i, f i ∈ insert 0 (S.image Fin.succ) := by
    intro i
    cases i using Fin.cases with
    | zero => simp [f]
    | succ j =>
      rw [show f j.succ = g j by simp [f]]
      exact mem_insert_of_mem (mem_image.mpr ⟨_,orderEmbOfFin_mem S rfl j,rfl⟩)
  have h := orderEmbOfFin_unique hcard hm hf
  rw [packet_card_eq K _ _ hcard]
  apply congrArg (K (S.card+1))
  funext i
  rw [← h]
  cases i using Fin.cases with
  | zero => simp [f]
  | succ j => simp [f,g,sortedPacket]

theorem packetMobius_succ {n : ℕ} (C : Finset (Fin (n+1)) → ℝ) :
    packetMobius C (univ.image (Fin.succ : Fin n → Fin (n+1))) =
      packetMobius (fun S : Finset (Fin n) => C (S.image Fin.succ)) univ := by
  unfold packetMobius
  rw [powerset_image, sum_image (image_injOn_powerset_of_injOn (Fin.succ_injective n).injOn)]
  apply Finset.sum_congr rfl
  intro S _
  rw [card_image_of_injective S (Fin.succ_injective n),card_image_of_injective _ (Fin.succ_injective n)]

/-- Marked first-difference identity, pointwise before integrating in x. -/
theorem packetMobius_withHead {n : ℕ} (K : Kernel) (x : ℝ) (ω : Fin n → ℝ) :
    packetMobius (kernelOnPacket (withHead K x) ω) univ =
    packetMobius (kernelOnPacket K (Fin.cons x ω)) univ + packetMobius (kernelOnPacket K ω) univ := by
  let U := (univ : Finset (Fin n)).image Fin.succ
  have h : 0 ∉ U := by simp [U]
  have hu : insert 0 U = (univ : Finset (Fin (n+1))) := by
    ext i
    cases i using Fin.cases <;> simp [U]
  have hs := packetMobius_insert (kernelOnPacket K (Fin.cons x ω)) h
  rw [hu] at hs
  unfold U at hs
  rw [packetMobius_succ,packetMobius_succ] at hs
  simp_rw [packet_succ,packet_head] at hs
  exact (eq_sub_iff_add_eq.mp hs).symm

#print axioms packet_card_eq
#print axioms packet_succ
#print axioms packet_head
#print axioms packetMobius_succ
#print axioms packetMobius_withHead
end GreavesQuadratic
