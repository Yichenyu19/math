import GreavesPalmFinite
import GreavesMarkIntegral
open Filter MeasureTheory GreavesSecondOrder Finset
open scoped Topology
noncomputable section
namespace GreavesQuadratic

def frontBlock (n k : ℕ) : Finset (Fin (n+k)) :=
  (univ : Finset (Fin n)).image (Fin.castAdd k)

def backBlock (n k : ℕ) : Finset (Fin (n+k)) :=
  (univ : Finset (Fin k)).image (Fin.natAdd n)

theorem front_lt_back {n k : ℕ} (i : Fin n) (j : Fin k) :
    Fin.castAdd k i < Fin.natAdd n j := by
  change i.val < n + j.val
  omega

theorem blocks_disjoint (n k : ℕ) : Disjoint (frontBlock n k) (backBlock n k) := by
  apply Finset.disjoint_left.mpr
  intro u hu hu'
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,hj⟩ := mem_image.mp hu'
  exact (front_lt_back i j).ne hj.symm

theorem blocks_union (n k : ℕ) : frontBlock n k ∪ backBlock n k = univ := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact iff_of_true (mem_union.mpr (Or.inl (mem_image_of_mem (Fin.castAdd k) (mem_univ j)))) (mem_univ _)
  · exact iff_of_true (mem_union.mpr (Or.inr (mem_image_of_mem (Fin.natAdd n) (mem_univ j)))) (mem_univ _)

theorem kernel_back {n k : ℕ} (K : Kernel) (y : Fin n → ℝ) (ω : Fin k → ℝ) :
    kernelOnPacket K (Fin.append y ω) (backBlock n k) = K k ω := by
  have hc : (backBlock n k).card = k := by
    rw [backBlock, card_image_of_injective _ (Fin.strictMono_natAdd n).injective]
    simp
  have h := orderEmbOfFin_unique hc
    (f := Fin.natAdd n) (fun j => mem_image_of_mem _ (mem_univ j)) (Fin.strictMono_natAdd n)
  rw [packet_card_eq K _ _ hc]
  apply congrArg (K k)
  funext j
  rw [← h,Fin.append_right]

theorem kernel_front_insert {n k : ℕ} (K : Kernel) (y : Fin n → ℝ) (ω : Fin k → ℝ)
    (i : Fin n) :
    kernelOnPacket K (Fin.append y ω) (insert (Fin.castAdd k i) (backBlock n k)) =
      withHead K (y i) k ω := by
  have hn : Fin.castAdd k i ∉ backBlock n k :=
    Finset.disjoint_left.mp (blocks_disjoint n k) (mem_image_of_mem _ (mem_univ i))
  have hc : (insert (Fin.castAdd k i) (backBlock n k)).card = k+1 := by
    rw [card_insert_of_notMem hn,backBlock,card_image_of_injective _ (Fin.strictMono_natAdd n).injective]
    simp
  let f : Fin (k+1) → Fin (n+k) := Fin.cons (Fin.castAdd k i) (Fin.natAdd n)
  have hf : StrictMono f := Fin.strictMono_cons.mpr ⟨front_lt_back i,Fin.strictMono_natAdd n⟩
  have hm : ∀ j, f j ∈ insert (Fin.castAdd k i) (backBlock n k) := by
    intro j
    cases j using Fin.cases with
    | zero => simp [f]
    | succ a => simp [f,backBlock]
  have h := orderEmbOfFin_unique hc hm hf
  rw [packet_card_eq K _ _ hc]
  apply congrArg (K (k+1))
  funext j
  rw [← h]
  cases j using Fin.cases <;> simp [f]

theorem high_append_formula {n k : ℕ} (K : Kernel) (y : Fin n → ℝ) (ω : Fin k → ℝ)
    (hy : ∀ i, 1/2 < y i) (hω : ∀ j, 0 < ω j)
    (hl : ∀ S : Finset (Fin (n+k)), 1 < ∑ i ∈ S, Fin.append y ω i →
      packetMobius (kernelOnPacket K (Fin.append y ω)) S = 0) :
    K (n+k) (Fin.append y ω) = K k ω + ∑ i : Fin n, (withHead K (y i) k ω - K k ω) := by
  have hp : ∀ i, 0 ≤ Fin.append y ω i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; linarith [hy j]
    · rw [Fin.append_right]; exact (hω j).le
  have hh : ∀ i ∈ frontBlock n k, 1/2 < Fin.append y ω i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    rw [Fin.append_left]; exact hy j
  have h := high_block_linear _ _ hp hl (blocks_disjoint n k) hh
  rw [blocks_union,kernelOnPacket_univ,kernel_back,frontBlock,
    Finset.sum_image (Fin.strictMono_castAdd k).injective.injOn] at h
  simp_rw [kernel_front_insert] at h
  exact h

#print axioms front_lt_back
#print axioms blocks_disjoint
#print axioms blocks_union
#print axioms kernel_back
#print axioms kernel_front_insert
#print axioms high_append_formula
end GreavesQuadratic
