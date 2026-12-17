import GreavesMarkAlgebra

open Filter MeasureTheory GreavesSecondOrder Finset
open scoped Topology
noncomputable section
namespace GreavesQuadratic

theorem marginal_expansion {ι : Type*} [DecidableEq ι] (C : Finset ι → ℝ)
    {T : Finset ι} {a : ι} (ha : a ∉ T) :
    C (insert a T) - C T = ∑ S ∈ T.powerset, packetMobius C (insert a S) := by
  rw [packetMobius_inversion C (insert a T),sum_powerset_insert ha,
    ← packetMobius_inversion C T,add_sub_cancel_left]

theorem high_pair_zero {ι : Type*} [DecidableEq ι] (C : Finset ι → ℝ) (x : ι → ℝ)
    (hp : ∀ i, 0 ≤ x i) (hl : ∀ S, 1 < ∑ i ∈ S, x i → packetMobius C S = 0)
    {a b : ι} (hne : a ≠ b) (ha : 1/2 < x a) (hb : 1/2 < x b)
    {S : Finset ι} (ha' : a ∈ S) (hb' : b ∈ S) : packetMobius C S = 0 := by
  apply hl
  have hs : ({a,b}:Finset ι) ⊆ S := by
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · exact ha'
    · rw [mem_singleton.mp h]; exact hb'
  have ht := Finset.sum_le_sum_of_subset_of_nonneg hs (f := x) (fun i _ _ => hp i)
  rw [Finset.sum_pair hne] at ht
  linarith

theorem marginal_high_stable {ι : Type*} [DecidableEq ι] (C : Finset ι → ℝ) (x : ι → ℝ)
    (hp : ∀ i, 0 ≤ x i) (hl : ∀ S, 1 < ∑ i ∈ S, x i → packetMobius C S = 0)
    {a : ι} (ha : 1/2 < x a) {T U : Finset ι} (htu : T ⊆ U) (hau : a ∉ U)
    (hh : ∀ b ∈ U, b ∉ T → 1/2 < x b) :
    C (insert a U)-C U = C (insert a T)-C T := by
  rw [marginal_expansion C hau,marginal_expansion C (notMem_mono htu hau)]
  symm
  apply Finset.sum_subset (Finset.powerset_mono.mpr htu)
  intro S hS hS'
  have hsu := Finset.mem_powerset.mp hS
  have hst := mt Finset.mem_powerset.mpr hS'
  obtain ⟨b,hb,hb'⟩ := Finset.not_subset.mp hst
  have hne : a ≠ b := by rintro rfl; exact hau (hsu hb)
  exact high_pair_zero C x hp hl hne ha (hh b (hsu hb) hb') (mem_insert_self _ _)
    (mem_insert_of_mem hb)

theorem high_block_linear {ι : Type*} [DecidableEq ι] (C : Finset ι → ℝ) (x : ι → ℝ)
    (hp : ∀ i, 0 ≤ x i) (hl : ∀ S, 1 < ∑ i ∈ S, x i → packetMobius C S = 0)
    {T H : Finset ι} (hd : Disjoint H T) (hh : ∀ a ∈ H, 1/2 < x a) :
    C (H ∪ T) = C T + ∑ a ∈ H, (C (insert a T) - C T) := by
  induction H using Finset.induction_on with
  | empty => simp
  | insert a H ha ih =>
    obtain ⟨haT,hHT⟩ := Finset.disjoint_insert_left.mp hd
    have hh' : ∀ b ∈ H, 1/2 < x b := fun b hb => hh b (mem_insert_of_mem hb)
    have hm := marginal_high_stable C x hp hl (hh a (mem_insert_self _ _))
      (show T ⊆ H ∪ T from subset_union_right)
      (show a ∉ H ∪ T by simp [ha,haT])
      (fun b hb hb' => hh' b ((mem_union.mp hb).resolve_right hb'))
    rw [Finset.insert_union, Finset.sum_insert ha]
    linarith only [hm,ih hHT hh']

#print axioms marginal_expansion
#print axioms high_pair_zero
#print axioms marginal_high_stable
#print axioms high_block_linear
end GreavesQuadratic
