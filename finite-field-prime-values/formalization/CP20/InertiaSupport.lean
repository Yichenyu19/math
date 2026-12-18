import CP20.InertiaLengths

/-!
# Section 6: alternating group from the inertia orbit data
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm MulAction Subgroup
namespace CP20.Monodromy
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G I : Subgroup (Perm α)} {p l : ℕ} [Fact p.Prime] [Fact l.Prime]

theorem inertia_support (N : Subgroup I) (hn : IsPGroup p N)
    (hc : ∀ g u : I, g*u*g⁻¹*u⁻¹ ∈ N)
    (x : α) (hx : l ∣ (orbit I x).ncard)
    (hy : ∀ y ∉ orbit I x, ¬l ∣ (orbit I y).ncard ∧
      ∀ a : ℕ, p^a ∣ (orbit I y).ncard → p^a < l) :
    ∃ f : Perm α, f ∈ I ∧ f ≠ 1 ∧ f.support.card ≤ (orbit I x).ncard := by
  obtain ⟨P⟩ := Sylow.nonempty (p:=l) (G:=I)
  have hs := sylow_moves (stabilizer I x) P (by rwa [index_stabilizer])
  obtain ⟨f,hf,hf'⟩ := Set.not_subset.mp (show ¬(↑(P:Subgroup I) : Set I) ⊆
    (stabilizer I x : Set I) from hs)
  refine ⟨f.val,f.property,?_,?_⟩
  · intro he
    apply hf'
    change f ∈ stabilizer I x
    rw [mem_stabilizer_iff,Subgroup.smul_def,he,one_smul]
  · rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_
    intro y hy'
    by_contra hh
    obtain ⟨h1,h2⟩ := hy y hh
    rw [← index_stabilizer] at h1 h2
    exact mem_support.mp hy' (mem_stabilizer_iff.mp
      (sylow_fixes (stabilizer I y) N P hn hc h1 h2 hf))

theorem alternating_from_orbits {s E e b v j m : ℕ}
    (hE : E ≤ s) (hs : 0 < s) (hα : 10^6*s^6 ≤ Fintype.card α)
    (ht : IsMultiplyPretransitive G α 3) (hi : I ≤ G)
    (N : Subgroup I) (hn : IsPGroup p N) (hc : ∀ g u : I, g*u*g⁻¹*u⁻¹ ∈ N)
    (he : 0 < e) (he' : e ≤ E) (hb : 0 < b) (hb' : b ≤ 2) (hv : v ≤ 2)
    (hl : 2*E < l) (hl' : l < 4*E)
    (hm : j ≤ m) (hm' : l ∣ m) (hm'' : p ∣ m)
    (hj : ¬l ∣ j) (hj' : ¬p ∣ j) (hj'' : j ≤ 2*l) (ha : l ∣ e*v*j-1)
    (x : α) (hx : (orbit I x).ncard = e*v*j-1)
    (hy : ∀ y ∉ orbit I x, (orbit I y).ncard = 1 ∨ (orbit I y).ncard = e*j ∨
      (orbit I y).ncard = b*e*(m-j)) :
    alternatingGroup α ≤ G := by
  have hh : b*e < l := (Nat.mul_le_mul hb' he').trans_lt hl
  obtain ⟨f,hf,hf',hsize⟩ := inertia_support N hn hc x (by rwa [hx] : l ∣ (orbit I x).ncard)
    (fun y h => other_lengths he hb hh hm hm' hm'' hj hj' (hy y h))
  refine small_support_paper hE hs hα ht (hi hf) hf' (hsize.trans ?_)
  rw [hx]
  calc
    _ ≤ e*v*j := Nat.sub_le _ _
    _ ≤ E*2*(8*E) := Nat.mul_le_mul (Nat.mul_le_mul he' hv) (by omega)
    _ = _ := by ring

end CP20.Monodromy
