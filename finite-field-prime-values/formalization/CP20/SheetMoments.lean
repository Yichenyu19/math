import CP20.PowerSums

/-!
# Section 7: sheet moments and their exact detection threshold
-/
noncomputable section
open scoped symmDiff
open Finset
namespace CP20.Wild
variable {K ι : Type} [Field K] {y c : ι → K} {H J : Finset ι} {i j : ℕ}

def D (c : ι → K) (H : Finset ι) := ∑ a ∈ H, (c a)⁻¹
def V (y c : ι → K) (H : Finset ι) := ∑ a ∈ H, y a / c a ^ 2
def M (y c : ι → K) (H : Finset ι) (i : ℕ) := ∑ a ∈ H, y a ^ (2*i) / c a

def Admissible (y c : ι → K) (H : Finset ι) : Prop := V y c H = 0

structure First (y c : ι → K) (H : Finset ι) (i : ℕ) : Prop where
  pos : 0 < i
  lt : i < H.card
  lower : ∀ j, j < i → M y c H j = 0
  ne : M y c H i ≠ 0

theorem M_zero : M y c H 0 = D c H := by simp [M,D]

theorem First.unique (h : First y c H i) (h' : First y c H j) : i = j := by
  rcases lt_trichotomy i j with hl|he|hg
  · exact False.elim (h.ne (h'.lower i hl))
  · exact he
  exact False.elim (h'.ne (h.lower j hg))

variable [CharP K 2]

theorem some_moment (hy : Set.InjOn y H) (hc : ∀ a ∈ H, c a ≠ 0)
    (hh : H.Nonempty) : ∃ i, i < H.card ∧ M y c H i ≠ 0 := by
  classical
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
  let f := fun i => y (e i) ^ 2
  let v := fun i => (c (e i))⁻¹
  have hf : Function.Injective f := by
    intro i j he
    apply e.injective
    apply Subtype.ext
    exact hy (e i).property (e j).property (frobenius_inj K 2 he)
  by_contra! h
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro i
    have he := e.sum_comp (fun a : ↥H => (c a)⁻¹ * (y a ^ 2)^i.val)
    change (∑ j, v j * f j ^ i.val) = _
    rw [show (∑ j, v j * f j ^ i.val) = _ from he,← h i i.isLt,M,
      ← Finset.sum_attach H]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [pow_mul,div_eq_mul_inv,mul_comm]
  obtain ⟨a,ha⟩ := hh
  have hi : v (e.symm ⟨a,ha⟩) ≠ 0 := by
    simp [v,hc a ha]
  exact hi (congrFun hv _)

theorem first_moment (hy : Set.InjOn y H) (hc : ∀ a ∈ H, c a ≠ 0)
    (hh : H.Nonempty) (hd : D c H = 0) : ∃! i, First y c H i := by
  classical
  have hex := some_moment hy hc hh
  let i := Nat.find hex
  have hi : i < H.card ∧ M y c H i ≠ 0 := Nat.find_spec hex
  have hp : 0 < i := Nat.pos_of_ne_zero fun h => hi.2 (by rw [h,M_zero,hd])
  have hl (j : ℕ) (hj : j < i) : M y c H j = 0 := by
    by_contra h
    exact Nat.find_min hex hj ⟨hj.trans hi.1,h⟩
  exact ⟨i,⟨hp,hi.1,hl,hi.2⟩,fun _ h => h.unique ⟨hp,hi.1,hl,hi.2⟩⟩

variable [DecidableEq ι]

theorem sum_xor (f : ι → K) (H J : Finset ι) :
    ∑ a ∈ H ∆ J, f a = ∑ a ∈ H, f a + ∑ a ∈ J, f a := by
  have hd : Disjoint (H \ J) (J \ H) := Finset.disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h).2 (mem_sdiff.mp h').1
  have hs : H \ (H ∩ J) = H \ J := by ext; simp
  have ht : J \ (H ∩ J) = J \ H := by ext; simp
  rw [Finset.symmDiff_def,sum_union hd,← sum_sdiff (f:=f) (inter_subset_left (s₁:=H) (s₂:=J)),
    ← sum_sdiff (f:=f) (inter_subset_right (s₁:=H) (s₂:=J)),hs,ht,add_add_add_comm,
    CharTwo.add_self_eq_zero,add_zero]

theorem Admissible.xor (h : Admissible y c H) (h' : Admissible y c J) :
    Admissible y c (H ∆ J) := by
  rw [Admissible,V,sum_xor]
  exact (congrArg₂ (· + ·) h h').trans (zero_add _)

theorem M_xor (i : ℕ) : M y c (H ∆ J) i = M y c H i + M y c J i :=
  sum_xor _ _ _

theorem First.xor_min (hi : First y c H i) (hj : First y c J j)
    {k : ℕ} (hk : First y c (H ∆ J) k) : min i j ≤ k := by
  by_contra! h
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  exact hk.ne (by rw [M_xor,hi.lower k h1,hj.lower k h2,zero_add])

theorem First.xor_strict (hi : First y c H i) (hj : First y c J j)
    {k : ℕ} (hk : First y c (H ∆ J) k) (hlt : i < j) : k = i := by
  have he := hi.xor_min hj hk
  rw [min_eq_left hlt.le] at he
  apply le_antisymm _ he
  by_contra! h
  have hh := hk.lower i h
  rw [M_xor,hj.lower i hlt,add_zero] at hh
  exact hi.ne hh

end CP20.Wild
