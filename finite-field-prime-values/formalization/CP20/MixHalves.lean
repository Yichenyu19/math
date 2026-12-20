import CP20.LocalAlternating

/-!
# The two supported halves merge when their partition is broken

This argument works in the image of the kernel on all other sheets,
even if the element mixing the halves itself moves those sheets.
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm MulAction Subgroup
namespace CP20.Monodromy
variable {α : Type} [Fintype α] [DecidableEq α]
variable {G : Subgroup (Perm α)} {A : Finset α}

theorem mix_generates (ha : LocalAlternating G A) (hb : LocalAlternating G Aᶜ)
    (ha' : 3 < A.card) (hb' : 3 < Aᶜ.card)
    {g : Perm α} (hn : ∀ f ∈ G, g*f*g⁻¹ ∈ G)
    {x y : α} (hx : x ∈ A) (hy : y ∈ A) (hx' : g x ∉ A) (hy' : g y ∈ A) :
    alternatingGroup α ≤ G := by
  have hne : y ≠ x := fun h => hx' (h ▸ hy')
  obtain ⟨f,hf,ht,hf',_⟩ := local_cycle ha ha' hy hx hne x
  let b := g*f*g⁻¹
  have he : b (g y) = g x := by
    rw [show b = _ from rfl,Perm.mul_apply,show g⁻¹ (g y) = y from g.symm_apply_apply y,Perm.mul_apply,hf']
  have hc : b.support.card = 3 := by
    rw [show b = _ from rfl,support_conj,Finset.card_map,ht.card_support]
  obtain ⟨r,hr,hr'⟩ := Finset.exists_mem_notMem_of_card_lt_card (hc.trans_lt ha')
  have hbr : b r = r := notMem_support.mp hr'
  have hxr : g x ≠ r := fun h => hx' (h.symm ▸ hr)
  have hyr : g y ≠ r := by
    intro h
    rw [h,hbr] at he
    exact hxr he.symm
  have hh (z : α) (hz : z ≠ r) : ∃ u ∈ G, u z = g y ∧ u r = r := by
    by_cases hz' : z ∈ A
    · exact local_point ha ha' hz' hy' hz hyr
    obtain ⟨u,hu,hu',hu''⟩ := local_point hb hb'
      (Finset.mem_compl.mpr hz') (Finset.mem_compl.mpr hx') hz hxr
    refine ⟨b⁻¹*u,G.mul_mem (G.inv_mem (hn f hf)) hu,?_,?_⟩
    · rw [Perm.mul_apply,hu',inv_eq_iff_eq]
      exact he.symm
    rw [Perm.mul_apply,hu'',inv_eq_iff_eq]
    exact hbr.symm
  obtain ⟨u,hu,_,hu',_⟩ := local_cycle ha ha' hy' hr hyr x
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem
    (isPreprimitive_of_is_two_pretransitive (bridge_transitive hh hu hu')) ht hf

variable {J ι : Type} [Group J] {D : ι → Type} [∀ i, Group (D i)]

def supported (f : J →* Perm α) (g : ∀ i, J →* D i) : Subgroup (Perm α) :=
  (⨅ i, (g i).ker).map f

omit [DecidableEq α] [Fintype α] in
theorem mem_supported {f : J →* Perm α} {g : ∀ i, J →* D i} {π : Perm α} :
    π ∈ supported f g ↔ ∃ u : J, f u = π ∧ ∀ i, g i u = 1 := by
  simp only [supported,Subgroup.mem_map,Subgroup.mem_iInf,MonoidHom.mem_ker,and_comm]

omit [DecidableEq α] [Fintype α] in
theorem supported_conj {f : J →* Perm α} {g : ∀ i, J →* D i}
    (v : J) (π : Perm α) (hπ : π ∈ supported f g) :
    f v * π * (f v)⁻¹ ∈ supported f g := by
  obtain ⟨u,rfl,hu⟩ := mem_supported.mp hπ
  refine mem_supported.mpr ⟨v*u*v⁻¹,by simp,fun i => ?_⟩
  simp [hu]

theorem independent_merged {f : J →* Perm α} {g : ∀ i, J →* D i}
    (ha : LocalAlternating (supported f g) A) (hb : LocalAlternating (supported f g) Aᶜ)
    (ha' : 3 < A.card) (hb' : 3 < Aᶜ.card) {v : J}
    {x y : α} (hx : x ∈ A) (hy : y ∈ A) (hx' : f v x ∉ A) (hy' : f v y ∈ A)
    (π : Perm α) (hπ : π ∈ alternatingGroup α) :
    ∃ u : J, f u = π ∧ ∀ i, g i u = 1 :=
  mem_supported.mp (mix_generates ha hb ha' hb' (supported_conj v) hx hy hx' hy' hπ)

end CP20.Monodromy
