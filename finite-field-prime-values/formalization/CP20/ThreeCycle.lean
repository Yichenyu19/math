import CP20.Displacement

/-!
# Section 6: a commutator supported on exactly three letters
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm
namespace CP20.Monodromy
variable {α : Type} [Fintype α] [DecidableEq α] {f g : Perm α} {a : α}

theorem hit_commutator (hf : a ∈ f.support) (hg : a ∈ g.support)
    (hi : ∀ x ∈ f.support, x ∈ g.support → x = a) :
    (f*g*f⁻¹*g⁻¹).IsThreeCycle := by
  have hfa := mem_support.mp hf
  have hga := mem_support.mp hg
  have hfg : f a ≠ g a := fun e => hfa (hi _ (apply_mem_support.mpr hf)
    (by rw [e]; exact apply_mem_support.mpr hg))
  have gfix {x} (h : x ∈ f.support) (hx : x ≠ a) : g x = x :=
    notMem_support.mp fun he => hx (hi _ h he)
  have ffix {x} (h : x ∈ g.support) (hx : x ≠ a) : f x = x :=
    notMem_support.mp fun he => hx (hi _ he h)
  have ca₁ (s : Perm α) (x : α) : s⁻¹ (s x) = x := s.symm_apply_apply x
  have ca₂ (s : Perm α) (x : α) : s (s⁻¹ x) = x := s.apply_symm_apply x
  have fa := ffix (apply_mem_support.mpr hg) hga
  have ig {x} (h : x ∈ f.support) (hx : x ≠ a) : g⁻¹ x = x :=
    inv_eq_iff_eq.mpr (gfix h hx).symm
  have jf {x} (h : x ∈ g.support) (hx : x ≠ a) : f⁻¹ x = x :=
    inv_eq_iff_eq.mpr (ffix h hx).symm
  have fm {x} (h : x ∈ f.support) : f⁻¹ x ∈ f.support := by
    rw [← support_inv f];exact apply_mem_support.mpr (by rwa [support_inv])
  have gm {x} (h : x ∈ g.support) : g⁻¹ x ∈ g.support := by
    rw [← support_inv g];exact apply_mem_support.mpr (by rwa [support_inv])
  let C := f*g*f⁻¹*g⁻¹
  have cf : C (f a) = g a := by
    simp only [C,Perm.mul_apply,ca₁,ig (apply_mem_support.mpr hf) hfa,fa]
  have cg : C (g a) = a := by
    simp only [C,Perm.mul_apply,ca₁,ca₂,gfix (fm hf) ((not_congr inv_eq_iff_eq).mpr hfa.symm)]
  have ca : C a = f a := by
    simp only [C,Perm.mul_apply,ca₂,jf (gm hg) ((not_congr inv_eq_iff_eq).mpr hga.symm)]
  have hs : C.support = {a,f a,g a} := by
    ext y
    rw [mem_support,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hy
      by_contra! h
      rcases h with ⟨hya,hyf,hyg⟩
      apply hy
      by_cases hgy : y ∈ g.support
      · have hgy' := jf (gm hgy) ((not_congr inv_eq_iff_eq).mpr hyg)
        simp only [C,Perm.mul_apply,ca₂,hgy',ffix hgy hya]
      have hgy' := notMem_support.mp hgy
      have hgi := inv_eq_iff_eq.mpr hgy'.symm
      by_cases hfy : y ∈ f.support
      · have hfy' := gfix (fm hfy) ((not_congr inv_eq_iff_eq).mpr hyf)
        simp only [C,Perm.mul_apply,ca₂,hgi,hfy']
      have hfy' := notMem_support.mp hfy
      simp only [C,Perm.mul_apply,hgi,inv_eq_iff_eq.mpr hfy'.symm,hgy',hfy']
    · rintro (rfl|rfl|rfl)
      · rw [ca];exact hfa
      · rw [cf];exact hfg.symm
      · rw [cg];exact hga.symm
  exact card_support_eq_three_iff.mp (by change C.support.card = 3;rw [hs];simp [hfa.symm,hga.symm,hfg])

end CP20.Monodromy
