import CP20.OrbitProduct

/-!
# Averaging a Sylow element in the rotational normalizer
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm MulAction Subgroup
namespace CP20.Monodromy
variable {G α : Type} [Group G] [MulAction G α]
variable {p : ℕ} [Fact p.Prime]

def localAction (P : Subgroup G) (x : α) : localGroup P x →* MulAut P :=
  P.normalizerMonoidHom.comp (Subgroup.inclusion (show localGroup P x ≤ normalizer P from inf_le_left))

theorem localAction_val {P : Subgroup G} {x : α} (l : localGroup P x) (u : P) :
    (localAction P x l u).val = l.val*u.val*l.val⁻¹ := rfl

omit [Fact p.Prime] in
theorem localAction_idx {P : Subgroup G} (x : α) (hc : ∀ u v : P, u*v = v*u)
    (hi : ¬p ∣ P.index) : ¬p ∣ (localAction P x).ker.index := by
  have hle : P.subgroupOf (localGroup P x) ≤ (localAction P x).ker := by
    intro l hl
    let w : P := ⟨l.val,mem_subgroupOf.mp hl⟩
    change localAction P x l = 1
    ext u
    change (localAction P x l u).val = u.val
    rw [localAction_val]
    have he : l.val*u.val = u.val*l.val := congrArg Subtype.val (hc w u)
    rw [he,mul_inv_cancel_right]
  exact fun h => hi ((h.trans (index_dvd_of_le hle)).trans (relIndex_dvd_index_of_le
    (le_localGroup P x)))

theorem localAction_agree {P : Subgroup G} {x : α} (hc : ∀ u v : P, u*v = v*u)
    (l : localGroup P x) (v : P) :
    localAction P x l v • x = v • x := by
  obtain ⟨w,hw⟩ := l.property.2
  have he : l.val⁻¹ • x = w⁻¹ • x := inv_smul_eq_iff.mpr (by rw [hw,smul_inv_smul])
  rw [Subgroup.smul_def,localAction_val,mul_smul,he,mul_smul]
  change l.val • v • w⁻¹ • x = _
  rw [← mul_smul,hw,hc,mul_smul,smul_inv_smul]

theorem average_mover [Finite G] {P : Subgroup G} {x : α} {v : P}
    (h : IsPGroup p P) (hc : ∀ u v : P, u*v = v*u)
    (hi : ¬p ∣ P.index) (hv : v • x ≠ x) :
    ∃ w : P, w • x ≠ x ∧ ∀ g ∈ localGroup P x, g*w.val = w.val*g := by
  let : CommGroup P := { (inferInstance : Group P) with mul_comm := hc }
  obtain ⟨O,ho,hm,hw⟩ := orbit_product (localAction P x) (localAction_idx x hc hi) v
  let w := ∏ u ∈ O, u
  refine ⟨w,?_,?_⟩
  · have he : w • x = v^O.card • x := by
      apply product_agrees
      intro u hu
      obtain ⟨l,rfl⟩ := hm u hu
      exact localAction_agree hc l v
    exact fun hh => hv (prime_power_fix h ho (he.symm.trans hh))
  intro g hg
  have he : g*w.val*g⁻¹ = w.val :=
    (localAction_val (P:=P) (x:=x) ⟨g,hg⟩ w).symm.trans (congrArg Subtype.val (hw _))
  exact (mul_inv_eq_iff_eq_mul.mp he)

end CP20.Monodromy
