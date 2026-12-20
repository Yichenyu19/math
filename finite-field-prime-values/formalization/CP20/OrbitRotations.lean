import CP20.ReverseOrbit

/-!
# Aligning the Sylow subgroups without losing local rotations
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm MulAction Subgroup
namespace CP20.Monodromy
variable {G α : Type} [Group G] [MulAction G α] {p : ℕ}

def rotates (P : Subgroup G) (x : α) : Subgroup G where
  carrier := {g | ∃ u : P, ∀ v : P, g • v • x = u • v • x}
  one_mem' := ⟨1,fun _ => by rw [one_smul,one_smul]⟩
  mul_mem' := by
    rintro a b ⟨u,hu⟩ ⟨w,hw⟩
    refine ⟨u*w,fun v => ?_⟩
    rw [mul_smul,hw,← mul_smul w,hu,mul_smul,mul_smul]
  inv_mem' := by
    rintro a ⟨u,hu⟩
    refine ⟨u⁻¹,fun v => ?_⟩
    rw [inv_smul_eq_iff,← mul_smul u⁻¹,hu,mul_smul,smul_inv_smul]

theorem le_rotates (P : Subgroup G) (x : α) : P ≤ rotates P x :=
  fun g hg => ⟨⟨g,hg⟩,fun _ => rfl⟩

theorem conjugate_rotates (P : Sylow p G) (g : G) {x y : α}
    (hc : ∀ u v : P, ∀ z : α, u • v • z = v • u • z)
    (hx : ∀ v : P, g • v • x = v • x)
    (hy : ∀ v : P, g • v • y = v⁻¹ • y) :
    (↑(g • P) : Subgroup G) ≤ rotates P x ⊓ rotates P y := by
  intro z hz
  change z ∈ (↑(g • P) : Set G) at hz
  rw [Sylow.coe_smul] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  let w : P := ⟨u,hu⟩
  change g*u*g⁻¹ ∈ _
  constructor
  · refine ⟨w,fun v => ?_⟩
    have he : g⁻¹ • v • x = v • x := inv_smul_eq_iff.mpr (hx v).symm
    rw [mul_smul,he,mul_smul]
    change g • w • v • x = _
    rw [← mul_smul,hx,mul_smul]
  · refine ⟨w⁻¹,fun v => ?_⟩
    have he : g⁻¹ • v • y = v⁻¹ • y := inv_smul_eq_iff.mpr (by rw [hy,inv_inv])
    rw [mul_smul,he,mul_smul]
    change g • w • v⁻¹ • y = _
    rw [← mul_smul,hy,mul_inv_rev,inv_inv,mul_smul,hc]

variable [Finite G] [Fact p.Prime]

theorem align_sylows (P : Sylow p G) {J : Subgroup G} (g : G)
    (hp : (P:Subgroup G) ≤ J) (hg : (↑(g • P) : Subgroup G) ≤ J) :
    ∃ h ∈ J, h*g ∈ normalizer (P:Subgroup G) := by
  obtain ⟨h,hh⟩ := exists_smul_eq J ((g • P).subtype hg) (P.subtype hp)
  simp_rw [Sylow.smul_subtype,Subgroup.smul_def,smul_smul] at hh
  exact ⟨h.val,h.property,Sylow.smul_eq_iff_mem_normalizer.mp (Sylow.subtype_injective hh)⟩

def localGroup (P : Subgroup G) (x : α) : Subgroup G :=
  normalizer P ⊓ rotates P x

omit [Finite G] in
theorem le_localGroup (P : Subgroup G) (x : α) : P ≤ localGroup P x :=
  le_inf P.le_normalizer (le_rotates P x)

theorem reverse_aligned [Finite α] {t : ℕ} (ht : IsMultiplyPretransitive G α t)
    (hn : t ≤ Nat.card α) (hp : 2*p ≤ t) (hn' : Nat.card α < p^2)
    (P : Sylow p G) {x y : α} (hy : y ∉ orbit P x) :
    ∃ n ∈ localGroup (P:Subgroup G) x, ∃ u : P, ∀ v : P, n • v • y = u • v⁻¹ • y := by
  obtain ⟨g,hx,hy'⟩ := reverse_pair ht hn hp hn' _ P.isPGroup' hy
  obtain ⟨h,⟨hh,hh'⟩,hw⟩ := align_sylows P g (le_inf (le_rotates (P:Subgroup G) x) (le_rotates (P:Subgroup G) y))
    (conjugate_rotates P g (tiny_commute P.isPGroup' hn') hx hy')
  have hgr : g ∈ rotates (P:Subgroup G) x := ⟨1,fun v => (hx v).trans (one_smul P _).symm⟩
  obtain ⟨u,hu⟩ := hh'
  exact ⟨h*g,⟨hw,(rotates (P:Subgroup G) x).mul_mem hh hgr⟩,u,fun v => by rw [mul_smul,hy'];exact hu _⟩

end CP20.Monodromy
