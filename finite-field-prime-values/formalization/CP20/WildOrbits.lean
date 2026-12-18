import CP20.SmallSupport
import Mathlib.GroupTheory.Sylow

/-!
# Section 6: separating the tame orbit from wild orbits

The argument only needs the tame quotient to be abelian. We use
relative indices and do not assume that a complement to wild inertia
has already been chosen.
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm MulAction Subgroup
namespace CP20.Monodromy
variable {G : Type} [Group G] [Finite G] {p l : ℕ} [Fact p.Prime] [Fact l.Prime]

theorem relIndex_positive (H N : Subgroup G) :
    0 < H.relIndex N := Nat.pos_of_ne_zero
      (Subgroup.FiniteIndex.index_ne_zero (H:=H.subgroupOf N))

theorem normal_orbit_index (H N : Subgroup G) [N.Normal] :
    H.relIndex (H ⊔ N) = H.relIndex N := by
  let J := H ⊔ N
  have hn : N ≤ J := le_sup_right
  have hh : H ≤ J := le_sup_left
  have h1 := Subgroup.relIndex_mul_relIndex (H ⊓ N) N J inf_le_right hn
  have h2 := Subgroup.relIndex_mul_relIndex (H ⊓ N) H J inf_le_left hh
  rw [inf_relIndex_right,show N.relIndex J = N.relIndex H from relIndex_sup_right H N] at h1
  rw [inf_relIndex_left,mul_comm] at h2
  exact Nat.mul_right_cancel (relIndex_positive N H) (h2.trans h1.symm)

omit [Finite G] in
theorem normal_of_commutators {N : Subgroup G}
    (h : ∀ g u : G, g*u*g⁻¹*u⁻¹ ∈ N) (J : Subgroup G) (hn : N ≤ J) :
    J.Normal := by
  refine ⟨fun u hu g => ?_⟩
  have he := J.mul_mem (hn (h g u)) hu
  rwa [inv_mul_cancel_right] at he

theorem prime_relindex (P H : Subgroup G) (hp : IsPGroup l P) :
    H.relIndex P = 1 ∨ l ∣ H.relIndex P := by
  obtain ⟨a,ha⟩ := hp.index (H.subgroupOf P)
  change H.relIndex P = l^a at ha
  by_cases hz : a = 0
  · exact Or.inl (by rw [ha,hz,pow_zero])
  · exact Or.inr (ha.symm ▸ dvd_pow_self l hz)

theorem sylow_fixes (H N : Subgroup G) (P : Sylow l G) (hn : IsPGroup p N)
    (hc : ∀ g u : G, g*u*g⁻¹*u⁻¹ ∈ N) (hl : ¬l ∣ H.index)
    (hp : ∀ a : ℕ, p^a ∣ H.index → p^a < l) :
    (P : Subgroup G) ≤ H := by
  let J := H ⊔ N
  have : N.Normal := normal_of_commutators hc N le_rfl
  have : J.Normal := normal_of_commutators hc J le_sup_right
  have hj : (P : Subgroup G) ≤ J := by
    rcases prime_relindex P J P.isPGroup' with h|h
    · exact relIndex_eq_one.mp h
    exact False.elim (hl (h.trans ((relIndex_dvd_index_of_normal J P).trans
      (index_dvd_of_le (show H ≤ J from le_sup_left)))))
  have hlt : H.relIndex J < l := by
    have he : H.relIndex J = H.relIndex N := normal_orbit_index H N
    obtain ⟨a,ha⟩ := hn.index (H.subgroupOf N)
    have hh : H.relIndex J = p^a := he.trans ha
    rw [hh]
    apply hp
    rw [← hh]
    exact relIndex_dvd_index_of_le le_sup_left
  rcases prime_relindex P H P.isPGroup' with h|h
  · exact relIndex_eq_one.mp h
  exact False.elim (hlt.not_ge ((Nat.le_of_dvd (relIndex_positive H P) h).trans
    (relIndex_le_of_le_right hj (relIndex_positive H J).ne')))

theorem sylow_moves (H : Subgroup G) (P : Sylow l G) (hl : l ∣ H.index) :
    ¬(P : Subgroup G) ≤ H :=
  fun h => P.not_dvd_index (hl.trans (index_dvd_of_le h))

end CP20.Monodromy
