import CP20.AverageMover

/-!
# A Sylow element supported on a single orbit
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm MulAction Subgroup
namespace CP20.Monodromy
variable {G α : Type} [Group G] [MulAction G α]
variable {p t : ℕ} [Fact p.Prime]

theorem reversal_fixes {P : Subgroup G} (h : IsPGroup p P) (hp : 2 < p)
    (hc : ∀ u v : P, u*v = v*u) {y : α} {n : G} {w u : P}
    (hn : n*w.val = w.val*n) (hr : ∀ v : P, n • v • y = u • v⁻¹ • y) :
    w • y = y := by
  have he : n • y = u • y := by simpa using hr 1
  have hh : w⁻¹ • y = w • y := by
    apply MulAction.injective u
    change u • w⁻¹ • y = u • w • y
    rw [← hr w]
    change n • w.val • y = _
    rw [← mul_smul,hn,mul_smul,he]
    change w • u • y = _
    rw [← mul_smul,hc,mul_smul]
  apply prime_power_fix h (n:=2) (fun hd => hp.not_ge (Nat.le_of_dvd (by decide) hd))
  rw [pow_two,mul_smul,← hh,smul_inv_smul]

theorem single_orbit_element [Finite G] [Finite α] [FaithfulSMul G α]
    (ht : IsMultiplyPretransitive G α t) (hn : t ≤ Nat.card α)
    (hp : 2*p ≤ t) (hn' : Nat.card α < p^2) (hp' : 2 < p)
    (P : Sylow p G) {v : P} {x : α} (hx : v • x ≠ x) :
    ∃ w : P, w • x ≠ x ∧ ∀ y ∉ orbit P x, w • y = y := by
  have hc (u w : P) : u*w = w*u := by
    apply Subtype.ext
    apply FaithfulSMul.eq_of_smul_eq_smul (α:=α)
    intro z
    rw [Subgroup.coe_mul,Subgroup.coe_mul,mul_smul,mul_smul]
    exact tiny_commute P.isPGroup' hn' u w z
  obtain ⟨w,hw,hw'⟩ := average_mover P.isPGroup' hc P.not_dvd_index hx
  refine ⟨w,hw,fun y hy => ?_⟩
  obtain ⟨n,hn'',u,hu⟩ := reverse_aligned ht hn hp hn' P hy
  exact reversal_fixes P.isPGroup' hp' hc (hw' n hn'') hu

variable [Fintype α] [DecidableEq α] {J : Subgroup (Perm α)}

omit [DecidableEq α] in
theorem prime_index_dvd (ht : IsMultiplyPretransitive J α t) (hn : t ≤ Nat.card α)
    (hp : p ≤ t) : p ∣ Nat.card J := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (show t ≤ (Finset.univ : Finset α).card from by simpa [Nat.card_eq_fintype_card] using hn)
  have he : (s : Set α).ncard = t := (Set.ncard_coe_finset s).trans hs
  have ht' : IsMultiplyPretransitive J α (s : Set α).ncard := by rwa [he]
  have hm := IsMultiplyPretransitive.index_of_fixingSubgroup_eq _ ht'
  apply dvd_trans _ (fixingSubgroup J (s:Set α)).index_dvd_card
  rw [hm,he]
  exact dvd_mul_of_dvd_right (Nat.dvd_factorial (Fact.out : p.Prime).pos hp) _

theorem prime_support (ht : IsMultiplyPretransitive J α t) (hn : t ≤ Nat.card α)
    (hp : 2*p ≤ t) (hn' : Nat.card α < p^2) (hp' : 2 < p) :
    ∃ f : Perm α, f ∈ J ∧ f ≠ 1 ∧ f.support.card ≤ p := by
  obtain ⟨P⟩ := Sylow.nonempty (p:=p) (G:=J)
  have hd := P.dvd_card_of_dvd_card (prime_index_dvd ht hn (show p ≤ t by omega))
  have hh : ∃ v : P, ∃ x : α, v • x ≠ x := by
    by_contra! he
    have hs : Subsingleton P := ⟨fun u v => Subtype.ext (Subtype.ext (Perm.ext
      (fun x => (he u x).trans (he v x).symm)))⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨hs,inferInstance⟩] at hd
    exact (Fact.out : p.Prime).not_dvd_one hd
  obtain ⟨v,x,hx⟩ := hh
  obtain ⟨w,hw,hf⟩ := single_orbit_element ht hn hp hn' hp' P hx
  refine ⟨w.val.val,w.val.property,?_,?_⟩
  · intro he
    apply hw
    change w.val.val x = x
    rw [he,one_apply]
  rw [← Set.ncard_coe_finset]
  refine (Set.ncard_le_ncard ?_).trans (moved_orbit P.isPGroup' hn' hx).le
  intro y hy
  by_contra hh'
  exact mem_support.mp hy (hf y hh')

end CP20.Monodromy
