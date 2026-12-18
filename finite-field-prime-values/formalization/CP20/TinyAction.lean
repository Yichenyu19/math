import CP20.InertiaSupport
import Mathlib.Data.Nat.Prime.Pow

/-!
# A small-degree p-action

If the degree is below p² then every moved orbit is a regular
p-cycle. The image of any such p-group is abelian. This is the first
step of a separate route to the group in Section 6.
-/
noncomputable section
open scoped Classical
open Equiv Equiv.Perm MulAction Subgroup
namespace CP20.Monodromy
variable {G α : Type} [Group G] [MulAction G α] [Finite G] [Finite α]
variable {p : ℕ} [Fact p.Prime]

theorem tiny_orbit (h : IsPGroup p G) (hn : Nat.card α < p^2) (x : α) :
    (orbit G x).ncard = 1 ∨ (orbit G x).ncard = p := by
  obtain ⟨a,ha⟩ := h.index (stabilizer G x)
  rw [index_stabilizer] at ha
  have ht : a < 2 := by
    apply (Nat.pow_lt_pow_iff_right (Fact.out : p.Prime).one_lt).mp
    rw [← ha]
    exact (Set.ncard_le_card _).trans_lt hn
  rw [ha]
  interval_cases a <;> simp

theorem moved_orbit (h : IsPGroup p G) (hn : Nat.card α < p^2)
    {v : G} {x : α} (hx : v • x ≠ x) : (orbit G x).ncard = p := by
  have he : 1 < (orbit G x).ncard := (Set.one_lt_ncard_iff (Set.toFinite _)).mpr
    ⟨v • x,x,mem_orbit _ _,mem_orbit_self _,hx⟩
  exact (tiny_orbit h hn x).resolve_left he.ne'

theorem tiny_stabilizer (h : IsPGroup p G) (hn : Nat.card α < p^2)
    (x : α) : (stabilizer G x).Normal := by
  rcases tiny_orbit h hn x with he|he
  · exact normal_of_index_eq_one ((index_stabilizer G x).trans he)
  obtain ⟨a,ha⟩ := IsPGroup.iff_card.mp h
  have ha' : a ≠ 0 := by
    intro e
    have hd := (stabilizer G x).index_dvd_card
    rw [ha,e,pow_zero,index_stabilizer,he] at hd
    exact (Fact.out : p.Prime).not_dvd_one hd
  exact normal_of_index_eq_minFac_card (by
    rw [index_stabilizer,he,ha,(Fact.out : p.Prime).pow_minFac ha'])

theorem tiny_agreement (h : IsPGroup p G) (hn : Nat.card α < p^2)
    {v w : G} {x : α} (hx : v • x = w • x) (u : G) :
    v • (u • x) = w • (u • x) := by
  have he : w⁻¹*v ∈ stabilizer G x := mem_stabilizer_iff.mpr (by
    rw [mul_smul,hx,inv_smul_smul])
  have hh := mem_stabilizer_iff.mp ((tiny_stabilizer h hn x).conj_mem _ he u⁻¹)
  rw [inv_inv,mul_smul,mul_smul,inv_smul_eq_iff,mul_smul,inv_smul_eq_iff] at hh
  exact hh

theorem tiny_commute (h : IsPGroup p G) (hn : Nat.card α < p^2)
    (u v : G) (x : α) : u • v • x = v • u • x := by
  by_cases hx : u • x = x
  · have he := tiny_agreement h hn (w:=1) (hx.trans (one_smul G x).symm) v
    rw [hx,he,one_smul]
  have ho : orbit (zpowers u) x = orbit G x := by
    have ha := moved_orbit (h.to_subgroup (zpowers u)) hn
      (v:=⟨u,mem_zpowers u⟩) (x:=x) hx
    refine Set.eq_of_subset_of_ncard_le ?_ ((moved_orbit h hn hx).trans ha.symm).le
    rintro _ ⟨w,rfl⟩
    exact mem_orbit x w.val
  obtain ⟨w,hw⟩ := mem_orbit_iff.mp (ho.symm ▸ mem_orbit x v : v • x ∈ orbit (zpowers u) x)
  obtain ⟨j,hj⟩ := mem_zpowers_iff.mp w.property
  change w.val • x = v • x at hw
  rw [← hj] at hw
  rw [← hw,← tiny_agreement h hn hw u,← mul_smul,← mul_smul,(Commute.self_zpow u j).eq]

omit [Finite G] [Finite α] in
theorem prime_power_fix (h : IsPGroup p G) {n : ℕ} (hn : ¬p ∣ n)
    {v : G} {x : α} (hv : v^n • x = x) : v • x = x := by
  obtain ⟨a,ha⟩ := h v
  have hs : v^(p^a) • x = x := by rw [ha,one_smul]
  have he := Nat.eq_one_of_dvd_coprimes
    (((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hn).pow_left a)
    (pow_smul_eq_iff_period_dvd.mp hs) (pow_smul_eq_iff_period_dvd.mp hv)
  have hz : v^1 • x = x := pow_smul_eq_iff_period_dvd.mpr he.dvd
  rwa [pow_one] at hz

end CP20.Monodromy
