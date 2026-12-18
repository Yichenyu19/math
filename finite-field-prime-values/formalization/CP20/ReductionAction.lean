import CP20.ClusterBound
import CP20.IndependentBlock

/-!
# A local reduction package for Section 6

The only geometric data here are the availability of lifts of the
residue action on the distinguished fibre and the existence of the
other clusters with the indicated multiplicity bound. In particular,
no alternating group, numerical size gap or independence is assumed.
-/
noncomputable section
open scoped Classical
open Polynomial Equiv
namespace CP20.Monodromy
variable {K E : Type} [Field K] [Field E] {m e s p l u : ℕ}
variable {B : K[X]} {a c τ : K}

structure OtherCluster (E : Type) [Field E] (p l u : ℕ) (β : Type) [Fintype β] where
  a : E
  b : E
  z : E
  B : E[X]
  j : ℕ
  ha : a ≠ 0
  hb : b ≠ 0
  hB : B.natDegree ≤ 2
  hsmall : 2*p^j < l
  hbound : Nat.card β ≤ rootMultiplicity z (C a * B^(p^j*(2*l*p^u)) + C b)

theorem OtherCluster.small [CharP E p] {β : Type} [Fintype β]
    (h : OtherCluster E p l u β) (hp : p.Prime) (hl : l.Prime) (hpl : p < l) :
    Nat.card β < 2*l*p^u :=
  h.hbound.trans_lt (other_sheet_small hp hl hpl rfl h.hsmall h.ha h.hb h.hB _)

variable {J ι : Type} [Group J] {Y : ι → Type} [Fintype ι] [∀ i, Fintype (Y i)]

theorem independent_reduction [CharP K p] [CharP E p]
    (hp : p.Prime) (hl : l.Prime) (hpl : p < l) (hpe : p ∣ e)
    (he : 0 < e) (hs : e ≤ s) (hm : 10^6*s^6 ≤ m) (hmu : m = 2*l*p^u)
    (hb : B = X ∨ B = X*(X-C τ)) (ha : a ≠ 0) (hc : c ≠ 0)
    (f : J →* Perm (Letters (localPolynomial B a c e m)))
    (g : ∀ i, J →* Perm (Y i)) (ho : ∀ i, OtherCluster E p l u (Y i))
    (hlift : ∀ σ : Ambient K (m-7) ≃ₐ[K] Ambient K (m-7),
      (∀ j, σ (coordinate K (m-7) j) = coordinate K (m-7) j) →
      ∃ v : J, ∀ z : Letters (localPolynomial B a c e m), σ z.val = (f v z).val)
    (π : Perm (Letters (localPolynomial B a c e m))) (hπ : π ∈ alternatingGroup _) :
    ∃ v : J, f v = π ∧ ∀ i, g i v = 1 := by
  obtain ⟨hn,hh⟩ := paper_small_support hpe he hs hm hb ha hc
  obtain ⟨hB,hM,_⟩ := input_bounds hm he hs hb
  have hN : m ≤ Nat.card (Letters (localPolynomial B a c e m)) := by
    rw [Nat.card_eq_fintype_card,hn]
    exact (Nat.le_mul_of_pos_left m he).trans (Nat.le_mul_of_pos_left _ hB)
  have hA : alternatingGroup _ ≤ f.range := by
    intro γ hγ
    obtain ⟨σ,hσ,hz⟩ := hh γ hγ
    obtain ⟨v,hv⟩ := hlift σ hσ
    exact ⟨v,Perm.ext fun z => Subtype.ext ((hv z).symm.trans (hz z))⟩
  exact independent_block f g hA (by omega)
    (fun i => ((ho i).small hp hl hpl).trans_le (hmu ▸ hN)) π hπ

end CP20.Monodromy
