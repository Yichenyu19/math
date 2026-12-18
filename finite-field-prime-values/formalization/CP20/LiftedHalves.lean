import CP20.MixHalves
import CP20.BreakPartition

/-!
# Transferring the broken residual partition to the lifted action

The analytic Gauss-point comparison and the lifting of residual
automorphisms are named hypotheses. No independent-sheet action is
presupposed except the two supported half-actions obtained earlier
in the paper from the two smaller subdiscs.
-/
noncomputable section
open scoped Classical
open Polynomial Equiv Equiv.Perm
namespace CP20.Monodromy
variable {α J ι : Type} [Group J] [Fintype α] [DecidableEq α]
variable {K E : Type} [Field K] [Field E] [Algebra K E] [CharP E 2] [IsAlgClosed E]
variable {m t n : ℕ} {a : K} {x : Fin t → E}
variable {A : Finset α} {f : J →* Perm α}

def HalvesPreserved (f : J →* Perm α) (A : Finset α) : Prop :=
  ∀ v : J, ∀ z ∈ A, ∀ w ∈ A, f v w ∈ A → f v z ∈ A

def ResidueLift (f : J →* Perm α) (K : Type) [Field K] [Algebra K E] (x : Fin t → E)
    (r : α → E) : Prop :=
  ∀ σ : E ≃ₐ[K] E, (∀ i, σ (x i) = x i) → ∃ v : J, ∀ z, σ (r z) = r (f v z)

omit [DecidableEq α] in
theorem no_lifted_halves (ht : 2 ≤ t) (hm : t ≤ m) (ha : a ≠ 0)
    (hx : IsTranscendenceBasis K x) (r : α → E)
    (hsize : 2^n * 2 < A.card) (hother : ∃ z, z ∉ A)
    (hr : ∀ y, r y ∈ (middle a m n x).roots.toFinset)
    (hmult : ∀ z ∈ (middle a m n x).roots.toFinset,
      (Finset.univ.filter (fun y => r y = z)).card ≤ rootMultiplicity z (middle a m n x))
    (hl : ResidueLift f K x r)
    (hs : HalvesPreserved f A → ∀ z ∈ A, ∀ w ∉ A, r z ≠ r w) :
    ¬HalvesPreserved f A := by
  intro h
  obtain ⟨hc,hu,_⟩ := middle_residue (n:=n) ht hm ha hx
  rw [Fintype.card_coe] at hc
  have hA : A.image r ⊆ (middle a m n x).roots.toFinset :=
    Finset.image_subset_iff.mpr (fun z _ => hr z)
  have hlarge : 2 < (A.image r).card := by
    have hb : A.card ≤ 2^n * (A.image r).card := by
      apply Finset.card_le_mul_card_image
      intro z hz
      have hroot := hA hz
      have hle := hmult z hroot
      rw [hu _ (isRoot_of_mem_roots (Multiset.mem_toFinset.mp hroot))] at hle
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans hle
    exact Nat.lt_of_mul_lt_mul_left (hsize.trans_le hb)
  have hsmall : (A.image r).card < 2*m := by
    rw [← hc]
    apply Finset.card_lt_card
    refine ⟨hA,?_⟩
    intro he
    obtain ⟨u,hu'⟩ := hother
    obtain ⟨z,hz,hh⟩ := Finset.mem_image.mp (he (hr u))
    exact hs h z hz u hu' hh
  obtain ⟨σ,hσ,z,hz,w,hw,_,hz',hw',_⟩ :=
    middle_breaks_half ht hm ha hx hA hlarge hsmall
  obtain ⟨v,hv⟩ := hl σ hσ
  obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hw
  rw [hv] at hz' hw'
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hw'
  have hi : f v b ∈ A := by
    by_contra hh
    exact hs h y hy _ hh he
  exact hz' (Finset.mem_image_of_mem r (h v u hu' b hb hi))

theorem lifted_independence {D : ι → Type} [∀ i, Group (D i)] {g : ∀ i, J →* D i}
    (ht : 2 ≤ t) (hm : t ≤ m) (ha : a ≠ 0)
    (hx : IsTranscendenceBasis K x) (r : α → E)
    (hsize : 2^n * 2 < A.card) (hA : 3 < A.card) (hB : 3 < Aᶜ.card)
    (hr : ∀ y, r y ∈ (middle a m n x).roots.toFinset)
    (hmult : ∀ z ∈ (middle a m n x).roots.toFinset,
      (Finset.univ.filter (fun y => r y = z)).card ≤ rootMultiplicity z (middle a m n x))
    (hl : ResidueLift f K x r)
    (hs : HalvesPreserved f A → ∀ z ∈ A, ∀ w ∉ A, r z ≠ r w)
    (hu : LocalAlternating (supported f g) A) (hv : LocalAlternating (supported f g) Aᶜ)
    (π : Perm α) (hπ : π ∈ alternatingGroup α) :
    ∃ u : J, f u = π ∧ ∀ i, g i u = 1 := by
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < Aᶜ.card from by omega)
  have h := no_lifted_halves ht hm ha hx r hsize ⟨b,Finset.mem_compl.mp hb⟩ hr hmult hl hs
  unfold HalvesPreserved at h
  push Not at h
  obtain ⟨v,z,hz,w,hw,hw',hz'⟩ := h
  exact independent_merged hu hv hA hB hz hw hz' hw' π hπ

end CP20.Monodromy
